#!/usr/bin/env python3
"""Verify catalog structure, provenance SHA-256 hashes, zero-sorry/unsafe invariants,
and vendored OpenAI Math import closure + upstream patch reconstruction."""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / "vendor" / "openai-math"
FORBIDDEN_DECL_TOKENS = re.compile(r"\b(sorry|admit|native_decide)\b")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
            continue
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def check_sources() -> dict:
    catalog = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    entries = catalog.get("entries", [])
    if not entries:
        raise ValueError("catalog.json contains no formalization entries")

    # 1. Verify catalog entries & structure
    seen_ids = set()
    lean_files_scanned = 0
    for entry in entries:
        eid = entry["id"]
        if eid in seen_ids:
            raise ValueError(f"Duplicate catalog entry id: {eid}")
        seen_ids.add(eid)
        pkg_dir = ROOT / entry["path"]
        if not pkg_dir.is_dir():
            raise ValueError(f"Missing package directory for {eid}: {entry['path']}")
        if not (pkg_dir / "lean-toolchain").is_file():
            raise ValueError(f"Missing lean-toolchain in {entry['path']}")
        if not ((pkg_dir / "lakefile.lean").is_file() or (pkg_dir / "lakefile.toml").is_file()):
            raise ValueError(f"Missing lakefile.lean/lakefile.toml in {entry['path']}")
        if not (pkg_dir / "lake-manifest.json").is_file():
            raise ValueError(f"Missing committed lake-manifest.json in {entry['path']}")
        if not (pkg_dir / entry["verify_file"]).is_file():
            raise ValueError(f"Missing verify_file {entry['verify_file']} in {entry['path']}")

        for lf in sorted(pkg_dir.rglob("*.lean")):
            if ".lake" in lf.parts:
                continue
            lean_files_scanned += 1
            cleaned = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
            m = FORBIDDEN_DECL_TOKENS.search(cleaned)
            if m:
                raise ValueError(f"Forbidden token '{m.group(1)}' found in {lf.relative_to(ROOT)}")

    # 2. Verify all provenance SHA-256 manifests under provenance/
    verified_proof_files = 0
    for manifest_name in ("proof-sources.json", "235-sources.json", "qcsd-sources.json"):
        manifest_path = ROOT / "provenance" / manifest_name
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        for row in data["proof_files"]:
            target = ROOT / row["path"]
            if not target.is_file():
                raise ValueError(f"Missing proof artifact listed in {manifest_name}: {row['path']}")
            if sha(target) != row["sha256"]:
                raise ValueError(f"Original proof artifact hash mismatch: {row['path']}")
            verified_proof_files += 1

    # Verify any additional future provenance/*-sources.json manifests automatically
    for extra_manifest in sorted((ROOT / "provenance").glob("*-sources.json")):
        if extra_manifest.name in {"proof-sources.json", "235-sources.json", "qcsd-sources.json"}:
            continue
        data = json.loads(extra_manifest.read_text(encoding="utf-8"))
        for row in data.get("proof_files", []):
            target = ROOT / row["path"]
            if sha(target) != row["sha256"]:
                raise ValueError(f"Proof artifact hash mismatch in {extra_manifest.name}: {row['path']}")
            verified_proof_files += 1

    # 3. Verify vendored OpenAI Math closure & reverse upstream patch
    upstream = json.loads((VENDOR / "PROVENANCE.json").read_text(encoding="utf-8"))
    sat = json.loads((VENDOR / "SATVariance-PROVENANCE.json").read_text(encoding="utf-8"))
    extra_hg_path = VENDOR / "HypergraphExtra-PROVENANCE.json"
    extra_hg = json.loads(extra_hg_path.read_text(encoding="utf-8")) if extra_hg_path.is_file() else {"files": []}
    records = upstream["files"] + sat["files"] + extra_hg["files"]
    expected = {row["path"] for row in records}
    actual = {str(p.relative_to(VENDOR)) for p in (VENDOR / "OAI").rglob("*.lean")}
    if actual != expected:
        raise ValueError("Vendored OpenAI file inventory differs from the manifest")
    for row in records:
        path = VENDOR / row["path"]
        if sha(path) != row["vendored_sha256"]:
            raise ValueError("Vendored source changed: " + row["path"])
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.match(r"\s*(?:(?:public|meta)\s+)*import\s+(.+)", line)
            if match:
                for name in match.group(1).split("--", 1)[0].split():
                    if name.startswith("OAI.") and name.replace(".", "/") + ".lean" not in expected:
                        raise ValueError("Missing recursive OpenAI import: " + name)

    with tempfile.TemporaryDirectory(prefix="turing-agent-proof-sources-") as directory:
        tmp = Path(directory)
        shutil.copytree(VENDOR / "OAI", tmp / "OAI")
        subprocess.run(
            ["git", "apply", "--reverse", str(VENDOR / "patches/all-local-source-changes.patch")],
            cwd=tmp,
            check=True,
        )
        for row in upstream["files"]:
            if sha(tmp / row["path"]) != row["pristine_sha256"]:
                raise ValueError("Patch does not recover pinned upstream source: " + row["path"])

    result = {
        "passed": True,
        "catalog_entries": len(entries),
        "lean_files_scanned_zero_sorry": lean_files_scanned,
        "verified_proof_files": verified_proof_files,
        "openai_vendor_modules": len(records),
        "all_recursive_openai_imports_present": True,
        "all_pinned_upstream_sources_reconstructed": True,
    }
    print(json.dumps(result, indent=2), flush=True)
    return result


if __name__ == "__main__":
    check_sources()
