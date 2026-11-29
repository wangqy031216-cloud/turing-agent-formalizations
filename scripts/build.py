#!/usr/bin/env python3
"""Catalog-driven builder and strict `--trust=0` standard-axiom auditor for all formalizations."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path

from check_sources import check_sources

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def build_openai_vendor() -> None:
    vendor = ROOT / "vendor" / "openai-math"
    manifest = json.loads((vendor / "PROVENANCE.json").read_text(encoding="utf-8"))
    sat = json.loads((vendor / "SATVariance-PROVENANCE.json").read_text(encoding="utf-8"))
    modules = {row["module"]: row for row in manifest["files"] + sat["files"]}
    order, visiting, visited = [], set(), set()

    def visit(module: str) -> None:
        if module in visited:
            return
        if module in visiting:
            raise ValueError("Cyclic OpenAI import: " + module)
        visiting.add(module)
        for dep in modules[module]["actual_imports"]:
            if dep.startswith("OAI."):
                if dep not in modules:
                    raise ValueError("Missing OpenAI dependency: " + dep)
                visit(dep)
        visiting.remove(module)
        visited.add(module)
        order.append(module)

    for mod in sorted(modules):
        visit(mod)
    for idx, mod in enumerate(order, 1):
        print(f"[vendor/openai-math {idx}/{len(order)}] {mod}", flush=True)
        subprocess.run(["lake", "build", "+" + mod], cwd=vendor, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Build and kernel-audit formalizations in catalog.json.")
    parser.add_argument(
        "--only",
        action="append",
        default=[],
        help="Build and verify only the specified project ID(s) from catalog.json (repeatable).",
    )
    parser.add_argument(
        "--jobs",
        default="2",
        help="Max parallel Lean threads during verification (default: 2).",
    )
    args = parser.parse_args()

    check_sources()
    catalog = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    entries = catalog["entries"]
    if args.only:
        unknown = set(args.only) - {e["id"] for e in entries}
        if unknown:
            raise SystemExit(f"Unknown formalization ID(s): {', '.join(sorted(unknown))}")
        entries = [e for e in entries if e["id"] in set(args.only)]

    if any(e.get("shared_vendor") == "openai-math" for e in entries):
        build_openai_vendor()

    results = []
    for entry in entries:
        eid = entry["id"]
        theorem = entry["theorem"]
        pkg_dir = ROOT / entry["path"]
        print(f"==> Building {eid} ({entry['toolchain']}) ...", flush=True)
        for target in entry["build_targets"]:
            subprocess.run(["lake", "build", target], cwd=pkg_dir, check=True)
        audit = subprocess.run(
            ["lake", "env", "lean", f"-j{args.jobs}", "--trust=0", entry["verify_file"]],
            cwd=pkg_dir,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=True,
        )
        print(audit.stdout, end="", flush=True)
        match = re.search(
            re.escape("'" + theorem + "' depends on axioms:") + r"\s*\[([^\]]*)\]",
            audit.stdout,
        )
        axioms = {name.strip() for name in match.group(1).split(",") if name.strip()} if match else set()
        if not axioms <= ALLOWED_AXIOMS or not match:
            raise SystemExit(f"Unexpected or missing axiom audit for {theorem}: {sorted(axioms)}")
        results.append({
            "id": eid,
            "theorem": theorem,
            "toolchain": entry["toolchain"],
            "axioms": sorted(axioms),
            "passed": True,
        })

    output = ROOT / ".lake" / "proof-verification.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps({"passed": True, "results": results}, indent=2) + "\n", encoding="utf-8")
    print(f"All {len(results)} selected formalization target(s) and their axiom audits passed.", flush=True)


if __name__ == "__main__":
    main()
