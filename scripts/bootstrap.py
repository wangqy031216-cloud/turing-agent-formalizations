#!/usr/bin/env python3
"""Bootstrap pinned Lake dependencies & Mathlib caches for all (or selected) formalizations in catalog.json."""

from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run_lake(directory: Path, *args: str) -> None:
    print(f"==> [{directory.relative_to(ROOT)}] lake {' '.join(args)}", flush=True)
    subprocess.run(["lake", *args], cwd=directory, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Fetch pinned Lake dependencies and Mathlib caches.")
    parser.add_argument(
        "--only",
        action="append",
        default=[],
        help="Bootstrap only the specified project ID(s) from catalog.json (repeatable).",
    )
    args = parser.parse_args()

    catalog = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    entries = catalog["entries"]
    if args.only:
        unknown = set(args.only) - {e["id"] for e in entries}
        if unknown:
            raise SystemExit(f"Unknown formalization ID(s): {', '.join(sorted(unknown))}")
        entries = [e for e in entries if e["id"] in set(args.only)]

    fetched_cache_dirs: set[str] = set()
    for entry in entries:
        pkg_dir = ROOT / entry["path"]
        if not (pkg_dir / "lake-manifest.json").is_file():
            raise SystemExit(f"Missing committed dependency lock: {entry['path']}/lake-manifest.json")
        cache_rel = entry.get("cache_package_dir") or entry["path"]
        if cache_rel not in fetched_cache_dirs:
            cache_dir = ROOT / cache_rel
            if not (cache_dir / "lake-manifest.json").is_file():
                raise SystemExit(f"Missing committed dependency lock: {cache_rel}/lake-manifest.json")
            run_lake(cache_dir, "exe", "cache", "get")
            fetched_cache_dirs.add(cache_rel)


if __name__ == "__main__":
    main()
