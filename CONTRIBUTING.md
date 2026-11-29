# Adding New Formalizations (`CONTRIBUTING.md`)

This repository is a **long-term, continuously maintained archive** of machine-checked Lean 4 formalizations produced with Turing Agent. Whenever a new mathematical theorem, algorithm, or benchmark problem is formally verified, add it as a self-contained entry following the steps below.

## 1. Directory Layout for a New Entry

Place every new formalization in its own isolated Lake package directory under `problems/<slug>/`:

```text
problems/<slug>/
├── README.md            # Problem statement, main theorem, modeling notes, and module map
├── lean-toolchain       # Exact pinned Lean 4 version (e.g. leanprover/lean4:v4.35.0)
├── lakefile.toml        # or lakefile.lean (package configuration)
├── lake-manifest.json   # Committed dependency lockfile (Mathlib / Cslib / shared vendor)
├── Verify.lean          # or Verification.lean: imports main proof and runs `#print axioms <TargetTheorem>`
└── ...                  # Proof modules (*.lean)
```

Because `elan` resolves `lean-toolchain` from the package directory upward, different entries under `problems/` can safely pin different Lean 4 toolchains and Mathlib revisions without module-name or `.olean` cache conflicts.

## 2. Verification & Axiom Standards

Every formalization merged into this archive must satisfy:

1. **Zero holes or unsafe bypasses**: No `sorry`, `admit`, `native_decide`, `unsafe`, or custom `axiom` declarations anywhere in the proof tree.
2. **Standard axioms only**: Running `lake env lean --trust=0 Verify.lean` must confirm that the main theorem depends exclusively on a subset of Lean's standard axioms:
   ```text
   [propext, Classical.choice, Quot.sound]
   ```
3. **Byte-level provenance**: Generate `provenance/<slug>-sources.json` recording the `sha256`, `bytes`, and `lines` of every committed `.lean` file in `problems/<slug>/`.

## 3. Registering in `catalog.json` and `README.md`

1. Append a new entry object to `entries` in [`catalog.json`](catalog.json) with `id`, `title`, `category`, `collection`, `added_at`, `status`, `path`, `toolchain`, `build_targets`, `verify_file`, `theorem`, `lean_files`, `lines`, and `provenance_manifest`.
2. Add a corresponding row to the **Formalization Catalog** table in [`README.md`](README.md) and record the addition in [`CHANGELOG.md`](CHANGELOG.md).
3. Run the automated integrity and build checks before committing:
   ```bash
   python3 scripts/check_sources.py
   ./scripts/setup.sh --only <slug>
   ./scripts/build.sh --only <slug>
   ```
