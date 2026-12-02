# Changelog

All newly verified formalizations and repository updates added to this long-term archive are recorded here.

## [2026-12] — Pure DeepSeek-V4.1-Flash Update for `186-01`

- **Updated `problems/186-01`** (*OpenAI Math 186-01 · Probabilistic Combinatorics*, Lean `v4.35.0`, Mathlib + OAI, 4 files / 1,908 lines, 41 verified auxiliary lemmas): Replaced `ProofTarget_186` with the complete zero-intervention `DeepSeek-V4.1-Flash` multi-branch DAG formalization on Lean `v4.35.0` — proving the uniform variance–influence inequality $\mathrm{Var}_p(f) \le C_r (\log n)^{-r/(r-1)} I_p(f)$ across Fourier variance decomposition, high-degree tail truncation, random block-support capture, hypercontractive restricted-mass bounds, and vertex-permutation orbit symmetry.

## [2026-11] — Initial Unified Archive Release

- **Added `problems/qcsd-subexponential`** (*Coding Theory & Fine-Grained Complexity*, Lean `v4.35.0`, Mathlib + Cslib, 17 files / ~59,900 lines): Complete end-to-end formalization of `QCSD_main` — conditional subexponential-time $2^{O(n/\sqrt{\log n})}$, polynomial-space deterministic single-tape Turing machine algorithms for general two-block binary Quasi-Cyclic Syndrome Decoding (Exact, Separated, and Upper-bound weight variants) under the exact Boolean tensor-network contraction hypothesis `QCSD_TC10`.
- **Added `problems/186-01`** (*OpenAI Math 186-01 · Probabilistic Combinatorics*, Lean `v4.34.1`, 4 files / 1,951 lines): `ProofTarget_186` — uniform variance–influence bound $\mathrm{Var}_p(f) \le C_r (\log n)^{-r/(r-1)} I_p(f)$ for vertex-permutation-invariant Boolean properties of $r$-uniform hypergraphs ($r \ge 3$).
- **Added `problems/235-random-3sat`** (*OpenAI Math 235-02 · Random Constraint Satisfaction*, Lean `v4.34.1`, 4 files / 3,106 lines): `Random3Sat.variance_upper_bound` — linear variance upper bound $\mathrm{Var}(H_n) \le C n$ for the random 3-SAT unsatisfiability hitting time ($n \ge 3$).
- **Added `problems/116-zero-characteristic`** (*OpenAI Math 116-01 · Algebraic Complexity*, Lean `v4.34.1`, 3 files / 53 lines): `ProofTarget_116` — full algorithmic specification of explicit rational matrix hitting points for division-free noncommutative formulas over characteristic-zero fields.
- **Added catalog-driven verification infrastructure**: [`catalog.json`](catalog.json), [`scripts/check_sources.py`](scripts/check_sources.py), [`scripts/bootstrap.py`](scripts/bootstrap.py), [`scripts/build.py`](scripts/build.py), and [`CONTRIBUTING.md`](CONTRIBUTING.md) for ongoing additions.
