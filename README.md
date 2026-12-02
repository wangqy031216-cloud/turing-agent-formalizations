# Turing Agent Formalizations

> **Living Formalization Archive (长期维护的形式化定理库)** — This repository is the continuously maintained master collection of kernel-verified **Lean 4** mathematical and theoretical computer science formalizations produced with [**Turing Agent**](https://wangqy031216-cloud.github.io/turing-agent/). New research theorems, algorithmic reductions, and benchmark problems are added to [`problems/`](problems/) and [`catalog.json`](catalog.json) on an ongoing basis as they pass independent Lean kernel verification.

[![Status: Actively Maintained](https://img.shields.io/badge/status-actively%20maintained-237859)](CHANGELOG.md)
[![Paper](https://img.shields.io/badge/arXiv-2611.21299-b4513f)](https://arxiv.org/pdf/2611.21299)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.34.1%20%7C%20v4.35.0-1e2634)](catalog.json)
[![Sorry Count](https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-237859)](scripts/check_sources.py)
[![Portal & Proof Replays](https://img.shields.io/badge/Turing%20Agent-Portal%20%26%20DAG%20Demos-3b5998)](https://wangqy031216-cloud.github.io/turing-agent/demos.html)
[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

---

## Formalization Catalog

Every entry in this archive is isolated in its own Lake package under [`problems/`](problems/), checked with `--trust=0`, free of `sorry` / `admit` / `native_decide` / `unsafe`, and verified to depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Entry (`problems/<id>`) | Domain / Source | Verified Target | Toolchain | Proof Scale | Interactive Replay |
|---|---|---|---|---:|---|
| [`qcsd-subexponential`](problems/qcsd-subexponential) | Coding Theory & Fine-Grained Complexity · Research Paper | `QCSD_main` | Lean `v4.35.0` (Mathlib + Cslib) | 17 files · 59,862 lines | [DAG Demo →](https://wangqy031216-cloud.github.io/turing-agent/demos.html#qcsd-subexponential) |
| [`186-01`](problems/186-01) | Probabilistic Combinatorics · OpenAI Math 186-01 | `ProofTarget_186` | Lean `v4.35.0` (Mathlib + OAI) | 4 files · 1,908 lines | [DAG Demo →](https://wangqy031216-cloud.github.io/turing-agent/demos.html#openai-math-186-ds) |
| [`235-random-3sat`](problems/235-random-3sat) | Random Constraint Satisfaction · OpenAI Math 235-02 | `Random3Sat.variance_upper_bound` | Lean `v4.34.1` (Mathlib + OAI) | 4 files · 3,106 lines | [DAG Demo →](https://wangqy031216-cloud.github.io/turing-agent/demos.html#openai-math-235) |
| [`116-zero-characteristic`](problems/116-zero-characteristic) | Algebraic Complexity · OpenAI Math 116-01 (Char 0) | `ProofTarget_116` | Lean `v4.34.1` (Mathlib + OAI) | 3 files · 53 lines | [DAG Demo →](https://wangqy031216-cloud.github.io/turing-agent/demos.html#openai-math-116) |

*(Machine-readable metadata for all entries is maintained in [`catalog.json`](catalog.json); release history is tracked in [`CHANGELOG.md`](CHANGELOG.md).)*

---

## Repository Architecture & Ongoing Maintenance

Because frontier formalizations span different papers, upstream libraries, and Lean releases over time, this repository uses a **catalog-driven multi-package architecture**:

```text
turing-agent-formalizations/
├── catalog.json                    # Machine-readable registry of all formalizations & toolchains
├── CHANGELOG.md                    # Chronological log of newly added formalizations
├── CONTRIBUTING.md                 # Protocol & checklist for adding future formalizations
├── problems/                       # Independent Lake packages (preserved byte-for-byte)
│   ├── qcsd-subexponential/        # Conditional subexponential binary QCSD under Tensor Contraction
│   ├── 186-01/                     # Uniform influence bound for r-uniform hypergraph properties
│   ├── 235-random-3sat/            # Linear variance upper bound for random 3-SAT hitting times
│   └── 116-zero-characteristic/    # Uniform rational matrix hitting points (characteristic zero)
├── vendor/
│   └── openai-math/                # Pinned upstream OpenAI Math closure shared by 116 / 186 / 235
├── provenance/                     # SHA-256 hashes & upstream patch reconstruction manifests
├── verification/                   # Kernel build & standard-axiom audit receipts
└── scripts/                        # Unified source-integrity, cache bootstrap, and kernel audit CLI
```

- **Toolchain & namespace isolation**: Each directory `problems/<id>/` carries its own `lean-toolchain`, `lakefile.toml` / `lakefile.lean`, and committed `lake-manifest.json`. `elan` automatically dispatches the exact Lean version per package, preventing module-name collisions (e.g., multiple `PaperContext` / `FinalProof` roots) and allowing future formalizations on newer Lean / Mathlib releases to coexist seamlessly with archived proofs.
- **Adding new formalizations**: Whenever a new theorem or paper is formalized, drop the self-contained Lake package into `problems/<new-id>/`, record its SHA-256 manifest in `provenance/`, and append an entry to [`catalog.json`](catalog.json). See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the full checklist.

---

## Highlights of Current Formalizations

### 1. Conditional Subexponential Algorithm for General Binary QCSD (`problems/qcsd-subexponential`)
Complete end-to-end formalization (**~59,900 lines** of Lean `v4.35.0`) of `QCSD_main`: under the explicit exact Boolean tensor-network contraction hypothesis `QCSD_TC10`, all three variants of binary two-block Quasi-Cyclic Syndrome Decoding over $R_n = \mathbb{F}_2[X]/(X^n - 1)$ — **Exact total weight** (`QCSD_Correct`), **Separated per-block weights** (`QCSD_CorrectSep`), and **Upper-bound weight** (`QCSD_CorrectLe`) — are solved deterministically on single-tape Turing machines in subexponential time $2^{O(n/\sqrt{\log n})}$ and polynomial space $\mathrm{poly}(n)$, outputting both the exact solution count and a valid error-pair witness whenever a solution exists.
- Covers two-layer radix-3 DFT orthogonality and inversion over $\mathbb{F}_2[Y]/(Y^{2J} + Y^J + 1)$, carryless block convolution, unified 19-block / 14-edge Boolean tensor networks with linear edge bounds $2n \le S \le 420n$ and sublinear degree $\Delta \le 63 S^{3/4}$, a 6-primitive register-machine encoder compiled uniformly to single-tape Turing machines (`QCSD_DetTM`), and $2n$-bit prefix-pinning witness recovery.
- Full module map and modeling details: [`problems/qcsd-subexponential/README.md`](problems/qcsd-subexponential/README.md).

### 2. Uniform Influence Bound for Hypergraph Properties (`problems/186-01`)
Formalization of OpenAI Math `186-01` (`ProofTarget_186`): for every integer $r \ge 3$, there exists a constant $C_r > 0$ depending only on $r$ such that for all $n \ge r$, $0 < p < 1$, and vertex-permutation-invariant Boolean $r$-uniform hypergraph properties $f$,

$$
\mathrm{Var}_p(f) \le \frac{C_r}{(\log n)^{r/(r-1)}} \, I_p(f),
$$

without assuming monotonicity. Proved across 41 verified auxiliary lemmas on Lean `v4.35.0` extending the upstream graph-case Fourier library via hypergraph variance identities, high-degree Markov tail bounds, random block-support capture, hypercontractive restricted-mass averaging, and vertex-permutation orbit symmetry.

### 3. Linear Variance of the Random 3-SAT Hitting Time (`problems/235-random-3sat`)
Formalization of OpenAI Math `235-02` (`Random3Sat.variance_upper_bound`): establishes clause-counting, survival-probability, exponential-tail, and summability properties together with the linear variance upper bound $\mathrm{Var}(H_n) \le C n$ for all $n \ge 3$ on the random 3-SAT unsatisfiability hitting time $H_n$, proved across 108 verified auxiliary lemmas using potential-function drift, collision case splits, and truncation removal.

### 4. Algorithmic Rational Matrix Hitting in Characteristic Zero (`problems/116-zero-characteristic`)
Formalization of OpenAI Math `116-01` (`ProofTarget_116`): bridges OpenAI Math's explicit rational matrix generator and `universal_hitting` theorem into the full `OAI.NCHittingSpecification.CompleteTheorem` target across all characteristic-zero coefficient fields, division-free noncommutative formulas, dimension/bit-size bounds, and bit-operation cost guarantees.

---

## Reproducing Verification

Prerequisites: [`elan`](https://github.com/leanprover/elan) and Python 3.

### 1. Fast Source Integrity & Zero-`sorry` Audit (No Compilation Required)
Verifies [`catalog.json`](catalog.json), checks SHA-256 hashes of all original proof artifacts and vendored modules, reconstructs pinned upstream OpenAI sources from reverse patches, and scans every `.lean` file in `problems/` to confirm zero `sorry` / `admit` / `native_decide`:

```bash
python3 scripts/check_sources.py
```

### 2. Verify a Single Formalization
Use `--only <id>` to fetch precompiled Mathlib caches and run a clean kernel + standard-axiom check for any individual entry:

```bash
# Verify QCSD_main (Lean v4.35.0)
./scripts/setup.sh --only qcsd-subexponential
./scripts/build.sh --only qcsd-subexponential

# Verify one OpenAI Math entry (e.g. 186-01, Lean v4.35.0)
./scripts/setup.sh --only 186-01
./scripts/build.sh --only 186-01
```

### 3. Verify the Entire Archive
Fetches pinned caches and builds + `--trust=0` axiom-audits every formalization in [`catalog.json`](catalog.json):

```bash
./scripts/setup.sh
./scripts/build.sh
```

---

## Related Links & Standalone Snapshots

- **Turing Agent Technical Report (arXiv PDF)**: [https://arxiv.org/pdf/2611.21299](https://arxiv.org/pdf/2611.21299)
- **Turing Agent Portal & Interactive DAG Replays**: [https://wangqy031216-cloud.github.io/turing-agent/](https://wangqy031216-cloud.github.io/turing-agent/)
- **Standalone Topic Repositories**:
  - [`qcsd-subexponential-lean`](https://github.com/wangqy031216-cloud/qcsd-subexponential-lean)
  - [`openai-math-lean-proofs`](https://github.com/wangqy031216-cloud/openai-math-lean-proofs)

## License

Apache License 2.0. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`vendor/openai-math/LICENSE`](vendor/openai-math/LICENSE).
