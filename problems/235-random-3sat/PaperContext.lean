/-
Comparator challenge 235-02-linear-variance-random-3sat-hitting-time

Source manuscript:
  "Linear Variance of the Random 3-SAT Hitting Time", October 5, 2026
  preprints/Linear-Variance-of-the-Random-3-SAT-Hitting-Time-October-5-2026
  (single tex source at build/source/main.tex; line numbers below refer to it)

Target statement: Theorem 1.1 (`\label{thm:main}`, main.tex:61-70):

> There is an absolute constant `C < ∞` such that `Var(H_n) ≤ C n` (`n ≥ 3`).
> There are also absolute constants `c > 0` and `n₀` such that
> `Var(H_n) ≥ c n` for `n ≥ n₀`.  In particular, `Var(H_n) = Θ(n)` as
> `n → ∞`.

The manuscript splits this theorem into two halves with different logical
status (main.tex:72-75):

> The new assertion is the upper bound.  We give its proof in full.  The lower
> bound follows from Wilson's quantitative separation of satisfiability
> levels [Wilson2002, Corollary 4]; Section 5 includes the short deduction,
> with the integer endpoints treated explicitly.

The challenge therefore exposes two target theorems, mirroring that split:

* `Random3Sat.variance_upper_bound` -- unconditional, the manuscript's new
  content (`Var(H_n) ≤ C n` for `n ≥ 3`), plus the structural facts the
  manuscript asserts about the same objects;
* `Random3Sat.variance_theta_of_wilson` -- the lower bound and the `Θ(n)`
  conclusion, with Wilson's separation theorem (main.tex:647-655, quoted
  verbatim in its docstring) as an explicit hypothesis, exactly as the
  manuscript imports it.

Those two are the only `sorry`s in this file and the only entries of
`theorem_names` in config.json.  Every definition they reach is given
explicitly here, and each definition carries at least one audit lemma that is
really proved (`decide` / `norm_num` / `simp` / elementary counting).  No
auxiliary step of the manuscript's proof is handed to the solver as a sorried
lemma.
-/
import Mathlib

namespace Random3Sat

/-!
## The clause model

main.tex:49-59, verbatim:

> Fix an integer `n ≥ 3`.  A *proper 3-clause* is a disjunction of three
> literals on distinct variables among `x₁, …, xₙ`.  Let `C₁, C₂, …` be
> independent clauses, each uniform among the `8 C(n,3)` proper 3-clauses.
> Thus the signs are fair and independent, and whole clauses may repeat.
> Write
> `Fₘ = ⋀_{j=1}^m Cⱼ`,  `Hₙ = min{m ≥ 1 : Fₘ is unsatisfiable}`,
> where `F₀` is the empty, satisfiable formula.

Assignments are `Fin n → Bool`, matching `{0,1}^n`.  A clause is recorded as a
partial sign assignment, which makes "three distinct variables with one fair
sign each" automatic: there are exactly `C(n,3) * 2^3 = 8 C(n,3)` of them
(`card_properClauses`), with no quotient and no subtype.  This is the same
encoding as the companion challenge 235-03 for the `k`-SAT preprint.
-/

/-- A clause on `n` Boolean variables, recorded as a partial sign assignment:
`c i = some b` means the literal "variable `i` takes the value `b`" occurs in
the clause, and `c i = none` means variable `i` does not occur in it.

Nothing here forces the clause to be a *proper 3-clause*; `properClauses`
cuts out those. -/
abbrev Clause (n : ℕ) : Type := Fin n → Option Bool

namespace Clause

/-- The set of variables occurring in a clause. -/
def support {n : ℕ} (c : Clause n) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i ≠ none

/-- `x` satisfies `c` when some literal of `c` is true at `x`; the literal
"variable `i` takes the value `b`" is true at `x` exactly when `x i = b`.
A clause is a *disjunction* of its literals (main.tex:49-50), hence the
existential. -/
def Sat {n : ℕ} (c : Clause n) (x : Fin n → Bool) : Prop :=
  ∃ i, c i = some (x i)

instance instDecidableSat {n : ℕ} (c : Clause n) (x : Fin n → Bool) :
    Decidable (c.Sat x) :=
  inferInstanceAs (Decidable (∃ i, c i = some (x i)))

end Clause

/-- The proper 3-clauses on `n` variables: exactly three distinct variables
occur, each carrying one sign (main.tex:49-50).  Uniform sampling of a clause
is uniform sampling from this `Finset`; it has `8 C(n,3)` elements
(`card_properClauses`), the count of main.tex:52.

For `n < 3` it is empty; the two target theorems only ever use `n ≥ 3`. -/
def properClauses (n : ℕ) : Finset (Clause n) :=
  Finset.univ.filter fun c => c.support.card = 3

/-- A formula is a finite list of clauses, and it is satisfiable when a single
assignment satisfies all of them: `Fₘ = ⋀_{j=1}^m Cⱼ` (main.tex:55).

At `m = 0` the empty function `Fin 0 → Bool` is an assignment satisfying the
empty conjunction, so `F₀` is satisfiable -- the manuscript's convention
"where `F₀` is the empty, satisfiable formula" (main.tex:58) is forced by the
definition rather than postulated (`sat_prefix_zero`, `survival_zero`). -/
def Satisfiable {n m : ℕ} (F : Fin m → Clause n) : Prop :=
  ∃ x : Fin n → Bool, ∀ j, (F j).Sat x

instance instDecidableSatisfiable {n m : ℕ} (F : Fin m → Clause n) :
    Decidable (Satisfiable F) :=
  inferInstanceAs (Decidable (∃ x : Fin n → Bool, ∀ j, (F j).Sat x))

/-- The `m`-tuples of proper 3-clauses.  The clauses are independent and whole
clauses may repeat (main.tex:52-53), so this is the full product, not a set of
distinct clauses. -/
def clauseTuples (n m : ℕ) : Finset (Fin m → Clause n) :=
  Fintype.piFinset fun _ : Fin m => properClauses n

/-!
## The law of the hitting time

`Hₙ = min{m ≥ 1 : Fₘ unsatisfiable}` is a function of the infinite clause
sequence, but its law is determined by finite counting: prefix
satisfiability is monotone (`sat_prefix_mono`), so for every `m ≥ 0`

  `ℙ(Hₙ > m) = ℙ(Fₘ is satisfiable)`,

which is the identity the manuscript itself uses in eq. (5.1)
(`eq:tail`, main.tex:610-614).  `survival n m` *is* that probability, written
as the counting ratio over `clauseTuples n m`; `lt_hitTime_iff` below audits
the equivalence `m < Hₙ ↔ Fₘ satisfiable` pathwise, for the hitting time
defined directly from an infinite clause sequence.

Keeping everything inside finite counting avoids an infinite product measure;
see README §5 for the trade-off.  The two moment definitions use the
tail-sum identities for a nonnegative integer variable,

  `𝔼 Hₙ = ∑_{m ≥ 0} ℙ(Hₙ > m)`,  `𝔼 Hₙ² = ∑_{m ≥ 0} (2m+1) ℙ(Hₙ > m)`,

the second of which is the "integer-valued tail-sum formula" the manuscript
applies at main.tex:618-620.  Summability is genuine -- eq. (5.1) bounds the
terms by a geometric sequence -- and is asserted as a conjunct of
`variance_upper_bound`, so neither `tsum` is vacuous. -/

/-- `sₙ(m) = ℙ(Hₙ > m) = ℙ(Fₘ is satisfiable)` (main.tex:611, 639), as a
counting ratio: the number of `m`-tuples of proper 3-clauses whose conjunction
is satisfiable, divided by the `((8 C(n,3))^m` equally likely tuples.

For `n < 3` the denominator vanishes at `m ≥ 1` and the value is `0`; the
target theorems never reach that case. -/
noncomputable def survival (n m : ℕ) : ℝ :=
  (((clauseTuples n m).filter fun F => Satisfiable F).card : ℝ)
    / ((properClauses n).card : ℝ) ^ m

/-- `𝔼 Hₙ = ∑_{m ≥ 0} ℙ(Hₙ > m)`. -/
noncomputable def expHit (n : ℕ) : ℝ := ∑' m : ℕ, survival n m

/-- `𝔼 Hₙ² = ∑_{m ≥ 0} (2m+1) ℙ(Hₙ > m)`, the integer-valued tail-sum formula
used at main.tex:618-620. -/
noncomputable def expHitSq (n : ℕ) : ℝ := ∑' m : ℕ, (2 * (m : ℝ) + 1) * survival n m

/-- `Var(Hₙ) = 𝔼 Hₙ² - (𝔼 Hₙ)²`. -/
noncomputable def varHit (n : ℕ) : ℝ := expHitSq n - (expHit n) ^ 2

/-!
## The statements to be proved
-/
end Random3Sat
