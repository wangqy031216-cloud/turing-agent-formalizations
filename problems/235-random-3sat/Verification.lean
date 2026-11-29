import FinalProof
namespace Random3Sat
theorem variance_upper_bound :
    (∀ n : ℕ, 3 ≤ n →
        -- 1. the clause count of main.tex:52.
        (properClauses n).card = 8 * n.choose 3 ∧
        -- 2. `F₀` is satisfiable (main.tex:58).
        survival n 0 = 1 ∧
        -- 3. `sₙ(m)` is a probability.
        (∀ m : ℕ, 0 ≤ survival n m ∧ survival n m ≤ 1) ∧
        -- 4. `sₙ` is nonincreasing.
        (∀ m : ℕ, survival n (m + 1) ≤ survival n m) ∧
        -- 5. eq. (5.1) `eq:tail`, main.tex:610-614.
        (∀ m : ℕ, survival n m ≤ 2 ^ n * (7 / 8 : ℝ) ^ m) ∧
        -- 6. finiteness of the first two moments (main.tex:615-616).
        Summable (fun m : ℕ => survival n m) ∧
        Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * survival n m) ∧
        -- 7. the variance is nonnegative.
        0 ≤ varHit n) ∧
      -- 8. `thm:main`, upper half: `Var(Hₙ) ≤ C n` for `n ≥ 3`.
      (∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → varHit n ≤ C * (n : ℝ)) := by
  exact ProofTarget_0
#print axioms variance_upper_bound
end Random3Sat
