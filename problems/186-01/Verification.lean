import FinalProof

example :
    ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, r ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ f : OpenAIMath186Extension.Config n r → Bool,
        OpenAIMath186Extension.VertexInvariant f →
        OpenAIMath186Extension.variance p f ≤
          (C / Real.rpow (Real.log (n : ℝ)) ((r : ℝ) / ((r : ℝ) - 1))) *
            OpenAIMath186Extension.totalInfluence p f := ProofTarget_186

#check ProofTarget_186
#print axioms ProofTarget_186
