import PaperContext
import OAI.Probability.SATVariance.FiniteVariance
import OAI.Probability.SATVariance.MarkovReplacement
import OAI.Probability.SATVariance.LifetimePotential
import OAI.Probability.SATVariance.WeightedRewards
import OAI.Probability.SATVariance.OmissionCompression
import OAI.Probability.SATVariance.CappedUpper
import OAI.Probability.SATVariance.CountMoments
import OAI.Probability.SATVariance.LifetimeSharpness
import OAI.Probability.SATVariance.CapBridge
import OAI.Probability.SATVariance.FailureWindows
import ProofSteps

theorem ProofTarget_0 :
And
  (∀ (n : Nat),
    @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) n →
      And
        (@Eq.{1} Nat (@Finset.card.{0} (Random3Sat.Clause n) (Random3Sat.properClauses n))
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
            (n.choose (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))
        (And
          (@Eq.{1} Real (Random3Sat.survival n (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
          (And
            (∀ (m : Nat),
              And
                (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (Random3Sat.survival n m))
                (@LE.le.{0} Real Real.instLE (Random3Sat.survival n m)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
            (And
              (∀ (m : Nat),
                @LE.le.{0} Real Real.instLE
                  (Random3Sat.survival n
                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) m
                      (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                  (Random3Sat.survival n m))
              (And
                (∀ (m : Nat),
                  @LE.le.{0} Real Real.instLE (Random3Sat.survival n m)
                    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                      (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@OfNat.ofNat.{0} Real (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                        n)
                      (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 7)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 7) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))
                                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))))))
                          (@OfNat.ofNat.{0} Real (nat_lit 8)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
                                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))))
                        m)))
                (And
                  (@Summable.{0, 0} Real Nat Real.instAddCommMonoid
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (fun (m : Nat) => Random3Sat.survival n m) (SummationFilter.unconditional.{0} Nat))
                  (And
                    (@Summable.{0, 0} Real Nat Real.instAddCommMonoid
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (fun (m : Nat) =>
                        @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                              (@OfNat.ofNat.{0} Real (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                                  (@Nat.instAtLeastTwoHAddOfNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Nat.instNeZeroSucc
                                      (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                              (@Nat.cast.{0} Real Real.instNatCast m))
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
                          (Random3Sat.survival n m))
                      (SummationFilter.unconditional.{0} Nat))
                    (@LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                      (Random3Sat.varHit n)))))))))
  (@Exists.{1} Real fun (C : Real) =>
    ∀ (n : Nat),
      @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) n →
        @LE.le.{0} Real Real.instLE (Random3Sat.varHit n)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) C
            (@Nat.cast.{0} Real Real.instNatCast n)))
 := by
  skip
  constructor
  intro n hn
  constructor
  exact ProofSteps.card_properClauses n hn
  exact ⟨ProofSteps.survival_zero n, (fun m => ProofSteps.survival_bounds n m hn), ProofSteps.survival_mono n hn, ProofSteps.survival_tail n hn, ProofSteps.survival_summable n hn, ProofSteps.weighted_survival_summable n hn, ProofSteps.var_nonneg n hn⟩
  obtain ⟨D, hD, hcap⟩ := ProofSteps.capped_variance_linear
  obtain ⟨C, hC, hstream⟩ := ProofSteps.uncapped_stream_variance_linear
  refine ⟨C + 10240, ?_⟩
  intro n hn
  by_cases hn6 : 6 ≤ n
  · rw [ProofSteps.variance_representation_bridge n hn]
    calc
     ProbabilityTheory.variance (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n 3 → ℝ) (OAI.RandomKSAT.streamLaw n 3) ≤ C * (n : ℝ) := hstream n hn6
     _ ≤ (C + 10240) * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have hs := ProofSteps.small_n_variance_bound n hn (Nat.lt_of_not_ge hn6)
    have hp : 0 ≤ C * (n : ℝ) := mul_nonneg hC (Nat.cast_nonneg n)
    nlinarith
