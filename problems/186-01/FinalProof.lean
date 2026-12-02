import PaperContext
import OAI.Combinatorics.SharpThreshold.VarianceReduction
import OAI.Combinatorics.SharpThreshold.SpectralBounds
import OAI.Combinatorics.SharpThreshold.FourierBasis
import OAI.Combinatorics.SharpThreshold.FourierDirichlet
import OAI.Combinatorics.SharpThreshold.FourierVariance
import OAI.Combinatorics.SharpThreshold.FourierRestriction
import OAI.Combinatorics.SharpThreshold.RestrictionMassSubtype
import OAI.Combinatorics.SharpThreshold.LowDegree
import OAI.Combinatorics.SharpThreshold.BlockLowDegree
import OAI.Combinatorics.SharpThreshold.BlockAverage
import OAI.Combinatorics.SharpThreshold.RestrictionInfluence
import OAI.Combinatorics.SharpThreshold.BlockCounting
import OAI.Combinatorics.SharpThreshold.BlockSymmetry
import OAI.Combinatorics.SharpThreshold.InfluenceReindex
import OAI.Combinatorics.SharpThreshold.BooleanDerivative
import ProofSteps

theorem ProofTarget_186 :
∀ (r : Nat),
  @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) r →
    @Exists.{1} Real fun (C : Real) =>
      And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) C)
        (∀ (n : Nat),
          @LE.le.{0} Nat instLENat r n →
            ∀ (p : Real),
              @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  p →
                @LT.lt.{0} Real Real.instLT p
                    (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) →
                  ∀ (f : OpenAIMath186Extension.Config n r → Bool),
                    @OpenAIMath186Extension.VertexInvariant n r f →
                      @LE.le.{0} Real Real.instLE (@OpenAIMath186Extension.variance n r p f)
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) C
                            ((Real.log (@Nat.cast.{0} Real Real.instNatCast n)).rpow
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@Nat.cast.{0} Real Real.instNatCast r)
                                (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                                  (@Nat.cast.{0} Real Real.instNatCast r)
                                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))))
                          (@OpenAIMath186Extension.totalInfluence n r p f)))
 := by
  have __assembly_complete : (∀ (r : Nat),
    @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) r →
      @Exists.{1} Real fun (C : Real) =>
        And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) C)
          (∀ (n : Nat),
            @LE.le.{0} Nat instLENat r n →
              ∀ (p : Real),
                @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    p →
                  @LT.lt.{0} Real Real.instLT p
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) →
                    ∀ (f : OpenAIMath186Extension.Config n r → Bool),
                      @OpenAIMath186Extension.VertexInvariant n r f →
                        @LE.le.{0} Real Real.instLE (@OpenAIMath186Extension.variance n r p f)
                          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                            (@HDiv.hDiv.{0, 0, 0} Real Real Real
                              (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) C
                              ((Real.log (@Nat.cast.{0} Real Real.instNatCast n)).rpow
                                (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                  (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                  (@Nat.cast.{0} Real Real.instNatCast r)
                                  (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                                    (@Nat.cast.{0} Real Real.instNatCast r)
                                    (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))))
                            (@OpenAIMath186Extension.totalInfluence n r p f)))) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat),
      @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) r →
        @Exists.{1} Real fun (C : Real) =>
          And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) C)
            (∀ (n : Nat),
              @LE.le.{0} Nat instLENat r n →
                ∀ (p : Real),
                  @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                      p →
                    @LT.lt.{0} Real Real.instLT p
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) →
                      ∀ (f : OpenAIMath186Extension.Config n r → Bool),
                        @OpenAIMath186Extension.VertexInvariant n r f →
                          @LE.le.{0} Real Real.instLE (@OpenAIMath186Extension.variance n r p f)
                            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) C
                                ((Real.log (@Nat.cast.{0} Real Real.instNatCast n)).rpow
                                  (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                    (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                    (@Nat.cast.{0} Real Real.instNatCast r)
                                    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                                      (@Nat.cast.{0} Real Real.instNatCast r)
                                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))))
                              (@OpenAIMath186Extension.totalInfluence n r p f))));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∃ N : Nat, 3 ≤ N ∧ r < N ∧ ∀ n : Nat, N ≤ n → (r + 1 ≤ Nat.sqrt n) ∧ (Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) ∧ ((r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) ∧ (((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (hnr : r ≤ n) (hnN : n < N) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f), OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f);
    ∀ (h_threshold_exists : __assembly_child0),
    ∀ (h_large_case : __assembly_child1),
    ∀ (h_small_case : __assembly_child2),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro h_threshold_exists h_large_case h_small_case
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2
      exact (by
        intro r hr
        obtain ⟨N, hN3, hrN, hcond⟩ := h_threshold_exists r hr
        refine ⟨max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4), ?_, ?_⟩
        · have hrpos : (0:Real) < (r:Real) := (Nat.cast_pos (α := Real)).mpr (by omega : 0 < r)
          have hpow : (0:Real) ≤ (192*(r:Real)) ^ ((r:Real)/((r:Real)-1)) := le_of_lt (Real.rpow_pos_of_pos (mul_pos (by norm_num) hrpos) _)
          have h2 : (0:Real) < (2:Real)*(r:Real) := mul_pos (by norm_num) hrpos
          exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · intro n hn p hp hp1 f hf
          by_cases h : N ≤ n
          · obtain ⟨h1,h2,h3,h4⟩ := hcond n h
            exact h_large_case r hr N hN3 n p hp hp1 f hf h1 h2 h3 h4
          · exact h_small_case r hr N hN3 n hn (lt_of_not_ge h) p hp hp1 f hf
      )) (@ProofSteps.threshold_exists) (@ProofSteps.large_case) (@ProofSteps.small_case)
  apply __assembly_complete
  all_goals assumption
