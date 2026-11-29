import PaperContext
import OAI.Combinatorics.SharpThreshold.FourierBasis
import OAI.Combinatorics.SharpThreshold.FourierDirichlet
import OAI.Combinatorics.SharpThreshold.FourierVariance
import OAI.Combinatorics.SharpThreshold.VarianceReduction
import OAI.Combinatorics.SharpThreshold.ProductReindex
import OAI.Combinatorics.SharpThreshold.LowDegree
import OAI.Combinatorics.SharpThreshold.GraphBlockCapture
import OAI.Combinatorics.SharpThreshold.BlockCapture
import OAI.Combinatorics.SharpThreshold.BlockAverage
import OAI.Combinatorics.SharpThreshold.SupportIncidence
import OAI.Combinatorics.SharpThreshold.BlockIncidence
import OAI.Combinatorics.SharpThreshold.BlockParameters
import OAI.Combinatorics.SharpThreshold.BlockSize
import OAI.Combinatorics.SharpThreshold.SupportDegree
import OAI.Combinatorics.ProgressionColoring.GenericAsymptotics
import OAI.Combinatorics.SharpThreshold.BlockLowDegree
import OAI.Combinatorics.SharpThreshold.GraphRestrictionInfluence
import OAI.Combinatorics.SharpThreshold.BlockInfluence
import OAI.Combinatorics.SharpThreshold.RestrictionMassSubtype
import OAI.Combinatorics.SharpThreshold.RestrictionInfluence
import OAI.Combinatorics.SharpThreshold.BlockOrbitSubtype
import OAI.Combinatorics.SharpThreshold.BlockOrbits
import OAI.Combinatorics.SharpThreshold.BlockRestrictionSymmetry
import OAI.Probability.RandomSAT.Replacement
import OAI.Combinatorics.SharpThreshold.BlockCounting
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
  intro r hr
  classical
  rcases ProofSteps.large_n_choice r hr with ⟨N, hNr, hNprop⟩
  let α : ℝ := (r : ℝ) / ((r : ℝ) - 1)
  let A : ℝ := (2 : ℝ) * (r : ℝ) + ((192 : ℝ) * (r : ℝ)).rpow α
  let B : ℝ := (Real.log (N : ℝ)).rpow α / 4
  refine ⟨max A B, ?_, ?_⟩
  have hA_pos : 0 < A := by
    dsimp [A, α]
    positivity
  exact lt_of_lt_of_le hA_pos (le_max_left A B)
  intro n hn p hp hp1 f hf
  classical
  by_cases hsmall : n < N
  case' pos =>
    have hn3 : (3 : ℕ) ≤ n := le_trans hr hn
    have hn1 : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn3
    have hn0 : (0 : ℕ) < n := lt_trans (by norm_num) hn1
    have hlogpos_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hN1 : (1 : ℕ) < N := lt_trans (lt_of_lt_of_le (by norm_num) hr) hNr
    have hlogpos_N : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  case' pos =>
    have hsmall_bound : OpenAIMath186Extension.variance p f ≤ OpenAIMath186Extension.totalInfluence p f / 4 :=
        ProofSteps.completion_small_n hp hp1 f
  case' pos =>
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
        exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast le_of_lt hsmall)
  case' pos =>
    have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnum_nonneg : 0 ≤ (r : ℝ) := by exact_mod_cast (Nat.zero_le r)
    have hden_pos : (0 : ℝ) < (r : ℝ) - 1 := by nlinarith [hr_real]
    have hα_nonneg : 0 ≤ α := by
        dsimp [α]
        exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  case' pos =>
    have hpow_le : (Real.log (n : ℝ)).rpow α ≤ (Real.log (N : ℝ)).rpow α := by
        exact Real.rpow_le_rpow (le_of_lt hlogpos_n) hlog_le hα_nonneg
  case' pos =>
    unfold OpenAIMath186Extension.totalInfluence OpenAIMath186Extension.edgeInfluence
  case' pos =>
    apply le_trans hsmall_bound
  case' pos =>
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 3) hr)
    have hα_pos : 0 < α := by
      dsimp [α]
      exact div_pos hr_pos hden_pos
    have hden_rpow_pos : 0 < (Real.log (n : ℝ)).rpow α := by
      exact Real.rpow_pos_of_pos hlogpos_n α
  case' pos =>
    have htotal_nonneg : 0 ≤ OpenAIMath186Extension.totalInfluence p f := by
      classical
      unfold OpenAIMath186Extension.totalInfluence OpenAIMath186Extension.edgeInfluence
      refine Finset.sum_nonneg ?_
      intro e he
      refine Finset.sum_nonneg ?_
      intro x hx
      split_ifs with hdiff
      · unfold OpenAIMath186Extension.weight
        refine Finset.prod_nonneg ?_
        intro i hi
        by_cases hxi : x i
        · simp [hxi, le_of_lt hp]
        · simp [hxi]
          exact le_of_lt hp1
      · norm_num
  case' pos =>
    change OpenAIMath186Extension.totalInfluence p f / 4 ≤
      max A B / (Real.log (n : ℝ)).rpow α * OpenAIMath186Extension.totalInfluence p f
    have hcoef : (1 : ℝ) / 4 ≤ max A B / (Real.log (n : ℝ)).rpow α := by
      apply (le_div_iff₀ hden_rpow_pos).2
      calc
        (1 : ℝ) / 4 * (Real.log (n : ℝ)).rpow α
            ≤ (1 : ℝ) / 4 * (Real.log (N : ℝ)).rpow α := by
                exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ = B := by
                dsimp [B]
                ring
        _ ≤ max A B := le_max_right A B
    have hmul := mul_le_mul_of_nonneg_right hcoef htotal_nonneg
    calc
      OpenAIMath186Extension.totalInfluence p f / 4 = (1 : ℝ) / 4 * OpenAIMath186Extension.totalInfluence p f := by ring
      _ ≤ max A B / (Real.log (n : ℝ)).rpow α * OpenAIMath186Extension.totalInfluence p f := hmul
  case' neg =>
    have hNn : N ≤ n := le_of_not_gt hsmall
    let m : ℕ := Nat.floor (Real.sqrt (n : ℝ))
    have hblock :
        r + 1 ≤ m ∧
          Real.log (n : ℝ) / 3 ≤ Real.log (m : ℝ) ∧
            (r : ℝ) * (Real.log (n : ℝ)).rpow α / Real.sqrt (n : ℝ) ≤ 1 / 2 ∧
              ((m : ℝ) ^ (-1 / 4 : ℝ)) * (Real.log (n : ℝ)).rpow α ≤ 1 := by
      simpa [m, α] using hNprop n hNn
    rcases hblock with ⟨hm_ge, hlog_m, hcap3, hfourth⟩
  case' neg =>
      have hn3 : (3 : ℕ) ≤ n := le_trans hr hn
      have hn1 : (1 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn3
      have hn0 : (0 : ℕ) < n := lt_trans (by norm_num) hn1
      have hr2 : (2 : ℕ) ≤ r := le_trans (by norm_num) hr
      have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hden_pos : (0 : ℝ) < (r : ℝ) - 1 := by nlinarith [hr_real]
      have hnum_nonneg : 0 ≤ (r : ℝ) := by exact_mod_cast (Nat.zero_le r)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 3) hr)
      have hα_nonneg : 0 ≤ α := by
        dsimp [α]
        exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
      have hα_pos : 0 < α := by
        dsimp [α]
        exact div_pos hr_pos hden_pos
      have hlogpos_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
      have hden_rpow_pos : 0 < (Real.log (n : ℝ)).rpow α := Real.rpow_pos_of_pos hlogpos_n α
      have hm_large : 4 ≤ m := by omega
      have hm_gt_one : (1 : ℕ) < m := lt_of_lt_of_le (by norm_num) hm_large
      have hm_ge2 : 2 ≤ m := le_trans (by norm_num) hm_large
      have hlogpos_m : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm_gt_one)
      have hp1_sub_pos : 0 < 1 - p := by linarith [hp1]
      have hpsd_pos : 0 < p * (1 - p) := mul_pos hp hp1_sub_pos
      have hsigma_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hpsd_pos
  case' neg =>
    have hm_le : m ≤ n := by
      dsimp [m]
      apply Nat.floor_le_of_le
      have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hn1)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity),
        sq_nonneg (Real.sqrt (n : ℝ) - 1)]
    have htotal_nonneg : 0 ≤ OpenAIMath186Extension.totalInfluence p f := by
      classical
      unfold OpenAIMath186Extension.totalInfluence
      apply Finset.sum_nonneg
      intro e he
      rw [← ProofSteps.influence_eq_edgeInfluence f e]
      exact OAI.Problem313.Reindex.influence_nonneg (le_of_lt hp) (le_of_lt hp1) f e
    let σ : ℝ := Real.sqrt (p * (1 - p))
    let k : ℝ := σ * Real.log (m : ℝ) / 64
    let L : ℝ := (k / (r : ℝ)).rpow α
  case' neg =>
    have hm_sqrt_le : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
      simpa [m] using Nat.floor_le (show (0 : ℝ) ≤ Real.sqrt (n : ℝ) by positivity)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
      exact Real.sqrt_pos_of_pos (by exact_mod_cast hn0)
    have hk_pos : 0 < k := by
      dsimp [k]
      exact div_pos (mul_pos hsigma_pos hlogpos_m) (by norm_num)
    have hL_pos : 0 < L := by
      dsimp [L]
      exact Real.rpow_pos_of_pos (div_pos hk_pos hr_pos) α
  case' neg =>
    have hk_def : k = σ * Real.log (m : ℝ) / 64 := rfl
    have hL_def : L = (k / (r : ℝ)).rpow α := rfl
  case' neg =>
    have hsigma_le_half : σ ≤ (1 / 2 : ℝ) := by
      simpa [σ] using (OAI.Problem313.block_scale_le_half p)
    have hlog_m_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
      exact Real.log_le_log (by exact_mod_cast (lt_trans (by norm_num) hm_gt_one)) (by exact_mod_cast hm_le)
    have hk_le_logn : k ≤ Real.log (n : ℝ) := by
      dsimp [k]
      nlinarith [hsigma_le_half, hlog_m_le, hlogpos_m, hlogpos_n]
    have hbase_le : k / (r : ℝ) ≤ Real.log (n : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      nlinarith [hk_le_logn, hr_real, hlogpos_n]
    have hL_le_logpow : L ≤ (Real.log (n : ℝ)).rpow α := by
      rw [hL_def]
      exact Real.rpow_le_rpow (div_nonneg (le_of_lt hk_pos) (le_of_lt hr_pos)) hbase_le hα_nonneg
  case' neg =>
    skip
  case' neg =>
    have hm1 : (1 : ℕ) ≤ m := by omega
  case' neg =>
    skip
    skip
  case' neg =>
    have hn_real_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hroot_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt hn_real_gt_one)
    have hden_pos : 0 < (n : ℝ) - 1 := sub_pos.mpr hn_real_gt_one
  case' neg =>
    have hratio : (((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [Nat.cast_sub hm1, Nat.cast_sub (le_of_lt hn1)]
      norm_num
      have hstep : ((m : ℝ) - 1) / ((n : ℝ) - 1) ≤
          (Real.sqrt (n : ℝ) - 1) / ((n : ℝ) - 1) := by
        exact div_le_div_of_nonneg_right (by nlinarith [hm_sqrt_le]) (le_of_lt hden_pos)
      have hfactor : (Real.sqrt (n : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 / Real.sqrt (n : ℝ) := by
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hden_pos]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity), hroot_ge_one]
      exact le_trans hstep (by simpa [div_eq_mul_inv, one_mul] using hfactor)
  case' neg =>
    have hratio_nonneg : 0 ≤ ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      refine div_nonneg ?_ ?_
      · exact_mod_cast Nat.zero_le (m - 1)
      · exact le_of_lt (by exact_mod_cast (Nat.sub_pos_of_lt hn1))
  case' neg =>
    have hprod_le : L * (((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
          (Real.log (n : ℝ)).rpow α * (1 / Real.sqrt (n : ℝ)) := by
      exact mul_le_mul hL_le_logpow hratio hratio_nonneg (le_of_lt hden_rpow_pos)
    have hcap_le : (r : ℝ) * (L * (((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) ≤
          (r : ℝ) * ((Real.log (n : ℝ)).rpow α * (1 / Real.sqrt (n : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hprod_le (le_of_lt hr_pos)
    have hcap : (r : ℝ) * L * ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
      calc
        (r : ℝ) * L * ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
            = (r : ℝ) * (L * (((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) := by ring
        _ ≤ (r : ℝ) * ((Real.log (n : ℝ)).rpow α * (1 / Real.sqrt (n : ℝ))) := hcap_le
        _ = (r : ℝ) * (Real.log (n : ℝ)).rpow α / Real.sqrt (n : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) := hcap3
  case' neg =>
    have lowMass :
        (∑ S : Finset (OpenAIMath186Extension.Edge n r) with 1 ≤ S.card ∧ (S.card : ℝ) ≤ L,
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
          ≤ (2 : ℝ) * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f := by
      simpa [σ] using (ProofSteps.captured_low_degree_mass hp hp1 f hf hm_ge hm_le hr2 hk_def hL_def hcap)
  case' neg =>
    have lowScaled :
        (∑ S : Finset (OpenAIMath186Extension.Edge n r) with 1 ≤ S.card ∧ (S.card : ℝ) ≤ L,
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
          ≤ (2 * (r : ℝ) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f := by
      exact ProofSteps.completion_low_degree_scale hr hm_ge hm_le hfourth lowMass htotal_nonneg
  case' neg =>
    have highTail :
        (∑ S : Finset (OpenAIMath186Extension.Edge n r) with L < (S.card : ℝ),
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
          ≤ ((p * (1 - p)) / L) * OpenAIMath186Extension.totalInfluence p f := by
      exact ProofSteps.completion_high_degree_tail hp hp1 f hL_pos
  have hα_le_two : α ≤ 2 := by
    simpa [α] using (ProofSteps.completion_alpha_le_two hr_real)
  case' neg =>
    have hsigma_le_one : σ ≤ 1 := by linarith
  case' neg =>
    have hsigma_sq : p * (1 - p) = σ ^ (2 : ℕ) := by
      dsimp [σ]
      exact (Real.sq_sqrt (le_of_lt hpsd_pos)).symm
  case' neg =>
    have hL_arg : L = (σ * Real.log ↑m / (64 * ↑r)).rpow α := by
      rw [hL_def, hk_def]
      congr 1
      ring
  case' neg =>
    have hbias : σ ^ (2 : ℕ) / L ≤ ((192 * (r : ℝ)).rpow α) / (Real.log (n : ℝ)).rpow α := by
      simpa using (ProofSteps.completion_bias_cancel_v2 (r := (r : ℝ)) (α := α) (σ := σ)
        (logm := Real.log (m : ℝ)) (logn := Real.log (n : ℝ)) (L := L)
        hr_pos hsigma_pos hsigma_le_one hα_nonneg hα_le_two hlogpos_m hlogpos_n hlog_m hL_arg)
  case' neg =>
    have hbias_p : (p * (1 - p)) / L ≤ ((192 * (r : ℝ)).rpow α) / (Real.log (n : ℝ)).rpow α := by
      simpa [← hsigma_sq] using hbias
  case' neg =>
    have hhighScaled :
        (∑ S : Finset (OpenAIMath186Extension.Edge n r) with L < (S.card : ℝ),
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
          ≤ (((192 * (r : ℝ)).rpow α) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f := by
      calc
        (∑ S : Finset (OpenAIMath186Extension.Edge n r) with L < (S.card : ℝ),
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
            ≤ ((p * (1 - p)) / L) * OpenAIMath186Extension.totalInfluence p f := highTail
        _ ≤ (((192 * (r : ℝ)).rpow α) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f := by
          exact mul_le_mul_of_nonneg_right hbias_p htotal_nonneg
  case' neg =>
    rw [ProofSteps.variance_eq_coeff hp hp1 f]
  have hsplit :
      (∑ S : Finset (OpenAIMath186Extension.Edge n r) with S.Nonempty,
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
        ≤ (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
            (1 ≤ S.card ∧ (S.card : ℝ) ≤ L) ∨ L < (S.card : ℝ),
            (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [Finset.mem_filter] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hS with ⟨huniv, hnonempty⟩
      have hcard : 1 ≤ S.card := Finset.card_pos.mpr hnonempty
      by_cases hhigh : L < (S.card : ℝ)
      · right
        exact hhigh
      · left
        exact ⟨hcard, le_of_not_gt hhigh⟩
    · intro S hS hnot
      exact sq_nonneg _
  have hlow_high_disj :
      Disjoint
        (Finset.univ.filter (fun S : Finset (OpenAIMath186Extension.Edge n r) => 1 ≤ S.card ∧ (S.card : ℝ) ≤ L))
        (Finset.univ.filter (fun S : Finset (OpenAIMath186Extension.Edge n r) => L < (S.card : ℝ))) := by
    rw [Finset.disjoint_left]
    intro S hlow hhigh
    simp only [Finset.mem_filter] at hlow hhigh
    rcases hlow with ⟨hlow_univ, hle⟩
    rcases hhigh with ⟨hhigh_univ, hlt⟩
    exact (not_le_of_gt hlt) hle.2
  have hsplit2 :
      (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
          (1 ≤ S.card ∧ (S.card : ℝ) ≤ L) ∨ L < (S.card : ℝ),
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
      = (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
          1 ≤ S.card ∧ (S.card : ℝ) ≤ L,
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
        + (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
          L < (S.card : ℝ),
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := by
    rw [Finset.filter_or
        (fun S : Finset (OpenAIMath186Extension.Edge n r) => 1 ≤ S.card ∧ (S.card : ℝ) ≤ L)
        (fun S : Finset (OpenAIMath186Extension.Edge n r) => L < (S.card : ℝ))
        Finset.univ]
    rw [Finset.sum_union hlow_high_disj]
  change (∑ S : Finset (OpenAIMath186Extension.Edge n r) with S.Nonempty,
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) ≤
      (max A B / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f
  calc
      (∑ S : Finset (OpenAIMath186Extension.Edge n r) with S.Nonempty,
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
        ≤ (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
            (1 ≤ S.card ∧ (S.card : ℝ) ≤ L) ∨ L < (S.card : ℝ),
            (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := hsplit
      _ = (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
          1 ≤ S.card ∧ (S.card : ℝ) ≤ L,
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
        + (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
          L < (S.card : ℝ),
          (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := hsplit2
      _ ≤ ((2 * (r : ℝ) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f)
        + ((((192 * (r : ℝ)).rpow α) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f) := by
          exact add_le_add lowScaled hhighScaled
      _ = (((2 * (r : ℝ) + ((192 * (r : ℝ)).rpow α)) / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f) := by
          ring
      _ ≤ ((max A B / (Real.log (n : ℝ)).rpow α) * OpenAIMath186Extension.totalInfluence p f) := by
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left A B) (le_of_lt hden_rpow_pos))
            htotal_nonneg
