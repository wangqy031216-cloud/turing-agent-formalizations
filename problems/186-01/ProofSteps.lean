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

lemma ProofSteps.completion_high_degree_div {T I L σ2 : ℝ}
    (hL : 0 < L) (h : L * T ≤ σ2 * I) :
    T ≤ (σ2 / L) * I
 := by
  rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hL]
  nlinarith [h]

lemma ProofSteps.completion_low_degree_factor {n r m : ℕ}
    (hr : 3 ≤ r)
    (hm_ge : r + 1 ≤ m)
    (hm_le : m ≤ n)
    (hfourth : ((m : ℝ) ^ (-1 / 4 : ℝ)) *
      (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1) :
    (2 * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ)) ≤
      (2 * (r : ℝ)) /
        (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))
 := by
    have h4_le_r1 : 4 ≤ r + 1 := Nat.succ_le_succ hr
    have h4_le_n : 4 ≤ n := le_trans h4_le_r1 (le_trans hm_ge hm_le)
    have hn_nat : 1 < n := lt_of_lt_of_le (by norm_num : 1 < 4) h4_le_n
    have hn_real : 1 < (n : ℝ) := by exact_mod_cast hn_nat
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn_real
    have hdenpos : 0 < (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) :=
      Real.rpow_pos_of_pos hlogpos _
    have hnonneg : 0 ≤ 2 * (r : ℝ) :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast (Nat.zero_le r))
    have hmain := mul_le_mul_of_nonneg_left hfourth hnonneg
    rw [le_div_iff₀ hdenpos]
    calc
      (2 * (r : ℝ) * ((m : ℝ) ^ (-1 / 4 : ℝ))) *
          (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) =
          (2 * (r : ℝ)) *
            (((m : ℝ) ^ (-1 / 4 : ℝ)) *
              (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))) := by ring
      _ ≤ (2 * (r : ℝ)) * 1 := hmain
      _ = 2 * (r : ℝ) := by ring

lemma ProofSteps.mean_eq_coeff_empty {n r : ℕ} {p : ℝ}
    (f : OpenAIMath186Extension.Config n r → Bool) :
    OpenAIMath186Extension.mean p f =
      OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) ∅
 := by
  unfold OpenAIMath186Extension.mean OAI.Problem313.BiasedFourier.coeff OAI.Problem313.BiasedFourier.char
  simp [OpenAIMath186Extension.weight, OAI.Problem313.BiasedFourier.weight, OAI.Problem313.BiasedFourier.scalarWeight]
  congr 1 with x
  simp

lemma ProofSteps.sum_erase_eq_filter_nonempty {α : Type} [Fintype α] [DecidableEq α]
    (g : Finset α → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Finset α)).erase ∅, g S) =
      ∑ S : Finset α with S ≠ ∅, g S
 := by
  rw [← Finset.filter_ne Finset.univ ∅]
  simpa [ne_comm]

lemma ProofSteps.hypergraph_variance_eq_nonempty_bridge {n r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (g : (OpenAIMath186Extension.Edge n r → Bool) → ℝ) :
    (∑ x : OpenAIMath186Extension.Edge n r → Bool,
      OAI.Problem313.BiasedFourier.weight p x *
        (g x - OAI.Problem313.BiasedFourier.coeff p g ∅)^2) =
      ∑ S : Finset (OpenAIMath186Extension.Edge n r) with S.Nonempty,
        (OAI.Problem313.BiasedFourier.coeff p g S)^2
 := by
  classical
    have hv := OAI.Problem313.BiasedFourier.variance_eq_nonempty (ι := OpenAIMath186Extension.Edge n r) hp hp1 g
    convert hv using 1
  congr
  funext a b
  exact Subsingleton.elim _ _
  have hsum := ProofSteps.sum_erase_eq_filter_nonempty (α := OpenAIMath186Extension.Edge n r) (fun S => (OAI.Problem313.BiasedFourier.coeff p g S) ^ (2 : ℕ))
  simp only [Finset.nonempty_iff_ne_empty]
  convert hsum.symm using 1
  congr
  funext a b
  exact Subsingleton.elim _ _

lemma ProofSteps.variance_eq_coeff {n r : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool) :
    OpenAIMath186Extension.variance p f =
      ∑ S : Finset (OpenAIMath186Extension.Edge n r) with S.Nonempty,
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2
 := by
  classical
  unfold OpenAIMath186Extension.variance
  rw [ProofSteps.mean_eq_coeff_empty f]
  exact ProofSteps.hypergraph_variance_eq_nonempty_bridge hp hp1 (fun x => OAI.Problem313.boolReal (f x))

lemma ProofSteps.weight_reindex_eq {n r : ℕ} {p : ℝ} (x : OpenAIMath186Extension.Config n r) :
    OAI.Problem313.Reindex.weight p x = OpenAIMath186Extension.weight p x
 := by
  rfl

lemma ProofSteps.influence_eq_edgeInfluence {n r : ℕ} {p : ℝ}
    (f : OpenAIMath186Extension.Config n r → Bool) (e : OpenAIMath186Extension.Edge n r) :
    OAI.Problem313.Reindex.influence p f e = OpenAIMath186Extension.edgeInfluence p f e
 := by
  classical
    simp [OAI.Problem313.Reindex.influence, OpenAIMath186Extension.edgeInfluence, ProofSteps.weight_reindex_eq]
  apply Finset.sum_congr <;> try simp <;> intro x hx <;> simp [Function.update_apply]
  ext x <;> simp
  intro x hx
  have h_true_eq :
      f (@Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool)
          (fun a b => Classical.propDecidable (a = b)) x e true) =
        f (Function.update x e true) := by
    apply congrArg f
    funext y
    by_cases hy : y = e <;> simp [Function.update_apply, hy]
  rw [h_true_eq]
  have h_false_eq :
      f (@Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool)
          (fun a b => Classical.propDecidable (a = b)) x e false) =
        f (Function.update x e false) := by
    apply congrArg f
    funext y
    by_cases hy : y = e <;> simp [Function.update_apply, hy]
  rw [h_false_eq]

lemma ProofSteps.capture_support_probability {n r : ℕ} {L k : ℝ}
    (S : Finset (OpenAIMath186Extension.Edge n r))
    (hr : 2 ≤ r)
    (hS0 : 1 ≤ S.card) (hSL : (S.card : ℝ) ≤ L)
    (hL : L = Real.rpow (k / (r : ℝ)) ((r : ℝ) / ((r : ℝ) - 1))) (hk : 0 ≤ k) :
    ∃ u ∈ Finset.biUnion S (fun e => e.1),
      1 ≤ (S.filter (fun e => u ∈ e.1)).card ∧
      ((S.filter (fun e => u ∈ e.1)).card : ℝ) ≤ k
 := by
  classical
  let V := S.biUnion (fun e => e.1)
  let d := fun u : Fin n => (S.filter (fun e => u ∈ e.1)).card
  change ∃ u, u ∈ V ∧ 1 ≤ d u ∧ (d u : ℝ) ≤ k
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS0)
  have hV_ne : V.Nonempty := by
    dsimp [V]
    rcases hS_ne with ⟨e, heS⟩
    have he_pos : 0 < e.1.card := by
      have hcard : e.1.card = r := e.property
      rw [hcard]
      exact Nat.lt_of_lt_of_le (by norm_num) hr
    have he_ne : e.1.Nonempty := Finset.card_pos.mp he_pos
    rcases he_ne with ⟨u, hu⟩
    exact ⟨u, Finset.mem_biUnion.mpr ⟨e, heS, hu⟩⟩
  have hd (u : Fin n) : (d u : ℝ) = ∑ e ∈ S, (if u ∈ e.1 then (1 : ℝ) else 0) := by
    dsimp [d]
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  have hsum : (∑ u ∈ V, ((d u : ℕ) : ℝ)) = (r : ℝ) * (S.card : ℝ) := by
    calc
      (∑ u ∈ V, ((d u : ℕ) : ℝ))
          = ∑ u ∈ V, ∑ e ∈ S, (if u ∈ e.1 then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro u hu
              exact hd u
      _ = ∑ e ∈ S, ∑ u ∈ V, (if u ∈ e.1 then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
      _ = ∑ e ∈ S, (e.1.card : ℝ) := by
              apply Finset.sum_congr rfl
              intro e he
              have hsub : e.1 ⊆ V := by
                dsimp [V]
                exact Finset.subset_biUnion_of_mem (fun e => e.1) he
              rw [Finset.sum_boole]
              rw [Nat.cast_inj]
              congr 1
              apply Finset.ext
              intro u
              constructor
              · intro hu
                exact (Finset.mem_filter.mp hu).2
              · intro heu
                exact Finset.mem_filter.mpr ⟨hsub heu, heu⟩
      _ = (r : ℝ) * (S.card : ℝ) := by
        calc
          (∑ e ∈ S, (e.1.card : ℝ)) = ∑ e ∈ S, (r : ℝ) := by
            apply Finset.sum_congr rfl
            intro e he
            exact_mod_cast e.property
          _ = (r : ℝ) * (S.card : ℝ) := by
            rw [Finset.sum_const]
            rw [nsmul_eq_mul]
            ring
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hV_ne)
  have hne : (V.card : ℝ) ≠ 0 := ne_of_gt hVpos
  have havg_le : (∑ u ∈ V, ((d u : ℕ) : ℝ)) ≤ ∑ u ∈ V, ((r : ℝ) * (S.card : ℝ) / (V.card : ℝ)) := by
    rw [hsum]
    rw [Finset.sum_const]
    rw [nsmul_eq_mul]
    field_simp [hne]
    nlinarith [hVpos]
  have hdeg := Finset.exists_le_of_sum_le (f := fun u => ((d u : ℕ) : ℝ))
      (g := fun _ => (r : ℝ) * (S.card : ℝ) / (V.card : ℝ)) hV_ne havg_le
  rcases hdeg with ⟨u, huV, hdu_avg⟩
  have huV' : u ∈ S.biUnion (fun e => e.1) := by
    simpa [V] using huV
  rcases Finset.mem_biUnion.mp huV' with ⟨e, heS, hue⟩
  have hdu_one : (1 : ℕ) ≤ d u := by
    dsimp [d]
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hue⟩⟩
  skip
  have hpow : Nat.choose V.card r ≤ V.card ^ r := Nat.choose_le_pow V.card r
  have hS_le_powerset : S.card ≤ (V.powersetCard r).card := by
    refine Finset.card_le_card_of_injOn (fun e : OpenAIMath186Extension.Edge n r => e.1) ?_ ?_
    · intro e he
      change e.1 ∈ V.powersetCard r
      rw [Finset.mem_powersetCard]
      exact ⟨by
        dsimp [V]
        exact Finset.subset_biUnion_of_mem (fun e => e.1) he, e.property⟩
    · intro a ha b hb hab
      exact Subtype.ext hab
  have hS_le_choose : S.card ≤ V.card.choose r := by
    simpa [Finset.card_powersetCard] using hS_le_powerset
  have hS_le_pow : S.card ≤ V.card ^ r := le_trans hS_le_choose hpow
  have hS_powR : (S.card : ℝ) ≤ (V.card : ℝ) ^ r := by
    exact_mod_cast hS_le_pow
  have hroot_nonneg : 0 ≤ (S.card : ℝ) := by exact_mod_cast Nat.zero_le S.card
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hr)
  have hS_powR' : (S.card : ℝ) ≤ (V.card : ℝ) ^ (r : ℝ) := by
    simpa only [← Real.rpow_natCast] using hS_powR
  have hVnonneg : 0 ≤ (V.card : ℝ) := by exact_mod_cast Nat.zero_le V.card
  have hinv_nonneg : 0 ≤ (1 : ℝ) / (r : ℝ) := by positivity
  have hpow_inv := Real.rpow_le_rpow hroot_nonneg hS_powR' hinv_nonneg
  have hS_root : (S.card : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (V.card : ℝ) := by
    calc
      (S.card : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ ((V.card : ℝ) ^ (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := hpow_inv
      _ = (V.card : ℝ) ^ ((r : ℝ) * ((1 : ℝ) / (r : ℝ))) := by
        rw [← Real.rpow_mul hVnonneg]
      _ = (V.card : ℝ) := by
        have hrmul : (r : ℝ) * ((1 : ℝ) / (r : ℝ)) = 1 := by field_simp [ne_of_gt hr_pos]
        rw [hrmul, Real.rpow_one]
  have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hS0)
  have hSbeta_nonneg : 0 ≤ (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
    exact Real.rpow_nonneg hroot_nonneg (((r : ℝ) - 1) / (r : ℝ))
  have hsum_exp : (1 : ℝ) / (r : ℝ) + ((r : ℝ) - 1) / (r : ℝ) = 1 := by
    field_simp [ne_of_gt hr_pos]
    ring
  have hpow_prod : (S.card : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) = (S.card : ℝ) := by
    rw [← Real.rpow_add hSpos]
    rw [hsum_exp, Real.rpow_one]
  have hprod_le : (S.card : ℝ) ≤ (V.card : ℝ) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
    calc
      (S.card : ℝ)
          = (S.card : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := hpow_prod.symm
      _ ≤ (V.card : ℝ) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_root hSbeta_nonneg
  have hfrac : (r : ℝ) * (S.card : ℝ) / (V.card : ℝ) ≤ (r : ℝ) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hr_pos)
    rw [div_le_iff₀ hVpos]
    nlinarith
  have hS_le_cut : (S.card : ℝ) ≤ Real.rpow (k / (r : ℝ)) ((r : ℝ) / ((r : ℝ) - 1)) := by
    simpa [hL] using hSL
  have hkdiv_nonneg : 0 ≤ k / (r : ℝ) := by
    exact div_nonneg hk (le_of_lt hr_pos)
  have hr_gt_one : (1 : ℕ) < r := by omega
  have hr_gt_one_real : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr_gt_one
  have hr1pos : 0 < (r : ℝ) - 1 := by linarith
  have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := le_of_lt hr1pos
  have hbeta_nonneg : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) := by
    exact div_nonneg hr1_nonneg (le_of_lt hr_pos)
  have hmulexp :
    ((r : ℝ) / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / (r : ℝ)) = 1 := by
    field_simp [ne_of_gt hr1pos, ne_of_gt hr_pos]
  have hS_beta_le :
    (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) ≤
      ((k / (r : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))).rpow (((r : ℝ) - 1) / (r : ℝ)) := by
    exact Real.rpow_le_rpow hroot_nonneg hS_le_cut hbeta_nonneg
  have hcancel :
      ((k / (r : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))).rpow (((r : ℝ) - 1) / (r : ℝ)) =
        k / (r : ℝ) := by
    calc
      ((k / (r : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))).rpow (((r : ℝ) - 1) / (r : ℝ))
          = (k / (r : ℝ)).rpow (((r : ℝ) / ((r : ℝ) - 1)) * (((r : ℝ) - 1) / (r : ℝ))) := by
            exact (Real.rpow_mul hkdiv_nonneg
              ((r : ℝ) / ((r : ℝ) - 1))
              (((r : ℝ) - 1) / (r : ℝ))).symm
      _ = (k / (r : ℝ)).rpow 1 := by rw [hmulexp]
      _ = k / (r : ℝ) := by simpa using (Real.rpow_one (k / (r : ℝ)))
  
  have hS_beta_bound :
      (r : ℝ) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) ≤ k := by
    calc
      (r : ℝ) * (S.card : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ))
          ≤ (r : ℝ) * (((k / (r : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))).rpow (((r : ℝ) - 1) / (r : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hS_beta_le (le_of_lt hr_pos)
      _ = k := by
            rw [hcancel]
            field_simp [ne_of_gt hr_pos]
  
  exact ⟨u, huV, hdu_one, le_trans hdu_avg (le_trans hfrac hS_beta_bound)⟩

lemma ProofSteps.large_n_choice (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, r < N ∧
      ∀ n : ℕ, N ≤ n →
        let m : ℕ := Nat.floor (Real.sqrt (n : ℝ))
        r + 1 ≤ m ∧
          Real.log (n : ℝ) / 3 ≤ Real.log (m : ℝ) ∧
          (r : ℝ) * (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) / Real.sqrt (n : ℝ) ≤ 1 / 2 ∧
          ((m : ℝ) ^ (-1 / 4 : ℝ)) * (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1
 := by
  classical
  let P : ℕ → Prop := fun n =>
    2 ≤ n ∧ 16 ≤ Real.log (n : ℝ) ∧
      (r : ℝ) + 1 ≤ Real.sqrt (n : ℝ) / 2 ∧
      (r : ℝ) * (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ∧
      (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤ (Real.sqrt (n : ℝ) / 2) ^ (1 / 4 : ℝ)
  let α : ℝ := (r : ℝ) / ((r : ℝ) - 1)
  have hαpos : 0 < α := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hnum : 0 < (r : ℝ) := by nlinarith
    have hden : 0 < (r : ℝ) - 1 := by nlinarith
    exact div_pos hnum hden
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := by
    exact Filter.eventually_atTop.2 ⟨2, fun b hb => hb⟩
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, (16 : ℝ) ≤ Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  have hsqrt : ∀ᶠ n : ℕ in Filter.atTop, (r : ℝ) + 1 ≤ Real.sqrt (n : ℝ) / 2 := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * ((r : ℝ) + 1))] with n hn
    have hn' : (2 : ℝ) * ((r : ℝ) + 1) ≤ Real.sqrt (n : ℝ) := by
      simpa using hn
    nlinarith
  have hab3 : (0 : ℝ) < (1 / 2 : ℝ) / α := div_pos (by norm_num) hαpos
  have he3 : 0 < (1 : ℝ) / (2 * (r : ℝ)) := by positivity
  have hthird_ev : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) * (n : ℝ) ^ (0 : ℝ) * Real.log (n : ℝ) ≤ ((1 : ℝ) / (2 * (r : ℝ))) * (n : ℝ) ^ ((1 / 2 : ℝ) / α) := by
    exact OAI.QuantitativeVanDerWaerden.Scaling.eventually_rpow_log_le (a := 0) (b := ((1 / 2 : ℝ) / α)) (C := (1 : ℝ)) (eps := (1 : ℝ) / (2 * (r : ℝ))) hab3 (by norm_num) he3
  have hthird_le : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (1 : ℝ) / (2 * (r : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) / α) := by
    filter_upwards [hthird_ev] with n hn
    simpa [one_mul] using hn
  have hlog_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ Real.log (n : ℝ) := by
    filter_upwards [hlog] with n hn
    nlinarith
  have hαge1 : 1 ≤ α := by
    change (1 : ℝ) ≤ (r : ℝ) / ((r : ℝ) - 1)
    have hden : 0 < (r : ℝ) - 1 := by
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    rw [le_div_iff₀ hden]
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hthird3 : ∀ᶠ n : ℕ in Filter.atTop, (r : ℝ) * (Real.log (n : ℝ)).rpow α ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
    filter_upwards [hthird_le, hlog_nonneg] with n hn hnonneg
    have hn_nonneg_nat : 0 ≤ (n : ℝ) := by positivity
    have hnpow_nonneg : 0 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) / α) := by
      exact Real.rpow_nonneg hn_nonneg_nat _
    have hcoef_pos : 0 < (1 : ℝ) / (2 * (r : ℝ)) := by positivity
    have hcoef_nonneg : 0 ≤ (1 : ℝ) / (2 * (r : ℝ)) := le_of_lt hcoef_pos
    have hr_nonneg : 0 ≤ (r : ℝ) := by positivity
    have hpow_le : (Real.log (n : ℝ)).rpow α ≤
        ((1 : ℝ) / (2 * (r : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α := by
      exact Real.rpow_le_rpow hnonneg hn (le_of_lt hαpos)
    calc
      (r : ℝ) * (Real.log (n : ℝ)).rpow α ≤
          (r : ℝ) * (((1 : ℝ) / (2 * (r : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α) := by
            exact mul_le_mul_of_nonneg_left hpow_le hr_nonneg
      _ = (r : ℝ) * (((1 : ℝ) / (2 * (r : ℝ))).rpow α * ((n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α) := by
            have hprod : ((1 : ℝ) / (2 * (r : ℝ)) * (n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α =
                ((1 : ℝ) / (2 * (r : ℝ))).rpow α * ((n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α := by
              exact Real.mul_rpow hcoef_nonneg hnpow_nonneg
            rw [hprod]
      _ = (r : ℝ) * (((1 : ℝ) / (2 * (r : ℝ))).rpow α * Real.sqrt (n : ℝ)) := by
            have hpow2 : ((n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α = Real.sqrt (n : ℝ) := by
              calc
                ((n : ℝ) ^ ((1 / 2 : ℝ) / α)).rpow α = (n : ℝ) ^ (((1 / 2 : ℝ) / α) * α) := by
                  exact (Real.rpow_mul hn_nonneg_nat ((1 / 2 : ℝ) / α) α).symm
                _ = Real.sqrt (n : ℝ) := by
                  have hmul : ((1 / 2 : ℝ) / α) * α = 1 / 2 := by
                    field_simp [ne_of_gt hαpos]
                  rw [hmul]
                  exact (Real.sqrt_eq_rpow (n : ℝ)).symm
            rw [hpow2]
      _ = ((r : ℝ) * ((1 : ℝ) / (2 * (r : ℝ))).rpow α) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
            apply mul_le_mul_of_nonneg_right
            · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              have hrpos : 0 < (r : ℝ) := by nlinarith
              have hcoef_le_one : (1 : ℝ) / (2 * (r : ℝ)) ≤ 1 := by
                have hdenpos : 0 < (2 : ℝ) * (r : ℝ) := by nlinarith
                have hle : (1 : ℝ) ≤ (2 : ℝ) * (r : ℝ) := by nlinarith
                exact (div_le_one hdenpos).2 hle
              have hcoef_le : ((1 : ℝ) / (2 * (r : ℝ))).rpow α ≤ (1 : ℝ) / (2 * (r : ℝ)) := by
                simpa using (Real.rpow_le_rpow_of_exponent_ge hcoef_pos hcoef_le_one hαge1)
              have hrmul : (r : ℝ) * ((1 : ℝ) / (2 * (r : ℝ))).rpow α ≤
                  (r : ℝ) * ((1 : ℝ) / (2 * (r : ℝ))) := by
                exact mul_le_mul_of_nonneg_left hcoef_le (le_of_lt hrpos)
              have hval : (r : ℝ) * ((1 : ℝ) / (2 * (r : ℝ))) = 1 / 2 := by
                field_simp [ne_of_gt hrpos]
              nlinarith
            · exact Real.sqrt_nonneg (n : ℝ)
  have hb4 : 0 < (1 / 8 : ℝ) / α := by
    have h18 : 0 < (1 / 8 : ℝ) := by norm_num
    exact div_pos h18 hαpos
  have heps4 : 0 < (1 / 2 : ℝ) ^ (1 / (4 * α)) := by
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hfourth_ev : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) * (n : ℝ) ^ (0 : ℝ) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (4 * α)) * (n : ℝ) ^ ((1 / 8 : ℝ) / α) := by
    exact OAI.QuantitativeVanDerWaerden.Scaling.eventually_rpow_log_le (a := 0) (b := ((1 / 8 : ℝ) / α)) (C := (1 : ℝ)) (eps := (1 / 2 : ℝ) ^ (1 / (4 * α))) hb4 (by norm_num) heps4
  have hfourth : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)).rpow α ≤ (Real.sqrt (n : ℝ) / 2) ^ (1 / 4 : ℝ) := by
    filter_upwards [hfourth_ev, hlog_nonneg, h2] with n hn hnonneg hn2
    have hle : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (4 * α)) * (n : ℝ) ^ ((1 / 8 : ℝ) / α) := by
      simpa [one_mul] using hn
    have hn_nonneg_nat : 0 ≤ (n : ℝ) := by positivity
    have hnpow_nonneg : 0 ≤ (n : ℝ) ^ ((1 / 8 : ℝ) / α) := by
      exact Real.rpow_nonneg hn_nonneg_nat _
    have heps_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 / (4 * α)) := le_of_lt heps4
    have hpow_le : (Real.log (n : ℝ)).rpow α ≤
        ((1 / 2 : ℝ) ^ (1 / (4 * α)) * (n : ℝ) ^ ((1 / 8 : ℝ) / α)).rpow α := by
      exact Real.rpow_le_rpow hnonneg hle (le_of_lt hαpos)
    calc
      (Real.log (n : ℝ)).rpow α ≤
          ((1 / 2 : ℝ) ^ (1 / (4 * α)) * (n : ℝ) ^ ((1 / 8 : ℝ) / α)).rpow α := hpow_le
      _ = ((1 / 2 : ℝ) ^ (1 / (4 * α))).rpow α * ((n : ℝ) ^ ((1 / 8 : ℝ) / α)).rpow α := by
          exact Real.mul_rpow heps_nonneg hnpow_nonneg
      _ = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
          have hepseq : ((1 / 2 : ℝ) ^ (1 / (4 * α))).rpow α = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
            calc
              ((1 / 2 : ℝ) ^ (1 / (4 * α))).rpow α = (1 / 2 : ℝ) ^ ((1 / (4 * α)) * α) := by
                exact (Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)) (1 / (4 * α)) α).symm
              _ = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
                congr 1
                field_simp [ne_of_gt hαpos]
          have hnpow8 : ((n : ℝ) ^ ((1 / 8 : ℝ) / α)).rpow α = (n : ℝ) ^ (1 / 8 : ℝ) := by
            calc
              ((n : ℝ) ^ ((1 / 8 : ℝ) / α)).rpow α = (n : ℝ) ^ (((1 / 8 : ℝ) / α) * α) := by
                exact (Real.rpow_mul hn_nonneg_nat ((1 / 8 : ℝ) / α) α).symm
              _ = (n : ℝ) ^ (1 / 8 : ℝ) := by
                congr 1
                field_simp [ne_of_gt hαpos]
          rw [hepseq, hnpow8]
      _ = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 / 4 : ℝ) := by
          have hNsqrt : (Real.sqrt (n : ℝ)) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
            calc
              (Real.sqrt (n : ℝ)) ^ (1 / 4 : ℝ) = (n : ℝ) ^ ((1 / 2 : ℝ) * (1 / 4 : ℝ)) := by
                rw [Real.sqrt_eq_rpow (n : ℝ)]
                exact (Real.rpow_mul hn_nonneg_nat (1 / 2 : ℝ) (1 / 4 : ℝ)).symm
              _ = (n : ℝ) ^ (1 / 8 : ℝ) := by
                congr 1
                norm_num
          rw [← hNsqrt]
      _ = (Real.sqrt (n : ℝ) / 2) ^ (1 / 4 : ℝ) := by
          rw [mul_comm]
          have hprod : (Real.sqrt (n : ℝ)) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) =
              (Real.sqrt (n : ℝ) / 2 : ℝ) ^ (1 / 4 : ℝ) := by
            have hdiv : Real.sqrt (n : ℝ) / 2 = Real.sqrt (n : ℝ) * (1 / 2 : ℝ) := by ring
            rw [hdiv]
            exact (Real.mul_rpow (Real.sqrt_nonneg (n : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))).symm
          rw [hprod]
  have hP : ∀ᶠ n : ℕ in Filter.atTop, P n := by
    filter_upwards [h2, hlog, hsqrt, hthird3, hfourth] with n h2n hlogn hsqrtn hthirdn hfourthn
    exact ⟨h2n, hlogn, hsqrtn, hthirdn, hfourthn⟩
  rcases (Filter.eventually_atTop.1 hP) with ⟨N0, hN0⟩
  let N : ℕ := Nat.succ (Nat.max r N0)
  refine ⟨N, ?_, ?_⟩
  exact Nat.lt_succ_of_le (Nat.le_max_left r N0)
  intro n hnN
  have hNn : (Nat.max r N0).succ ≤ n := by
    simpa [N] using hnN
  have hN0n : N0 ≤ n := le_trans (Nat.le_max_right r N0) (le_trans (Nat.le_succ (Nat.max r N0)) hNn)
  have hPn : P n := hN0 n hN0n
  rcases hPn with ⟨hn2, hlogn, hsqrtn, hthirdn, hfourthn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  have hfloor : (r : ℝ) + 1 ≤ (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) := le_trans hsqrtn (OAI.Problem313.sqrt_block_size_bounds n hn2 hlogn).2.2
  exact_mod_cast hfloor
  exact OAI.Problem313.log_sqrt_block_lower n hn2 hlogn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.2 (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2))
  exact (div_le_iff₀ hsqrt_pos).2 hthirdn
  have hx_pos : 0 < Real.sqrt (n : ℝ) / 2 := by
    have hn2R : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn2R
    exact div_pos hs (by norm_num)
  have hfloor_low : Real.sqrt (n : ℝ) / 2 ≤ (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) :=
    (OAI.Problem313.sqrt_block_size_bounds n hn2 hlogn).2.2
  have hm_pos : 0 < (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) := lt_of_lt_of_le hx_pos hfloor_low
  have hm_nonneg : 0 ≤ (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) := le_of_lt hm_pos
  have hx_nonneg : 0 ≤ Real.sqrt (n : ℝ) / 2 := le_of_lt hx_pos
  have hpow_le : (Real.sqrt (n : ℝ) / 2) ^ (1 / 4 : ℝ) ≤
      (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) := by
    exact Real.rpow_le_rpow hx_nonneg hfloor_low (by norm_num)
  have hA_le : (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤
      (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) := le_trans hfourthn hpow_le
  have hm_pow_pos : 0 < (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hm_pos _
  have hmM_nonneg : 0 ≤ (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (-1 / 4 : ℝ) :=
    Real.rpow_nonneg hm_nonneg _
  have hprod : (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (-1 / 4 : ℝ) *
      (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) = 1 := by
    calc
      (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (-1 / 4 : ℝ) *
          (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)
          = (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ ((-1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
            exact (Real.rpow_add hm_pos (-1 / 4 : ℝ) (1 / 4 : ℝ)).symm
      _ = (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (0 : ℝ) := by
            rw [show (-1 / 4 : ℝ) + (1 / 4 : ℝ) = (0 : ℝ) by norm_num]
      _ = 1 := Real.rpow_zero _
  have hmul : (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (-1 / 4 : ℝ) *
        (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤
      (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (-1 / 4 : ℝ) *
        (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hA_le hmM_nonneg
  nlinarith

lemma ProofSteps.weighted_parseval_influence {n r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool) :
    (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : ℝ) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) = (p * (1 - p)) * OpenAIMath186Extension.totalInfluence p f
 := by
  rw [OAI.Problem313.BiasedFourier.boolean_dirichlet (ι := OpenAIMath186Extension.Edge n r) hp hp1 f]
  rw [OpenAIMath186Extension.totalInfluence]
  apply congrArg (fun t => p * (1 - p) * t)
  apply Finset.sum_congr rfl
  intro x hx; exact ProofSteps.influence_eq_edgeInfluence f x

lemma ProofSteps.low_degree_fourier_bound {n r : ℕ} {p m : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool)
    (hm : 1 ≤ m)
    (horbit : ∀ e : OpenAIMath186Extension.Edge n r,
      OAI.Problem313.Reindex.influence p f e ≤
        (∑ j : OpenAIMath186Extension.Edge n r, OAI.Problem313.Reindex.influence p f j) / m) :
    (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
      1 ≤ S.card ∧ (S.card : ℝ) ≤ Real.sqrt (p * (1 - p)) * Real.log m / 64,
      (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
    ≤ m ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f
 := by
  have hld := OAI.Problem313.BiasedFourier.low_degree_estimate_filter (ι := OpenAIMath186Extension.Edge n r) hp hp1 f m hm horbit
  convert hld using 1
  rw [OpenAIMath186Extension.totalInfluence]
  apply congrArg (fun t => m ^ (-1 / 4 : ℝ) * t)
  apply Finset.sum_congr rfl
  intro x hx
  exact (ProofSteps.influence_eq_edgeInfluence f x).symm

lemma ProofSteps.free_edge_orbit_card {n r m : ℕ}
    (hr : r + 1 ≤ m) (B : Finset (Fin n)) (hB : B.card = m)
    (i : {e : OpenAIMath186Extension.Edge n r // (↑e ∩ B).Nonempty}) :
    (m : ℝ) ≤ (({e : OpenAIMath186Extension.Edge n r |
        (e : Finset (Fin n)) \ B = ((i.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B} : Finset (OpenAIMath186Extension.Edge n r)).card : ℝ)
 := by
  classical
  unfold OpenAIMath186Extension.Edge
  simp only [Nat.cast_le]
  let iF : Finset (Fin n) := i.val.1
  let t : ℕ := (iF ∩ B).card
  have ht_nonempty : (iF ∩ B).Nonempty := i.property
  have ht_ge_one : 1 ≤ t := Finset.card_pos.mpr ht_nonempty
  have hcard : iF.card = r := i.val.2
  have ht_le_card : (iF ∩ B).card ≤ iF.card := Finset.card_le_card Finset.inter_subset_left
  have ht_le_r : t ≤ r := by
    change (iF ∩ B).card ≤ r
    rw [← hcard]
    exact ht_le_card
  let O : Finset (Fin n) := iF \ B
  have hpow_card : (B.powersetCard t).card = Nat.choose m t := by
    rw [Finset.card_powersetCard, hB]
  have hchoose1 : Nat.choose m 1 = m := Nat.choose_one_right m
  have htm : t ≤ m := le_trans ht_le_r (le_trans (Nat.le_succ r) hr)
  have hlt : t < m := by omega
  have hO_card : O.card + t = r := by
    change (iF \ B).card + (iF ∩ B).card = r
    rw [← hcard]
    exact Finset.card_sdiff_add_card_inter iF B
  have hchoose_ge : m ≤ Nat.choose m t :=
    OAI.FixedClauseThreshold.nat_le_internal_choose ht_ge_one hlt
  let image : Finset (OpenAIMath186Extension.Edge n r) :=
      (B.powersetCard t).attach.image (fun C =>
        ⟨O ∪ C.1, by
          have hCsub : C.1 ⊆ B := (Finset.mem_powersetCard.mp C.2).1
          have hCcard : C.1.card = t := (Finset.mem_powersetCard.mp C.2).2
          have hdisj : Disjoint O C.1 := by
            rw [Finset.disjoint_left]
            intro x hxO hxC
            exact (Finset.mem_sdiff.mp hxO).2 (Finset.mem_of_subset hCsub hxC)
          have hcard_union : (O ∪ C.1).card = r := by
            rw [Finset.card_union_of_disjoint hdisj, hCcard, hO_card]
          exact hcard_union⟩)
  have hsubset : image ⊆ Finset.univ.filter (fun e : OpenAIMath186Extension.Edge n r => (e : Finset (Fin n)) \ B = O) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨C, hC, rfl⟩
    simp only [Finset.mem_univ, Finset.mem_filter, true_and]
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp hx.1 with hxO | hxC
      · exact hxO
      · have hCsub : C.1 ⊆ B := (Finset.mem_powersetCard.mp C.2).1
        exact (hx.2 (Finset.mem_of_subset hCsub hxC)).elim
    · intro hxO
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_union_left C.1 hxO, (Finset.mem_sdiff.mp hxO).2⟩
  have himage_ge : m ≤ image.card := by
    have hcard_image : image.card = (B.powersetCard t).attach.card := by
      apply Finset.card_image_of_injective
      intro C D hCD
      apply Subtype.ext
      apply Finset.ext
      intro x
      constructor
      · intro hxC
        have hCsub : C.1 ⊆ B := (Finset.mem_powersetCard.mp C.2).1
        have hval : O ∪ C.1 = O ∪ D.1 := congrArg Subtype.val hCD
        have hxUnionD : x ∈ O ∪ D.1 := by
          rw [← hval]
          exact Finset.mem_union_right O hxC
        rcases Finset.mem_union.mp hxUnionD with hxO | hxD
        · exfalso
          exact (Finset.mem_sdiff.mp hxO).2 (Finset.mem_of_subset hCsub hxC)
        · exact hxD
      · intro hxD
        have hDsub : D.1 ⊆ B := (Finset.mem_powersetCard.mp D.2).1
        have hval : O ∪ C.1 = O ∪ D.1 := congrArg Subtype.val hCD
        have hxUnionC : x ∈ O ∪ C.1 := by
          rw [hval]
          exact Finset.mem_union_right O hxD
        rcases Finset.mem_union.mp hxUnionC with hxO | hxC
        · exfalso
          exact (Finset.mem_sdiff.mp hxO).2 (Finset.mem_of_subset hDsub hxD)
        · exact hxC
    rw [hcard_image, Finset.card_attach, hpow_card]
    exact hchoose_ge
  refine le_trans himage_ge ?_
  simpa [O, iF] using (Finset.card_le_card hsubset)

lemma ProofSteps.free_edge_influence_orbit_eq {n r : ℕ} {p : ℝ}
    (B : Finset (Fin n))
    (i j : {e : OpenAIMath186Extension.Edge n r // (↑e ∩ B).Nonempty})
    (hij : ((j : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B =
           ((i : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B)
    {f : OpenAIMath186Extension.Config n r → Bool}
    (hf : OpenAIMath186Extension.VertexInvariant f) :
    ∀ y : {e : OpenAIMath186Extension.Edge n r // ¬ (↑e ∩ B).Nonempty} → Bool,
      OAI.Problem313.Reindex.influence p
        (OAI.Problem313.restrictCube (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) f y) j
        =
      OAI.Problem313.Reindex.influence p
        (OAI.Problem313.restrictCube (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) f y) i
 := by
  skip
  intro y
  symm
  classical
  symm
  have hblock :=
    OAI.Problem313.exists_block_perm_map (α := Fin n)
      B ((i : OpenAIMath186Extension.Edge n r) ∩ B)
      ((j : OpenAIMath186Extension.Edge n r) ∩ B)
      ?hs ?ht ?hc
  pick_goal 2; exact Finset.inter_subset_right
  pick_goal 2; exact Finset.inter_subset_right
  pick_goal 2; have hi := Finset.card_sdiff_add_card_inter (s := ((i : OpenAIMath186Extension.Edge n r) : Finset (Fin n))) (t := B); have hj := Finset.card_sdiff_add_card_inter (s := ((j : OpenAIMath186Extension.Edge n r) : Finset (Fin n))) (t := B); have hsd : (((j : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B).card = (((i : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B).card := congrArg Finset.card hij; have hcard_i : ((i : OpenAIMath186Extension.Edge n r) : Finset (Fin n)).card = r := (i : OpenAIMath186Extension.Edge n r).property; have hcard_j : ((j : OpenAIMath186Extension.Edge n r) : Finset (Fin n)).card = r := (j : OpenAIMath186Extension.Edge n r).property; omega
  rcases hblock with ⟨π, hfixB, hmap⟩
  let πe : OpenAIMath186Extension.Edge n r → OpenAIMath186Extension.Edge n r := OpenAIMath186Extension.permEdge π
  let πperm : Equiv.Perm (OpenAIMath186Extension.Edge n r) :=
    { toFun := πe,
      invFun := OpenAIMath186Extension.permEdge π.symm,
      left_inv := by
        intro e
        apply Subtype.ext
        simp [πe, OpenAIMath186Extension.permEdge, Finset.map_map, Equiv.trans_toEmbedding,
          Equiv.self_trans_symm],
      right_inv := by
        intro e
        apply Subtype.ext
        simp [πe, OpenAIMath186Extension.permEdge, Finset.map_map, Equiv.trans_toEmbedding,
          Equiv.symm_trans_self] }
  have hπ_B : ∀ u : Fin n, π u ∈ B ↔ u ∈ B := by
    intro u
    constructor
    · intro hπu
      by_contra huB
      exact huB (by simpa [hfixB u huB] using hπu)
    · intro huB
      by_contra hπuB
      have hππ := hfixB (π u) hπuB
      have hswap : π u = u := by
        simpa using (congrArg (⇑π.symm) hππ)
      exact hπuB (by simpa [hswap] using huB)
  have hP : ∀ e : OpenAIMath186Extension.Edge n r, (↑e ∩ B).Nonempty ↔ (Finset.map (Equiv.toEmbedding π) ↑e ∩ B).Nonempty := by
    intro e
    constructor
    · intro he
      have he' : ∃ u : Fin n, u ∈ ↑e ∩ B := by simpa [Finset.Nonempty] using he
      rcases he' with ⟨u, hu⟩
      rw [Finset.mem_inter] at hu
      rcases hu with ⟨hue, huB⟩
      change ∃ v : Fin n, v ∈ Finset.map (Equiv.toEmbedding π) ↑e ∩ B
      refine' ⟨π u, ?_⟩
      rw [Finset.mem_inter]
      constructor
      · rw [Finset.mem_map]
        exact ⟨u, hue, rfl⟩
      · exact (hπ_B u).2 huB
    · intro he
      have he' : ∃ v : Fin n, v ∈ Finset.map (Equiv.toEmbedding π) ↑e ∩ B := by simpa [Finset.Nonempty] using he
      rcases he' with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      rcases hv with ⟨hve, hvB⟩
      rw [Finset.mem_map] at hve
      rcases hve with ⟨u, hue, hvu⟩
      change ∃ w : Fin n, w ∈ ↑e ∩ B
      refine' ⟨u, ?_⟩
      rw [Finset.mem_inter]
      exact ⟨hue, (hπ_B u).1 (by simpa [← hvu] using hvB)⟩
  have hP_perm : ∀ e : OpenAIMath186Extension.Edge n r,
      (↑e ∩ B).Nonempty ↔ ((↑(πperm e : OpenAIMath186Extension.Edge n r)) ∩ B).Nonempty := by
    intro e
    simpa [πperm, πe, OpenAIMath186Extension.permEdge] using hP e
  have hfix_perm : ∀ e : OpenAIMath186Extension.Edge n r,
      ¬ (↑e ∩ B).Nonempty → πperm e = e := by
    intro e he
    apply Subtype.ext
    change Finset.map (Equiv.toEmbedding π) (↑e : Finset (Fin n)) = (↑e : Finset (Fin n))
    apply Finset.ext
    intro u
    constructor
    · intro hu
      rw [Finset.mem_map] at hu
      rcases hu with ⟨v, hve, hvu⟩
      have hvB : v ∉ B := by
        intro hvB
        apply he
        rw [Finset.Nonempty]
        refine ⟨v, ?_⟩
        rw [Finset.mem_inter]
        exact ⟨hve, hvB⟩
      have hπv : π v = v := hfixB v hvB
      have hEqv : (Equiv.toEmbedding π) v = v := by simpa using hπv
      have hv_eq_u : v = u := hEqv.symm.trans hvu
      simpa [hv_eq_u] using hve
    · intro hu
      rw [Finset.mem_map]
      have huB : u ∉ B := by
        intro huB
        apply he
        rw [Finset.Nonempty]
        refine ⟨u, ?_⟩
        rw [Finset.mem_inter]
        exact ⟨hu, huB⟩
      refine ⟨u, hu, ?_⟩
      have hπu : π u = u := hfixB u huB
      simpa using hπu
  have hf_reindex : ∀ z : OpenAIMath186Extension.Edge n r → Bool,
      f (fun e => z (πperm.symm e)) = f z := by
    intro z
    change f (OpenAIMath186Extension.permuteConfig π z) = f z
    exact hf π z
  have hinv :=
    OAI.Problem313.restrictCube_influence_reindex
      (α := OpenAIMath186Extension.Edge n r)
      (P := fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty)
      πperm hP_perm hfix_perm f hf_reindex p y i
  have h_edge_eq : πperm (i : OpenAIMath186Extension.Edge n r) =
        (j : OpenAIMath186Extension.Edge n r) := by
    apply Subtype.ext
    change Finset.map (Equiv.toEmbedding π)
        ((i : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) =
      ((j : OpenAIMath186Extension.Edge n r) : Finset (Fin n))
    apply Finset.ext
    intro u
    by_cases huB : u ∈ B
    · constructor
      · intro hu
        rw [Finset.mem_map] at hu
        rcases hu with ⟨v, hvi, hvu⟩
        have hvB : v ∈ B := (hπ_B v).1 (by simpa [← hvu] using huB)
        have hvm : (Equiv.toEmbedding π) v ∈ Finset.map (Equiv.toEmbedding π) (↑↑i ∩ B) := by
          rw [Finset.mem_map]
          exact ⟨v, Finset.mem_inter.mpr ⟨hvi, hvB⟩, rfl⟩
        rw [hmap] at hvm
        have huj : u ∈ ↑↑j ∩ B := by simpa [hvu] using hvm
        rw [Finset.mem_inter] at huj
        exact huj.1
      · intro huj
        have hujB : u ∈ ↑↑j ∩ B := Finset.mem_inter.mpr ⟨huj, huB⟩
        rw [← hmap] at hujB
        rw [Finset.mem_map] at hujB
        rcases hujB with ⟨v, hviB, hvu⟩
        rw [Finset.mem_map]
        exact ⟨v, (Finset.mem_inter.mp hviB).1, hvu⟩
    · constructor
      · intro hu
        rw [Finset.mem_map] at hu
        rcases hu with ⟨v, hvi, hvu⟩
        have hvB : v ∉ B := by
          intro hvB
          exact huB (by simpa [← hvu] using (hπ_B v).2 hvB)
        have hπv : π v = v := hfixB v hvB
        have hvu' : v = u := by simpa [hπv] using hvu
        have hui_sdiff : u ∈ ↑↑i \ B := by
          exact Finset.mem_sdiff.mpr ⟨by simpa [hvu'] using hvi, huB⟩
        have huj_sdiff : u ∈ ↑↑j \ B := by
          rw [← hij] at hui_sdiff
          exact hui_sdiff
        exact (Finset.mem_sdiff.mp huj_sdiff).1
      · intro huj
        have huj_sdiff : u ∈ ↑↑j \ B := by
          exact Finset.mem_sdiff.mpr ⟨huj, huB⟩
        rw [hij] at huj_sdiff
        rw [Finset.mem_map]
        exact ⟨u, (Finset.mem_sdiff.mp huj_sdiff).1, by simpa using (hfixB u huB)⟩
  have h_subtype : (Equiv.subtypeEquiv πperm hP_perm) i = j := by
    apply Subtype.ext
    exact h_edge_eq
  rw [← h_subtype]
  exact hinv

lemma ProofSteps.completion_small_n {n r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool) :
    OpenAIMath186Extension.variance p f ≤ OpenAIMath186Extension.totalInfluence p f / 4
 := by
  rw [ProofSteps.variance_eq_coeff hp hp1]
  let a : Finset (OpenAIMath186Extension.Edge n r) → ℝ := fun S => OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ (2 : ℕ)
  have hle1 : (∑ S with S.Nonempty, a S) ≤ (∑ S with S.Nonempty, (S.card : ℝ) * a S) := by
    refine Finset.sum_le_sum ?_
    intro S hS
    have hnonempty : S.Nonempty := by simpa using hS
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr hnonempty : 1 ≤ S.card)
    have hnonneg : 0 ≤ a S := sq_nonneg _
    nlinarith
  have hnonneg_weight : ∀ S : Finset (OpenAIMath186Extension.Edge n r), 0 ≤ (S.card : ℝ) * a S := by
    intro S
    exact mul_nonneg (Nat.cast_nonneg S.card) (sq_nonneg _)
  have hle2 : (∑ S with S.Nonempty, (S.card : ℝ) * a S) ≤ ∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : ℝ) * a S := by
    simpa [a] using (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun S : Finset (OpenAIMath186Extension.Edge n r) => S.Nonempty)) hnonneg_weight)
  change (∑ S with S.Nonempty, a S) ≤ OpenAIMath186Extension.totalInfluence p f / 4
  calc
    ∑ S with S.Nonempty, a S
        ≤ ∑ S with S.Nonempty, (S.card : ℝ) * a S := hle1
    _ ≤ ∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : ℝ) * a S := hle2
    _ = (p * (1 - p)) * OpenAIMath186Extension.totalInfluence p f := by
        simpa [a] using ProofSteps.weighted_parseval_influence hp hp1 f
    _ ≤ OpenAIMath186Extension.totalInfluence p f / 4 := by
        have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
        have hnonneg_total : 0 ≤ OpenAIMath186Extension.totalInfluence p f := by
          have hweighted_nonneg : 0 ≤ ∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : ℝ) * a S := by
            exact Finset.sum_nonneg (by intro S hS; exact hnonneg_weight S)
          have hweight := ProofSteps.weighted_parseval_influence hp hp1 f
          have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
          nlinarith [hweight, hweighted_nonneg, hpos]
        nlinarith [mul_le_mul_of_nonneg_right hpq hnonneg_total]

lemma ProofSteps.block_incidence_count {n r m : ℕ} {y : OpenAIMath186Extension.Edge n r} :
    (∑ x : Finset (Fin n) with x.card = m,
        if ((y : Finset (Fin n)) ∩ x).Nonempty then (1 : ℝ) else 0)
      ≤ (r * Nat.choose (n - 1) (m - 1) : ℕ)
 := by
  classical
    rw [← Finset.sum_filter]
    norm_num [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_filter]
  let Y : Finset (Fin n) := (y : Finset (Fin n))
  norm_num
  norm_num [Nat.cast_mul]
  rw [← Nat.cast_mul, Nat.cast_le]
  by_cases hm : 1 ≤ m
  let t : Fin n → Finset (Finset (Fin n)) := fun v =>
    Finset.filter (fun x : Finset (Fin n) => v ∈ x)
      ((Finset.univ : Finset (Fin n)).powersetCard m)
  have hycard : Y.card = r := by
    simpa [Y] using y.property
  have hsubset :
      {x ∈ (Finset.univ : Finset (Fin n)).powersetCard m | ((y : Finset (Fin n)) ∩ x).Nonempty} ⊆
        Y.biUnion t := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    let v : Fin n := Classical.choose hx.2
    have hvx : v ∈ (y : Finset (Fin n)) ∩ x := Classical.choose_spec hx.2
    refine ⟨v, (Finset.mem_inter.mp hvx).1, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hx.1, (Finset.mem_inter.mp hvx).2⟩
  have hcard_union :
      {x ∈ (Finset.univ : Finset (Fin n)).powersetCard m | ((y : Finset (Fin n)) ∩ x).Nonempty}.card ≤
        ∑ v ∈ Y, (t v).card := by
    exact le_trans (Finset.card_le_card hsubset)
      (Finset.card_biUnion_le (t := t))
  have hsum_bounded :
      (∑ v ∈ Y, (t v).card) ≤ (∑ v ∈ Y, (n - 1).choose (m - 1)) := by
    apply Finset.sum_le_sum
    intro v hv
    have hvuniv : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
    have hfiber :
        (t v).card = ((Finset.univ : Finset (Fin n)).card - 1).choose (m - 1) := by
      simpa [t] using (OAI.Problem313.blockProbability_mem_count
        (U := (Finset.univ : Finset (Fin n))) (u := v) (hu := hvuniv) (hm := hm))
    have hfiber' : (t v).card = (n - 1).choose (m - 1) := by
      simpa [Fintype.card_fin] using hfiber
    exact le_of_eq hfiber'
  calc
    {x ∈ (Finset.univ : Finset (Fin n)).powersetCard m | ((y : Finset (Fin n)) ∩ x).Nonempty}.card
        ≤ ∑ v ∈ Y, (t v).card := hcard_union
    _ ≤ ∑ v ∈ Y, (n - 1).choose (m - 1) := hsum_bounded
    _ = r * (n - 1).choose (m - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hycard]
        norm_num
  have hm0 : m = 0 := by omega
  subst m
  simp
  have hc : {x ∈ ({∅} : Finset (Finset (Fin n))) | ((y : Finset (Fin n)) ∩ x).Nonempty}.card = 0 := by
    rw [Finset.card_eq_zero]
    ext x
    simp
    intro hx
    rw [hx]
    simp
  omega

lemma ProofSteps.block_choice_identity {n m r : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    (r : ℝ) * ((n - 1).choose (m - 1) : ℝ) =
    (n.choose m : ℝ) * ((r : ℝ) * (m : ℝ) / (n : ℝ))
 := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hchoose := Nat.choose_mul (n := n) (k := m) (s := 1) (by omega)
  have hchoose' : n.choose m * m = n * (n - 1).choose (m - 1) := by
      simpa [Nat.choose_one_right] using hchoose
  have hnatR : (n.choose m : ℝ) * (m : ℝ) = (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast hchoose'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  field_simp [hnR]
  ring
  nlinarith [hnatR]

lemma ProofSteps.free_edge_orbit_subtype_card {n r m : ℕ} (B : Finset (Fin n))
    (i : {e : OpenAIMath186Extension.Edge n r // (↑e ∩ B).Nonempty})
    (h : m ≤ (Finset.univ.filter (fun e : OpenAIMath186Extension.Edge n r =>
      ((e : Finset (Fin n)) \ B = ((i.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B))).card) :
    m ≤ (Finset.univ.filter (fun e : {e : OpenAIMath186Extension.Edge n r // (↑e ∩ B).Nonempty} =>
      (((e.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B =
        ((i.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B))).card
 := by
  classical
  refine le_trans h ?_
  refine le_of_eq ?_
  refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
  rw [Finset.mem_filter] at he
  rcases he with ⟨_, hout⟩
  let Ee : Finset (Fin n) := e
  let Ei : Finset (Fin n) := i.val
  have hout' : Ee \ B = Ei \ B := by
    dsimp [Ee, Ei]
    exact hout
  have hcard_sdiff : (Ee \ B).card = (Ei \ B).card := congrArg Finset.card hout'
  have hsum_e : (Ee \ B).card + (Ee ∩ B).card = Ee.card := Finset.card_sdiff_add_card_inter Ee B
  have hsum_i : (Ei \ B).card + (Ei ∩ B).card = Ei.card := Finset.card_sdiff_add_card_inter Ei B
  have he_card : Ee.card = r := e.property
  have hi_card : Ei.card = r := i.val.property
  have hi_nonempty : (Ei ∩ B).Nonempty := i.property
  have hi_inter_pos : 0 < (Ei ∩ B).card := Finset.card_pos.mpr hi_nonempty
  have hcard_inter_eq : (Ee ∩ B).card = (Ei ∩ B).card := by omega
  have he_inter_pos : 0 < (Ee ∩ B).card := by omega
  change (Ee ∩ B).Nonempty
  exact Finset.card_pos.mp he_inter_pos
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  simpa using ha
  intro a₁ ha₁ a₂ ha₂ h
  exact congrArg Subtype.val h
  intro b hb
  rw [Finset.mem_filter] at hb
  exact ⟨b.val, by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hb.2⟩, by
    exact Subtype.ext rfl⟩

lemma ProofSteps.block_restriction_estimate {n r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool)
    (hf : OpenAIMath186Extension.VertexInvariant f) :
    ∀ m : ℕ, r + 1 ≤ m → m ≤ n →
      (∑ B : Finset (Fin n) with B.card = m,
        ∑ S : Finset (OpenAIMath186Extension.Edge n r),
          if 1 ≤ ((S.filter (fun e => (e.val ∩ B).Nonempty)).card) ∧
              (((S.filter (fun e => (e.val ∩ B).Nonempty)).card : ℝ) ≤
                Real.sqrt (p * (1 - p)) * Real.log (m : ℝ) / 64)
          then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2
          else 0)
      ≤ (Nat.choose n m : ℝ) *
          ((m : ℝ) ^ (-1 / 4 : ℝ) * (((r : ℝ) * (m : ℝ) / (n : ℝ)) *
             OpenAIMath186Extension.totalInfluence p f))
 := by
  classical
  intro m hm_m hm_le_n
  trans (∑ B : Finset (Fin n) with B.card = m, (m : ℝ) ^ (-1 / 4 : ℝ) * ∑ e : OpenAIMath186Extension.Edge n r, if (e.val ∩ B).Nonempty then OAI.Problem313.Reindex.influence p (fun x => f x) e else 0)
  set_option maxHeartbeats 400000 in
    refine (Finset.sum_le_sum ?_)
  intro B hB
  set_option maxHeartbeats 400000 in
    have hR := OAI.Problem313.BiasedFourier.restriction_low_degree_mass_subtype
      (fun e => (e.val ∩ B).Nonempty) hp hp1
      (fun x => OAI.Problem313.boolReal (f x))
      (Real.sqrt (p * (1 - p)) * Real.log (m : ℝ) / 64)
  simp only [Nat.succ_le_iff, Finset.card_pos]
  rw [hR]
  set_option maxHeartbeats 1000000 in
    have hAvg := OAI.Problem313.average_conditional_low_degree_bound
      (fun e => (e.val ∩ B).Nonempty) p
      (Real.sqrt (p * (1 - p)) * Real.log (m : ℝ) / 64)
      ((m : ℝ) ^ (-1 / 4 : ℝ))
      (fun x => f x)
      (le_of_lt hp) (le_of_lt hp1) ?_
  have hsum :
      (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.val ∩ B).Nonempty},
        OAI.Problem313.RestrictionInfluence.influence p (fun x => f x) i.val)
      =
      ∑ e : OpenAIMath186Extension.Edge n r,
        if (e.val ∩ B).Nonempty then
          OAI.Problem313.Reindex.influence p (fun x => f x) e
        else 0 := by
      classical
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype
        (p := fun e => (e.val ∩ B).Nonempty)
        (Finset.univ.filter (fun e => (e.val ∩ B).Nonempty))
        (by intro e; simp)
        (fun e => OAI.Problem313.Reindex.influence p (fun x => f x) e)]
      apply Finset.sum_congr rfl
      intro i hi
      exact OAI.Problem313.restrictionInfluence_eq_reindexInfluence p (fun x => f x) i.val
  have hjoin : ∀ y x, OAI.Problem313.restrictCube (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) (fun x => OAI.Problem313.boolReal (f x)) y x = OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) x y)) := by
    intro y x
    rfl
  have hfun : ∀ y, OAI.Problem313.restrictCube (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) (fun x => OAI.Problem313.boolReal (f x)) y = fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (↑e ∩ B).Nonempty) x y)) := by
    intro y
    funext x
    exact hjoin y x
  simp_rw [hfun]
  rw [hsum] at hAvg
  exact hAvg
  intro y
  have hlow := OAI.Problem313.BiasedFourier.low_degree_estimate
      (ι := {e : OpenAIMath186Extension.Edge n r // (e.val ∩ B).Nonempty})
      hp hp1
      (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e => (e.val ∩ B).Nonempty) x y))
      (m : ℝ) ?hm ?horbit
  simp_rw [OAI.Problem313.restrictionInfluence_eq_reindexInfluence]
  exact hlow
  exact_mod_cast (le_trans (Nat.succ_le_of_lt (Nat.zero_lt_succ r)) hm_m)
  intro i
  apply OAI.Problem313.Reindex.influence_le_total_div
    (S := Finset.univ.filter
      (fun e : {e : OpenAIMath186Extension.Edge n r // (e.val ∩ B).Nonempty} =>
        ((e.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B =
          ((i.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B))
  · exact_mod_cast Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hm_m
  change (m : ℝ) ≤ ((Finset.univ.filter (fun e : {e : OpenAIMath186Extension.Edge n r // (↑e ∩ B).Nonempty} => (((e.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B) = (((i.val : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) \ B))).card : ℝ)
  try simp [Finset.card_subtype]
  trace_state
  trace_state
  try exact le_of_lt hp
  have hcard := ProofSteps.free_edge_orbit_card (n := n) (r := r) (m := m) (B := B) hm_m
  have hBcard : B.card = m := by simpa using hB
  exact ProofSteps.free_edge_orbit_subtype_card B i (by exact_mod_cast (hcard hBcard i))
  intro j hj
  exact ProofSteps.free_edge_influence_orbit_eq B i j (by simpa using hj) hf y
  exact le_of_lt hp
  exact le_of_lt hp1
  simp_rw [← Finset.mul_sum]
  ring_nf
  skip
  rw [Finset.sum_comm]
  simp_rw [show (fun x : OpenAIMath186Extension.Config n r => f x) = f from rfl, ProofSteps.influence_eq_edgeInfluence]
  trace_state
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  trans ((r : ℝ) * ((n - 1).choose (m - 1) : ℝ) * OpenAIMath186Extension.totalInfluence p f)
  rw [OpenAIMath186Extension.totalInfluence]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have hnonneg : 0 ≤ OpenAIMath186Extension.edgeInfluence p f e := by
    rw [← ProofSteps.influence_eq_edgeInfluence f e]
    exact OAI.Problem313.Reindex.influence_nonneg (le_of_lt hp) (le_of_lt hp1) f e
  have hsum_const :
      (∑ x : Finset (Fin n) with x.card = m,
        if (↑e ∩ x).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else (0 : ℝ))
      = OpenAIMath186Extension.edgeInfluence p f e *
        (∑ x : Finset (Fin n) with x.card = m,
          if (↑e ∩ x).Nonempty then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : (↑e ∩ x).Nonempty <;> simp [h]
  calc
    (∑ x : Finset (Fin n) with x.card = m,
        if (↑e ∩ x).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else (0 : ℝ))
    = OpenAIMath186Extension.edgeInfluence p f e *
        (∑ x : Finset (Fin n) with x.card = m,
          if (↑e ∩ x).Nonempty then (1 : ℝ) else 0) := hsum_const
    _ ≤ OpenAIMath186Extension.edgeInfluence p f e *
        ((r * (n - 1).choose (m - 1) : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left
          · exact_mod_cast (ProofSteps.block_incidence_count (n := n) (r := r) (m := m) (y := e))
          · exact hnonneg
    _ = ↑r * ↑((n - 1).choose (m - 1)) * OpenAIMath186Extension.edgeInfluence p f e := by
          norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos r) hm_m
  have hid := ProofSteps.block_choice_identity (n := n) (m := m) (r := r) hm_pos hm_le_n
  rw [hid]
  ring_nf
  rfl

lemma ProofSteps.capture_support_probability_lower {n r m : ℕ} {L k : ℝ}
    (S : Finset (OpenAIMath186Extension.Edge n r))
    (hS : 1 ≤ S.card ∧ (S.card : ℝ) ≤ L)
    (hcap : (r : ℝ) * L * ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ))
    (hm2 : 2 ≤ m) (hmn : m ≤ n) (hr : 2 ≤ r)
    (hL : L = (k / (r : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)))
    (hk : 0 ≤ k) :
    (m : ℝ) / (2 * (n : ℝ)) ≤
      ∑ b : Finset (Fin n),
        if b.card = m ∧ 1 ≤ {e ∈ S | (↑e ∩ b).Nonempty}.card ∧ (({e ∈ S | (↑e ∩ b).Nonempty}).card : ℝ) ≤ k
        then (1 : ℝ) / (n.choose m : ℝ) else 0
 := by
  obtain ⟨u, hu_mem, hu_low, hu_high⟩ := ProofSteps.capture_support_probability S hr hS.1 hS.2 hL hk
  have hsing := OAI.Problem313.blockProbability_singleton_inter_ge_half
      (U := (Finset.univ : Finset (Fin n)))
      (V := S.biUnion (fun e => (e : Finset (Fin n))))
      (by intro x hx; simp)
      hu_mem hm2 (by simpa using hmn) ?_
  trace_state
  rw [OAI.Problem313.blockProbability] at hsing
  all_goals trace_state
  rotate_right
  have hcard_e : ∀ e : OpenAIMath186Extension.Edge n r, (e : Finset (Fin n)).card = r := by
    intro e
    exact e.2
  have hcard_biUnion : (S.biUnion (fun e => (e : Finset (Fin n)))).card ≤ S.card * r := by
    calc
      (S.biUnion (fun e => (e : Finset (Fin n)))).card ≤ ∑ e ∈ S, ((e : Finset (Fin n))).card := Finset.card_biUnion_le
      _ = ∑ e ∈ S, r := by
          apply Finset.sum_congr rfl
          intro e he
          exact hcard_e e
      _ = S.card * r := by simp
  have hVnr : ((S.biUnion (fun e => (e : Finset (Fin n)))).card : ℝ) ≤ (S.card : ℝ) * (r : ℝ) := by
    exact_mod_cast hcard_biUnion
  have hSL : (S.card : ℝ) * (r : ℝ) ≤ L * (r : ℝ) := by
    exact mul_le_mul_of_nonneg_right hS.2 (by positivity)
  have hVrL : ((S.biUnion (fun e => (e : Finset (Fin n)))).card : ℝ) ≤ (r : ℝ) * L := by
    nlinarith [hVnr, hSL]
  have hV_ge : (1 : ℝ) ≤ ((S.biUnion (fun e => (e : Finset (Fin n)))).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨u, hu_mem⟩)
  rw [Finset.card_univ, Fintype.card_fin]
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hV_le_sub : ((S.biUnion fun e => (e : Finset (Fin n))).card : ℝ) - 1 ≤ (r : ℝ) * L := by
    linarith [hVrL]
  have hnum_le : (((S.biUnion fun e => (e : Finset (Fin n))).card : ℝ) - 1) * ((m : ℝ) - 1) ≤ ((r : ℝ) * L) * ((m : ℝ) - 1) := by
    exact mul_le_mul_of_nonneg_right hV_le_sub hm1_nonneg
  rw [Nat.cast_sub hm1, Nat.cast_sub hn1] at hcap
  norm_num at hcap
  exact le_trans (div_le_div_of_nonneg_right hnum_le (le_of_lt hn1_pos)) hcap
  rw [Finset.card_powersetCard] at hsing
  rw [Finset.card_univ, Fintype.card_fin] at hsing
  refine le_trans hsing ?_
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := by
    exact_mod_cast (Nat.choose_pos hmn)
  have hrecip_nonneg : 0 ≤ (1 : ℝ) / (n.choose m : ℝ) := by
    exact le_of_lt (div_pos (by norm_num) hchoose_pos)
  set V : Finset (Fin n) := S.biUnion (fun e => (e : Finset (Fin n)))
  set t : Finset (Finset (Fin n)) :=
      (Finset.powersetCard m Finset.univ).filter (fun B => B ∩ V = {u})
    with ht
  rw [Finset.card_eq_sum_ones]
  rw [Nat.cast_sum]
  simp only [Nat.cast_one]
  rw [Finset.sum_div]
  rw [Finset.sum_filter]
  refine le_trans (b := ∑ a ∈ Finset.powersetCard m Finset.univ, if a.card = m ∧ (1 : ℕ) ≤ {e ∈ S | (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) ∩ a).Nonempty}.card ∧ (({e ∈ S | (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) ∩ a).Nonempty}).card : ℝ) ≤ k then (1 : ℝ) / (n.choose m : ℝ) else (0 : ℝ)) ?_ ?_
  apply Finset.sum_le_sum
  intro a ha
  by_cases hcap : a ∩ V = {u}
  have hu_low_full : 1 ≤ {e ∈ S | u ∈ (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)))}.card := by
    simpa using hu_low
  have hu_high_full : (({e ∈ S | u ∈ (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)))}).card : ℝ) ≤ k := by
    simpa using hu_high
  rw [if_pos hcap]
  have hacard : a.card = m := (Finset.mem_powersetCard.mp ha).2
  have hu_a : u ∈ a := by
    have hua : u ∈ a ∩ V := by
      rw [hcap]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_inter.mp hua).1
  have hsubset_low :
      {e ∈ S | u ∈ (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)))} ⊆
        {e ∈ S | ((((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) ∩ a)).Nonempty} := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, ⟨u, Finset.mem_inter.mpr ⟨he.2, hu_a⟩⟩⟩
  · have hsubset_high :
        {e ∈ S | ((((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) ∩ a)).Nonempty} ⊆
          {e ∈ S | u ∈ (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)))} := by
      intro e he
      simp only [Finset.mem_filter] at he ⊢
      rcases he.2 with ⟨x, hx⟩
      have hxe := (Finset.mem_inter.mp hx).1
      have hxa := (Finset.mem_inter.mp hx).2
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, he.1, hxe⟩
      have hxcap : x ∈ a ∩ V := Finset.mem_inter.mpr ⟨hxa, hxV⟩
      have hxu : x = u := by
        rw [hcap] at hxcap
        simpa using hxcap
      exact ⟨he.1, by simpa [hxu] using hxe⟩
    have hcard_le_nat := Finset.card_le_card hsubset_low
    have hcard_ge_nat := Finset.card_le_card hsubset_high
    have hA_low := le_trans hu_low_full hcard_le_nat
    have hcard_ge_real : (({e ∈ S | ((((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)) ∩ a)).Nonempty}).card : ℝ) ≤
          (({e ∈ S | u ∈ (((e : OpenAIMath186Extension.Edge n r) : Finset (Fin n)))}).card : ℝ) := by
      exact_mod_cast hcard_ge_nat
    have hA_high := le_trans hcard_ge_real hu_high_full
    rw [if_pos ⟨hacard, hA_low, hA_high⟩]
  · rw [if_neg hcap]
    split_ifs
    · exact hrecip_nonneg
    · norm_num
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.powersetCard m Finset.univ))
    (by
      intro b _ hb
      split_ifs with hcond
      · exact hrecip_nonneg
      · norm_num)

lemma ProofSteps.captured_low_degree_mass {n r m : ℕ} {p L k : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool)
    (hf : OpenAIMath186Extension.VertexInvariant f)
    (hm_ge : r + 1 ≤ m) (hm_le : m ≤ n)
    (hr : 2 ≤ r)
    (hk : k = Real.sqrt (p * (1 - p)) * Real.log (m : ℝ) / 64)
    (hL : L = Real.rpow (k / (r : ℝ)) ((r : ℝ) / ((r : ℝ) - 1)))
    (hcap : (r : ℝ) * L * ((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ)) :
    (∑ S : Finset (OpenAIMath186Extension.Edge n r) with
        1 ≤ S.card ∧ (S.card : ℝ) ≤ L,
      (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
      ≤ (2 : ℝ) * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ) *
          OpenAIMath186Extension.totalInfluence p f
 := by
  classical
  have hm_pos_nat : 0 < m := lt_of_lt_of_le (Nat.succ_pos r) hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_pos_nat hm_le)
  have hblock := ProofSteps.block_restriction_estimate (n := n) (r := r) (p := p) hp hp1 f hf m hm_ge hm_le
  rcases lt_or_ge L (1 : ℝ) with hLlt | hLge
  have hsum0 : (∑ S : Finset (OpenAIMath186Extension.Edge n r) with 1 ≤ S.card ∧ (S.card : ℝ) ≤ L, (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter] at hS
    have hS1 : 1 ≤ S.card := hS.2.1
    have hSL : (S.card : ℝ) ≤ L := hS.2.2
    have hS1r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1
    nlinarith
  rw [hsum0]
  have htot_nonneg : 0 ≤ OpenAIMath186Extension.totalInfluence p f := by
    have hparse := ProofSteps.weighted_parseval_influence (n := n) (r := r) (p := p) hp hp1 f
    have hleft_nonneg : 0 ≤ (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : ℝ) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := by
      exact Finset.sum_nonneg (fun S hS => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hpb_pos : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
    nlinarith
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hm_pow_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ (-1 / 4 : ℝ) := by
    exact Real.rpow_nonneg (le_of_lt hm_pos) _
  have hprod_nonneg : (0 : ℝ) ≤ (2 : ℝ) * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hr_nonneg) hm_pow_nonneg
  exact mul_nonneg hprod_nonneg htot_nonneg
  have hk_nonneg : 0 ≤ k := by
    rw [hk]
    have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm_pos_nat
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_one_nat
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_one
    have hsqrt_nonneg : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
    have hprod_nonneg : 0 ≤ Real.sqrt (p * (1 - p)) * Real.log (m : ℝ) :=
      mul_nonneg hsqrt_nonneg hlog_nonneg
    exact div_nonneg hprod_nonneg (by norm_num)
  rw [show (2 : ℝ) * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f = (4 : ℝ) * (((r : ℝ) / 2) * (m : ℝ) ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f) by ring]
  refine OAI.Problem313.block_capture_mass_le
      ((Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ L))
      (fun B : Finset (Fin n) => if B.card = m then (1 : ℝ) / (n.choose m : ℝ) else 0)
      (fun S : Finset (OpenAIMath186Extension.Edge n r) => (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
      (fun B S => B.card = m ∧ 1 ≤ {e ∈ S | (↑e ∩ B).Nonempty}.card ∧ ({e ∈ S | (↑e ∩ B).Nonempty}.card : ℝ) ≤ k)
      (m : ℝ) (n : ℝ) (((r : ℝ) / 2) * (m : ℝ) ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f)
      hm_pos hn_pos ?_ ?_ ?_ ?_
  intro b; by_cases hb : b.card = m <;> simp [hb]
  intro i; exact sq_nonneg _
  intro i hi
  rw [Finset.mem_filter] at hi
  have hlower := ProofSteps.capture_support_probability_lower (S := i) hi.2 (by simpa using hcap) (by exact le_trans hr (le_trans (Nat.le_succ r) hm_ge)) hm_le hr hL hk_nonneg
  calc
    ↑m / ((2 : ℝ) * ↑n) ≤ ∑ b : Finset (Fin n), if b.card = m ∧ (1 : ℕ) ≤ {e ∈ i | (↑e ∩ b).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ b).Nonempty}.card : ℝ) ≤ k then (1 : ℝ) / ↑(n.choose m) else 0 := hlower
    _ = ∑ b : Finset (Fin n), if b.card = m ∧ (1 : ℕ) ≤ {e ∈ i | (↑e ∩ b).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ b).Nonempty}.card : ℝ) ≤ k then (if b.card = m then (1 : ℝ) / ↑(n.choose m) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hbcard : b.card = m <;> simp [hbcard]
  have hblock_k := hblock
  rw [← hk] at hblock_k
  have hchoose_pos_nat : 0 < n.choose m := Nat.choose_pos hm_le
  have hchoose_pos : 0 < (n.choose m : ℝ) := by exact_mod_cast hchoose_pos_nat
  have hchoose_ne : (n.choose m : ℝ) ≠ 0 := ne_of_gt hchoose_pos
  have hchoose_nonneg : 0 ≤ (1 / (n.choose m : ℝ)) := by positivity
  have hrewrite :
      (∑ b : Finset (Fin n),
        (if b.card = m then (1 : ℝ) / (n.choose m : ℝ) else 0) *
          ∑ i : Finset (OpenAIMath186Extension.Edge n r),
            if b.card = m ∧ 1 ≤ {e ∈ i | (↑e ∩ b).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ b).Nonempty}.card : ℝ) ≤ k then
              (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
            else 0)
        = (1 / (n.choose m : ℝ)) *
            (∑ B : Finset (Fin n) with B.card = m,
              ∑ i : Finset (OpenAIMath186Extension.Edge n r),
                if 1 ≤ {e ∈ i | (↑e ∩ B).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ B).Nonempty}.card : ℝ) ≤ k then
                  (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
                else 0) := by
    calc
      (∑ b : Finset (Fin n),
        (if b.card = m then (1 : ℝ) / (n.choose m : ℝ) else 0) *
          ∑ i : Finset (OpenAIMath186Extension.Edge n r),
            if b.card = m ∧ 1 ≤ {e ∈ i | (↑e ∩ b).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ b).Nonempty}.card : ℝ) ≤ k then
              (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
            else 0)
        = ∑ b : Finset (Fin n),
            if b.card = m then
              ((1 : ℝ) / (n.choose m : ℝ)) *
                ∑ i : Finset (OpenAIMath186Extension.Edge n r),
                  if 1 ≤ {e ∈ i | (↑e ∩ b).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ b).Nonempty}.card : ℝ) ≤ k then
                    (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
                  else 0
            else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hbm : b.card = m <;> simp [hbm]
      _ = (1 / (n.choose m : ℝ)) *
            (∑ B : Finset (Fin n) with B.card = m,
              ∑ i : Finset (OpenAIMath186Extension.Edge n r),
                if 1 ≤ {e ∈ i | (↑e ∩ B).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ B).Nonempty}.card : ℝ) ≤ k then
                  (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
                else 0) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hrewrite]
  have hbound := mul_le_mul_of_nonneg_left hblock_k hchoose_nonneg
  calc
    (1 / ↑(n.choose m)) *
        (∑ B : Finset (Fin n) with B.card = m,
          ∑ i : Finset (OpenAIMath186Extension.Edge n r),
            if 1 ≤ {e ∈ i | (↑e ∩ B).Nonempty}.card ∧ ({e ∈ i | (↑e ∩ B).Nonempty}.card : ℝ) ≤ k then
              (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) i)^2
            else 0)
      ≤ (1 / ↑(n.choose m)) *
          (↑(n.choose m) * (↑m ^ (-1 / 4 : ℝ) * (↑r * ↑m / ↑n * OpenAIMath186Extension.totalInfluence p f))) := hbound
    _ = (2 : ℝ) * ↑m / ↑n * ((↑r : ℝ) / 2 * ↑m ^ (-1 / 4 : ℝ) * OpenAIMath186Extension.totalInfluence p f) := by
      field_simp [hchoose_ne]

lemma ProofSteps.completion_low_degree_scale {n r m : ℕ} {A I : ℝ}
    (hr : 3 ≤ r)
    (hm_ge : r + 1 ≤ m) (hm_le : m ≤ n)
    (hfourth : ((m : ℝ) ^ (-1 / 4 : ℝ)) * (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1)
    (hmass : A ≤ (2 * (r : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ)) * I)
    (hI : 0 ≤ I) :
    A ≤ (2 * (r : ℝ) / (Real.log (n : ℝ)).rpow ((r : ℝ) / ((r : ℝ) - 1))) * I
 := by
  have hscale := ProofSteps.completion_low_degree_factor (n := n) (r := r) (m := m) hr hm_ge hm_le hfourth
  exact le_trans hmass (mul_le_mul_of_nonneg_right hscale hI)

lemma ProofSteps.completion_high_degree_terms {α : Type} [Fintype α] {L : ℝ}
    (a b : α → ℝ) (hL : 0 < L)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    L * (∑ i ∈ (Finset.univ : Finset α).filter (fun i => L < a i), b i) ≤
      ∑ i : α, a i * b i
 := by
  calc
  L * (∑ i ∈ (Finset.univ : Finset α).filter (fun i => L < a i), b i) = ∑ i ∈ (Finset.univ : Finset α).filter (fun i => L < a i), L * b i := by
    exact (Finset.mul_sum ((Finset.univ : Finset α).filter (fun i => L < a i)) b L)
  _ ≤ ∑ i ∈ (Finset.univ : Finset α).filter (fun i => L < a i), a i * b i := by
    apply Finset.sum_le_sum
    intro i hi
    have hiL : L < a i := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_right (le_of_lt hiL) (hb i)
  _ ≤ ∑ i : α, a i * b i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ ((Finset.univ : Finset α).filter (fun i => L < a i))
    · intro i _ _
      exact mul_nonneg (ha i) (hb i)

lemma ProofSteps.completion_filtered_sum_bound {ι : Type} [Fintype ι] {L : ℝ} (a b : ι → ℝ) (hL : 0 < L) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) : (∑ i : ι with L < a i, b i) ≤ (1 / L) * (∑ i : ι, a i * b i)
 := by
  rw [one_div_mul_eq_div L (∑ i : ι, a i * b i)]
  rw [le_div_iff₀ hL]
  rw [mul_comm]
  exact ProofSteps.completion_high_degree_terms a b hL ha hb

lemma ProofSteps.completion_high_degree_tail {n r : ℕ} {p L : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (f : OpenAIMath186Extension.Config n r → Bool)
    (hL : 0 < L) :
    (∑ S : Finset (OpenAIMath186Extension.Edge n r) with L < (S.card : ℝ),
      (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
      ≤ ((p * (1 - p)) / L) * OpenAIMath186Extension.totalInfluence p f
 := by
  have hfilt := ProofSteps.completion_filtered_sum_bound
      (ι := Finset (OpenAIMath186Extension.Edge n r))
      (a := fun S => (S.card : ℝ))
      (b := fun S => (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
      hL
      (fun S => by exact_mod_cast Nat.zero_le S.card)
      (fun S => sq_nonneg (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S))
  have hweight := ProofSteps.weighted_parseval_influence hp hp1 f
  calc
    (∑ S : Finset (OpenAIMath186Extension.Edge n r) with L < (S.card : ℝ),
        (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2)
        ≤ (1 / L) * (∑ S : Finset (OpenAIMath186Extension.Edge n r),
            (S.card : ℝ) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S)^2) := hfilt
    _ = (1 / L) * ((p * (1 - p)) * OpenAIMath186Extension.totalInfluence p f) := by rw [hweight]
    _ = ((p * (1 - p)) / L) * OpenAIMath186Extension.totalInfluence p f := by ring

lemma ProofSteps.completion_bias_cancel_v2 {r α σ logm logn L : ℝ}
    (hr_pos : 0 < r)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hα_nonneg : 0 ≤ α) (hα_le_two : α ≤ 2)
    (hlogm_pos : 0 < logm) (hlogn_pos : 0 < logn)
    (hlog : logn / 3 ≤ logm)
    (hL : L = (σ * logm / (64 * r)).rpow α) :
    σ ^ (2 : ℕ) / L ≤ ((192 * r).rpow α) / logn.rpow α
 := by
  let t : ℝ := logm / (64 * r)
  have ht_pos : 0 < t := by
    dsimp [t]
    positivity
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have h1t_nonneg : 0 ≤ 1 / t := by
    positivity
  have hL_t : L = (σ * t).rpow α := by
    rw [hL]
    congr 1
    dsimp [t]
    ring
  have hgeneric : σ ^ (2 : ℕ) / (σ * t).rpow α ≤ (1 / t).rpow α := by
    simp only [Real.rpow_eq_pow]
    have hpower : σ ^ (2 : ℕ) ≤ σ ^ α := by
      simpa only [Real.rpow_two] using
        (Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le_one hα_le_two)
    have hσt_pos : 0 < σ * t := mul_pos hσ_pos ht_pos
    calc
      σ ^ (2 : ℕ) / (σ * t) ^ α ≤ σ ^ α / (σ * t) ^ α :=
        div_le_div_of_nonneg_right hpower (le_of_lt (Real.rpow_pos_of_pos hσt_pos α))
      _ = (1 / t) ^ α := by
        rw [Real.mul_rpow (le_of_lt hσ_pos) ht_nonneg,
          Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) ht_nonneg, Real.one_rpow]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hσ_pos α),
          ne_of_gt (Real.rpow_pos_of_pos ht_pos α)]
  have htmul : logn ≤ (192 * r) * t := by
    dsimp [t]
    have hlog3 : logn ≤ 3 * logm := by
      nlinarith [hlog]
    calc
      logn ≤ 3 * logm := hlog3
      _ = (192 * r) * (logm / (64 * r)) := by
        field_simp [ne_of_gt hr_pos]
        ring
  have hinv : 1 / t ≤ (192 * r) / logn := by
    apply (div_le_div_iff₀ ht_pos hlogn_pos).2
    simpa only [one_mul] using htmul
  have hratio_rpow : (1 / t).rpow α ≤ ((192 * r) / logn).rpow α :=
    Real.rpow_le_rpow h1t_nonneg hinv hα_nonneg
  have hdiv : ((192 * r) / logn).rpow α = ((192 * r).rpow α) / logn.rpow α := by
    simp only [Real.rpow_eq_pow]
    rw [Real.div_rpow (by positivity : 0 ≤ (192 : ℝ) * r) (le_of_lt hlogn_pos)]
  calc
    σ ^ (2 : ℕ) / L = σ ^ (2 : ℕ) / (σ * t).rpow α := by rw [hL_t]
    _ ≤ (1 / t).rpow α := hgeneric
    _ ≤ ((192 * r) / logn).rpow α := hratio_rpow
    _ = ((192 * r).rpow α) / logn.rpow α := hdiv

lemma ProofSteps.completion_alpha_le_two {r : ℝ} (hr : 3 ≤ r) : r / (r - 1) ≤ 2
 := by
  have hr1 : 0 < r - 1 := by nlinarith [hr]
  rw [div_le_iff₀ hr1]
  nlinarith [hr]
