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
import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.Combinatorics.SharpThreshold.BlockIncidence
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import OAI.Combinatorics.SharpThreshold.FourierRestrictionMass
import OAI.Combinatorics.SharpThreshold.FourierHypercontractive
import OAI.Combinatorics.SharpThreshold.OrbitInfluence

def oai186Block (n : Nat) : Type := {B : Finset (Fin n) // B.card = Nat.sqrt n}

noncomputable def oai186FreePart (n r : Nat) (B : oai186Block n) (S : Finset (OpenAIMath186Extension.Edge n r)) : Finset (OpenAIMath186Extension.Edge n r) := by
  classical
  exact S.filter (fun e => (e.1 ∩ (B.1)).Nonempty)

noncomputable def oai186CaptureP (r n : Nat) (p : Real) (B : oai186Block n) (S : Finset (OpenAIMath186Extension.Edge n r)) : Prop :=
  1 ≤ (oai186FreePart n r B S).card ∧ ((oai186FreePart n r B S).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))

def oai186Touches (n r : Nat) (B : oai186Block n) (e : OpenAIMath186Extension.Edge n r) : Prop :=
  (e.1 ∩ (B.1)).Nonempty

noncomputable def oai186LowSet (r n : Nat) (p : Real) : Finset (Finset (OpenAIMath186Extension.Edge n r)) :=
  (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)))

lemma ProofSteps.p16fc7101_r1 (r : Nat) (hr : 3 ≤ r) : ∀ᶠ n : ℕ in Filter.atTop, r + 1 ≤ Nat.sqrt n := by
  refine Filter.eventually_atTop.mpr ⟨(r+1)*(r+1), fun n hn => ?_⟩
  rw [Nat.le_sqrt]
  nlinarith

lemma ProofSteps.p16fc7101_log (r : Nat) (hr : 3 ≤ r) : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : ℝ) := by
  refine Filter.eventually_atTop.mpr ⟨64, fun n hn => ?_⟩
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n:ℝ) < (((Nat.sqrt n : ℕ):ℝ) + 1)^2 := by
    have hnat := Nat.lt_succ_sqrt n
    have hcast : (n:ℝ) < ((Nat.sqrt n).succ : ℕ) * ((Nat.sqrt n).succ : ℕ) := by exact_mod_cast hnat
    have hsucc : (((Nat.sqrt n).succ : ℕ) : ℝ) = ((Nat.sqrt n : ℕ):ℝ) + 1 := by
      rw [Nat.succ_eq_add_one]
      push_cast
      ring
    rw [hsucc] at hcast
    simpa [pow_two] using hcast
  have hsqrt_lt : Real.sqrt (n:ℝ) < ((Nat.sqrt n : ℕ):ℝ) + 1 := by
    have h := Real.sqrt_lt_sqrt hnpos.le hlt
    rwa [Real.sqrt_sq (by positivity)] at h
  have h2 : (2:ℝ) ≤ Real.sqrt (n:ℝ) := by
    have hnn : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    calc (2:ℝ) = Real.sqrt 4 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (n:ℝ) := Real.sqrt_le_sqrt hnn
  have hm_gt : Real.sqrt (n:ℝ)/2 < ((Nat.sqrt n : ℕ):ℝ) := by linarith
  have hpos1 : (0:ℝ) < Real.sqrt (n:ℝ)/2 := by linarith
  have step1 : Real.log (Real.sqrt (n:ℝ)/2) ≤ Real.log ((Nat.sqrt n : ℕ):ℝ) := Real.log_le_log hpos1 hm_gt.le
  have step2 : Real.log (Real.sqrt (n:ℝ)/2) = Real.log (Real.sqrt (n:ℝ)) - Real.log 2 := Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hnpos)) (by norm_num)
  have step3 : Real.log (Real.sqrt (n:ℝ)) = Real.log (n:ℝ)/2 := Real.log_sqrt hnpos.le
  have step4 : 6 * Real.log 2 ≤ Real.log (n:ℝ) := by
    have h64 : Real.log 64 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith [step1, step2, step3, step4]

lemma ProofSteps.p16fc7101_poly1 (r : Nat) (hr : 3 ≤ r) : ∀ᶠ n : ℕ in Filter.atTop, (r : ℝ) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (n : ℝ) ^ (-(1/2 : ℝ)) ≤ 1/2 := by
  have hr1 : (1:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hα : (0:ℝ) < (r:ℝ)/((r:ℝ)-1) := by
    apply div_pos
    · linarith
    · linarith
  have hlo : Asymptotics.IsLittleO Filter.atTop
      (fun x:ℝ => Real.log x ^ ((r:ℝ)/((r:ℝ)-1))) (fun x:ℝ => x ^ (1/2:ℝ)) :=
    isLittleO_log_rpow_rpow_atTop ((r:ℝ)/((r:ℝ)-1)) (by norm_num : (0:ℝ) < (1/2:ℝ))
  have hlo_nat : Asymptotics.IsLittleO Filter.atTop
      (fun n:ℕ => Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)))
      (fun n:ℕ => (n:ℝ) ^ (1/2:ℝ)) :=
    hlo.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo_r : Asymptotics.IsLittleO Filter.atTop
      (fun n:ℕ => (r:ℝ) * (Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1))))
      (fun n:ℕ => (n:ℝ) ^ (1/2:ℝ)) :=
    hlo_nat.const_mul_left (r:ℝ)
  have htend : Filter.Tendsto
      (fun n:ℕ => ((r:ℝ) * (Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)))) / ((n:ℝ) ^ (1/2:ℝ)))
      Filter.atTop (nhds 0) := hlo_r.tendsto_div_nhds_zero
  have hev : ∀ᶠ n:ℕ in Filter.atTop,
      ((r:ℝ) * (Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)))) / ((n:ℝ) ^ (1/2:ℝ)) ≤ 1/2 :=
    htend.eventually (Iic_mem_nhds (a := (1/2:ℝ)) (b := 0) (by norm_num))
  filter_upwards [hev] with n hn
  rw [Real.rpow_neg (show (0:ℝ) ≤ (n:ℝ) by positivity), ← div_eq_mul_inv]
  exact hn

lemma ProofSteps.p16fc7101_poly2 (r : Nat) (hr : 3 ≤ r) : ∀ᶠ n : ℕ in Filter.atTop, ((Nat.sqrt n : Nat) : ℝ) ^ (-(1/4 : ℝ)) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1 := by
  have hlo : (fun x : ℝ => Real.log x ^ ((r:ℝ)/((r:ℝ)-1))) =o[Filter.atTop] (fun x : ℝ => x ^ (1/8:ℝ)) := isLittleO_log_rpow_rpow_atTop ((r:ℝ)/((r:ℝ)-1)) (by norm_num)
  have hlo_nat : (fun n : ℕ => Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1))) =o[Filter.atTop] (fun n : ℕ => (n:ℝ) ^ (1/8:ℝ)) := hlo.comp_tendsto tendsto_natCast_atTop_atTop
  have hlo_c : (fun n : ℕ => (2:ℝ)^(1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1))) =o[Filter.atTop] (fun n : ℕ => (n:ℝ) ^ (1/8:ℝ)) := hlo_nat.const_mul_left ((2:ℝ)^(1/4:ℝ))
  have htend : Filter.Tendsto (fun n : ℕ => (2:ℝ)^(1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) / (n:ℝ)^(1/8:ℝ)) Filter.atTop (nhds 0) := hlo_c.tendsto_div_nhds_zero
  have hB : ∀ᶠ n : ℕ in Filter.atTop, (2:ℝ)^(1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) / (n:ℝ)^(1/8:ℝ) ≤ 1 := htend.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hA : ∀ᶠ n : ℕ in Filter.atTop, ((Nat.sqrt n : ℕ):ℝ)^(-(1/4:ℝ)) ≤ (2:ℝ)^(1/4:ℝ) * (n:ℝ)^(-(1/8:ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨64, fun n hn => ?_⟩
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (n:ℝ) < (((Nat.sqrt n : ℕ):ℝ) + 1)^2 := by
      have h : (n:ℝ) < ((Nat.sqrt n + 1 : ℕ):ℝ) * ((Nat.sqrt n + 1 : ℕ):ℝ) := by
        exact_mod_cast (Nat.lt_succ_sqrt n)
      push_cast at h
      nlinarith [h]
    have hsqrt_lt : Real.sqrt (n:ℝ) < ((Nat.sqrt n : ℕ):ℝ) + 1 := by
      have h := Real.sqrt_lt_sqrt hnpos.le hlt
      rwa [Real.sqrt_sq (by positivity)] at h
    have h2 : (2:ℝ) ≤ Real.sqrt (n:ℝ) := by
      have hnn : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      calc (2:ℝ) = Real.sqrt 4 := by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (n:ℝ) := Real.sqrt_le_sqrt hnn
    have hm_gt : Real.sqrt (n:ℝ)/2 < ((Nat.sqrt n : ℕ):ℝ) := by linarith
    have hpos1 : (0:ℝ) < Real.sqrt (n:ℝ)/2 := by linarith
    have hle : Real.sqrt (n:ℝ)/2 ≤ ((Nat.sqrt n : ℕ):ℝ) := le_of_lt hm_gt
    have key1 : ((Nat.sqrt n : ℕ):ℝ)^(-(1/4:ℝ)) ≤ (Real.sqrt (n:ℝ)/2)^(-(1/4:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos1 hle (by norm_num : (-(1/4:ℝ)) ≤ 0)
    have key2 : (Real.sqrt (n:ℝ)/2)^(-(1/4:ℝ)) = (2:ℝ)^(1/4:ℝ) * (n:ℝ)^(-(1/8:ℝ)) := by
      rw [Real.div_rpow (Real.sqrt_nonneg n) (by norm_num : (0:ℝ) ≤ 2)]
      have hsqrtpow : (Real.sqrt (n:ℝ))^(-(1/4:ℝ)) = (n:ℝ)^(-(1/8:ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (n:ℝ))]
        rw [show (1:ℝ)/2 * (-(1/4)) = -(1/8) by norm_num]
      have h2pow : (2:ℝ)^(-(1/4:ℝ)) = ((2:ℝ)^(1/4:ℝ))⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      rw [hsqrtpow, h2pow, div_inv_eq_mul]
      ring
    rw [key2] at key1
    exact key1
  filter_upwards [hA, hB] with n hAn hBn
  have hlog_nonneg : (0:ℝ) ≤ Real.log (n:ℝ) := Real.log_natCast_nonneg n
  have hpow_nonneg : (0:ℝ) ≤ Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) := Real.rpow_nonneg hlog_nonneg _
  have hkey : (2:ℝ)^(1/4:ℝ) * (n:ℝ)^(-(1/8:ℝ)) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) = (2:ℝ)^(1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) / (n:ℝ)^(1/8:ℝ) := by
    rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ (n:ℝ)), div_eq_mul_inv]
    ring
  calc ((Nat.sqrt n : ℕ):ℝ)^(-(1/4:ℝ)) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1))
      ≤ ((2:ℝ)^(1/4:ℝ) * (n:ℝ)^(-(1/8:ℝ))) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) := by
          apply mul_le_mul_of_nonneg_right hAn hpow_nonneg
    _ = (2:ℝ)^(1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) / (n:ℝ)^(1/8:ℝ) := hkey
    _ ≤ 1 := hBn

lemma ProofSteps.threshold_exists (r : Nat) (hr : 3 ≤ r) : ∃ N : Nat, 3 ≤ N ∧ r < N ∧ ∀ n : Nat, N ≤ n → (r + 1 ≤ Nat.sqrt n) ∧ (Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) ∧ ((r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) ∧ (((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r), ∃ N : Nat, 3 ≤ N ∧ r < N ∧ ∀ n : Nat, N ≤ n → (r + 1 ≤ Nat.sqrt n) ∧ (Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) ∧ ((r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) ∧ (((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∃ N : Nat, 3 ≤ N ∧ r < N ∧ ∀ n : Nat, N ≤ n → (r + 1 ≤ Nat.sqrt n) ∧ (Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) ∧ ((r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) ∧ (((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∀ᶠ n : ℕ in Filter.atTop, r + 1 ≤ Nat.sqrt n);
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : ℝ));
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∀ᶠ n : ℕ in Filter.atTop, (r : ℝ) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (n : ℝ) ^ (-(1/2 : ℝ)) ≤ 1/2);
    let __assembly_child3 : Prop := (∀ (r : Nat) (hr : 3 ≤ r), ∀ᶠ n : ℕ in Filter.atTop, ((Nat.sqrt n : Nat) : ℝ) ^ (-(1/4 : ℝ)) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1);
    ∀ (h_p16fc7101_r1 : __assembly_child0),
    ∀ (h_p16fc7101_log : __assembly_child1),
    ∀ (h_p16fc7101_poly1 : __assembly_child2),
    ∀ (h_p16fc7101_poly2 : __assembly_child3),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro __assembly_child3
      intro h_p16fc7101_r1 h_p16fc7101_log h_p16fc7101_poly1 h_p16fc7101_poly2
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2 __assembly_child3
      exact (by
        intro r hr
        have hcomb : ∀ᶠ n : ℕ in Filter.atTop,
            (r + 1 ≤ Nat.sqrt n) ∧ (Real.log (n : ℝ) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : ℝ)) ∧
            ((r : ℝ) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (n : ℝ) ^ (-(1/2 : ℝ)) ≤ 1/2) ∧
            (((Nat.sqrt n : Nat) : ℝ) ^ (-(1/4 : ℝ)) * (Real.log (n : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1) := by
          filter_upwards [h_p16fc7101_r1 r hr, h_p16fc7101_log r hr, h_p16fc7101_poly1 r hr, h_p16fc7101_poly2 r hr] with n h1 h2 h3 h4
          exact ⟨h1, h2, h3, h4⟩
        rw [Filter.eventually_atTop] at hcomb
        obtain ⟨a, ha⟩ := hcomb
        refine ⟨max a (max 3 (r + 1)), ?_, ?_, ?_⟩
        · exact le_trans (le_max_left 3 (r + 1)) (le_max_right a (max 3 (r + 1)))
        · have hm : r + 1 ≤ max a (max 3 (r + 1)) := le_trans (le_max_right 3 (r + 1)) (le_max_right a (max 3 (r + 1)))
          omega
        · intro n hn
          exact ha n (le_trans (le_max_left a (max 3 (r + 1))) hn)
      )) (@ProofSteps.p16fc7101_r1) (@ProofSteps.p16fc7101_log) (@ProofSteps.p16fc7101_poly1) (@ProofSteps.p16fc7101_poly2)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.pce3972e8_parseval_bound (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (hnr : r ≤ n) (hnN : n < N) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) : OpenAIMath186Extension.variance p f ≤ (1/4:Real) * OpenAIMath186Extension.totalInfluence p f := by
  set g : (OpenAIMath186Extension.Edge n r → Bool) → ℝ := fun x => OAI.Problem313.boolReal (f x) with hg_def
  have hweight : ∀ x : OpenAIMath186Extension.Edge n r → Bool, OpenAIMath186Extension.weight p x = OAI.Problem313.Reindex.weight p x := by
    intro x
    simp [OpenAIMath186Extension.weight, OAI.Problem313.Reindex.weight]
  have hchar_empty : ∀ x : OpenAIMath186Extension.Edge n r → Bool, OAI.Problem313.BiasedFourier.char p (∅ : Finset (OpenAIMath186Extension.Edge n r)) x = 1 := by
    intro x
    simp [OAI.Problem313.BiasedFourier.char]
  have hweightB : ∀ x : OpenAIMath186Extension.Edge n r → Bool, OpenAIMath186Extension.weight p x = OAI.Problem313.BiasedFourier.weight p x := by
    intro x
    simp [OpenAIMath186Extension.weight, OAI.Problem313.BiasedFourier.weight, OAI.Problem313.BiasedFourier.scalarWeight]
  have hmean : OpenAIMath186Extension.mean p f = OAI.Problem313.BiasedFourier.coeff p g (∅ : Finset (OpenAIMath186Extension.Edge n r)) := by
    simp only [OpenAIMath186Extension.mean, OAI.Problem313.BiasedFourier.coeff, hg_def]
    simp only [hweightB, hchar_empty, mul_one]
    congr 1
    apply Finset.ext
    intro x
    simp
  have hvar1 : OpenAIMath186Extension.variance p f = ∑ x, OpenAIMath186Extension.weight p x * (g x - OAI.Problem313.BiasedFourier.coeff p g (∅ : Finset (OpenAIMath186Extension.Edge n r)))^2 := by
    simp only [OpenAIMath186Extension.variance, hmean]
    congr 1
  have hvv : (∑ x, OAI.Problem313.BiasedFourier.weight p x * (g x - OAI.Problem313.BiasedFourier.coeff p g (∅:Finset (OpenAIMath186Extension.Edge n r)))^2) = (∑ S ∈ Finset.univ.erase (∅:Finset (OpenAIMath186Extension.Edge n r)), OAI.Problem313.BiasedFourier.coeff p g S^2) := by
    convert OAI.Problem313.BiasedFourier.variance_eq_nonempty (ι := OpenAIMath186Extension.Edge n r) hp hp1 g using 2 <;> (ext x; simp)
  have hvariance : OpenAIMath186Extension.variance p f = ∑ S with Finset.Nonempty S, OAI.Problem313.BiasedFourier.coeff p g S^2 := by
    rw [hvar1]
    rw [show (∑ x, OpenAIMath186Extension.weight p x * (g x - OAI.Problem313.BiasedFourier.coeff p g (∅:Finset (OpenAIMath186Extension.Edge n r)))^2) = (∑ x, OAI.Problem313.BiasedFourier.weight p x * (g x - OAI.Problem313.BiasedFourier.coeff p g (∅:Finset (OpenAIMath186Extension.Edge n r)))^2) from by
      apply Finset.sum_congr rfl
      intro x _
      rw [hweightB]]
    rw [hvv]
    congr 1
    apply Finset.ext
    intro S
    simp [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
  have hbd : (∑ S, (Finset.card S:ℝ)*OAI.Problem313.BiasedFourier.coeff p g S^2) = p*(1-p)*(∑ i, OAI.Problem313.Reindex.influence p f i) := OAI.Problem313.BiasedFourier.boolean_dirichlet (ι := OpenAIMath186Extension.Edge n r) hp hp1 f
  have hedge : ∀ e : OpenAIMath186Extension.Edge n r, OpenAIMath186Extension.edgeInfluence p f e = OAI.Problem313.Reindex.influence p f e := by
    intro e
    simp only [OpenAIMath186Extension.edgeInfluence, OAI.Problem313.Reindex.influence]
    apply Finset.sum_congr ?_ ?_
    · ext x; simp
    · intro x _
      have key : ∀ (b : Bool) (i : DecidableEq (OpenAIMath186Extension.Edge n r)),
          f (@Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) i x e b)
          = f (@Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) (Classical.decEq _) x e b) := by
        intro b i
        rw [Subsingleton.elim i (Classical.decEq _)]
      rw [hweight x]
      simp only [key]
  have hTI_sum : (∑ i, OAI.Problem313.Reindex.influence p f i) = OpenAIMath186Extension.totalInfluence p f := by
    simp only [OpenAIMath186Extension.totalInfluence]
    apply Finset.sum_congr ?_ ?_
    · ext x; simp
    · intro e _
      exact (hedge e).symm
  have hdirichlet : (∑ S, (Finset.card S : ℝ) * OAI.Problem313.BiasedFourier.coeff p g S^2) = p*(1-p)*OpenAIMath186Extension.totalInfluence p f := by
    rw [hbd, hTI_sum]
  have hweight_nonneg : ∀ x : OpenAIMath186Extension.Config n r, (0:ℝ) ≤ OpenAIMath186Extension.weight p x := by
    intro x; simp only [OpenAIMath186Extension.weight]; apply Finset.prod_nonneg; intro e _
    split_ifs with h
    · exact le_of_lt hp
    · exact le_of_lt (by linarith [hp1])
  have hTI : (0:ℝ) ≤ OpenAIMath186Extension.totalInfluence p f := by
    simp only [OpenAIMath186Extension.totalInfluence]; apply Finset.sum_nonneg; intro e _
    simp only [OpenAIMath186Extension.edgeInfluence]; apply Finset.sum_nonneg; intro x _
    split_ifs with h
    · exact hweight_nonneg x
    · exact le_refl 0
  have hσ : p*(1-p) ≤ (1/4:ℝ) := by nlinarith [sq_nonneg (p - 1/2)]
  have hvd := OAI.Problem313.variance_le_dirichlet_of_fourier (ι := OpenAIMath186Extension.Edge n r)
    (OAI.Problem313.BiasedFourier.coeff p g) (OpenAIMath186Extension.variance p f)
    (p*(1-p)*OpenAIMath186Extension.totalInfluence p f) hvariance hdirichlet
  calc OpenAIMath186Extension.variance p f ≤ p*(1-p)*OpenAIMath186Extension.totalInfluence p f := hvd
    _ ≤ (1/4:ℝ)*OpenAIMath186Extension.totalInfluence p f := by
        apply mul_le_mul_of_nonneg_right hσ hTI

lemma ProofSteps.pce3972e8_constant_ratio (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (hnr : r ≤ n) (hnN : n < N) : (1/4:Real) ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) := by
  have hratio : (1/4:ℝ) ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) / (Real.log (n:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1)) := by
    have hr1 : (1:ℝ) < (r:ℝ) := by exact_mod_cast (show (1:ℕ) < r by omega)
    have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_trans hr hnr)
    have hLn_pos : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
    have hnN' : (n:ℝ) < (N:ℝ) := by exact_mod_cast hnN
    have hle : Real.log (n:ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log (by linarith) (le_of_lt hnN')
    have hα : 0 ≤ (r:ℝ)/((r:ℝ)-1) := by
      apply div_nonneg
      · linarith
      · linarith
    have hpow : Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ Real.log (N:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) :=
      Real.rpow_le_rpow (le_of_lt hLn_pos) hle hα
    have hLα_pos : 0 < Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) := Real.rpow_pos_of_pos hLn_pos _
    have hmain : (1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) := by
      have h1 : (1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ (Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4 := by nlinarith [hpow]
      have h2 : (Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4 ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) := le_max_right _ _
      linarith
    rw [le_div_iff₀ hLα_pos]
    exact hmain
  exact hratio

lemma ProofSteps.small_case (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (hnr : r ≤ n) (hnN : n < N) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) : OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f := by
  have hratio : (1/4:ℝ) ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) / (Real.log (n:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1)) := by
    have hr1 : (1:ℝ) < (r:ℝ) := by exact_mod_cast (show (1:ℕ) < r by omega)
    have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_trans hr hnr)
    have hLn_pos : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
    have hnN' : (n:ℝ) < (N:ℝ) := by exact_mod_cast hnN
    have hle : Real.log (n:ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log (by linarith) (le_of_lt hnN')
    have hα : 0 ≤ (r:ℝ)/((r:ℝ)-1) := by
      apply div_nonneg
      · linarith
      · linarith
    have hpow : Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ Real.log (N:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) :=
      Real.rpow_le_rpow (le_of_lt hLn_pos) hle hα
    have hLα_pos : 0 < Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) := Real.rpow_pos_of_pos hLn_pos _
    have hmain : (1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) := by
      have h1 : (1/4:ℝ) * Real.log (n:ℝ) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ (Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4 := by nlinarith [hpow]
      have h2 : (Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4 ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) := le_max_right _ _
      linarith
    rw [le_div_iff₀ hLα_pos]
    exact hmain
  have hweight_nonneg : ∀ x : OpenAIMath186Extension.Config n r, (0:ℝ) ≤ OpenAIMath186Extension.weight p x := by
    intro x; simp only [OpenAIMath186Extension.weight]; apply Finset.prod_nonneg; intro e _
    split_ifs with h
    · exact le_of_lt hp
    · exact le_of_lt (by linarith [hp1])
  have hTI : (0:ℝ) ≤ OpenAIMath186Extension.totalInfluence p f := by
    simp only [OpenAIMath186Extension.totalInfluence]; apply Finset.sum_nonneg; intro e _
    simp only [OpenAIMath186Extension.edgeInfluence]; apply Finset.sum_nonneg; intro x _
    split_ifs with h
    · exact hweight_nonneg x
    · exact le_refl 0
  have hparse : OpenAIMath186Extension.variance p f ≤ (1/4) * OpenAIMath186Extension.totalInfluence p f :=
    ProofSteps.pce3972e8_parseval_bound r hr N hN3 n hnr hnN p hp hp1 f hf
  calc OpenAIMath186Extension.variance p f ≤ (1/4) * OpenAIMath186Extension.totalInfluence p f := hparse
    _ ≤ max ((2:ℝ)*(r:ℝ) + (192*(r:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))) ((Real.log (N:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1))/4) / (Real.log (n:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1)) * OpenAIMath186Extension.totalInfluence p f := by
        apply mul_le_mul_of_nonneg_right hratio hTI

lemma ProofSteps.p9833123c_dirichlet (r : Nat) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) : (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f := by
  classical
  have h := OAI.Problem313.BiasedFourier.boolean_dirichlet (ι := OpenAIMath186Extension.Edge n r) hp hp1 f
  rw [h]
  congr 1
  rw [OpenAIMath186Extension.totalInfluence]
  apply Finset.sum_congr rfl
  intro e _
  simp only [OpenAIMath186Extension.edgeInfluence, OAI.Problem313.Reindex.influence, OpenAIMath186Extension.weight, OAI.Problem313.Reindex.weight]
  apply Finset.sum_congr (Finset.ext (fun x => by simp))
  intro x _
  have upd : ∀ (d1 d2 : DecidableEq (OpenAIMath186Extension.Edge n r)) (b : Bool),
      @Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) d1 x e b
        = @Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) d2 x e b := by
    intro d1 d2 b
    exact congrArg (fun d : DecidableEq (OpenAIMath186Extension.Edge n r) =>
      @Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) d x e b) (Subsingleton.elim d1 d2)
  rw [upd (fun a b => Classical.propDecidable (a = b)) (fun a b => Subtype.instDecidableEq a b) true,
      upd (fun a b => Classical.propDecidable (a = b)) (fun a b => Subtype.instDecidableEq a b) false]

lemma ProofSteps.p9833123c_tailtrunc (r : Nat) (n : Nat) (p : Real) (f : OpenAIMath186Extension.Config n r → Bool) (L : Real) (hL : 0 < L) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => L < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ L⁻¹ * (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) := by
  classical
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => L < (S.card : ℝ)),
      OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2
      ≤ L⁻¹ * ((S.card : ℝ) * OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨_, hcard⟩ := hS
    have hLpos : 0 < L⁻¹ := inv_pos.mpr hL
    have hLm : (1:ℝ) ≤ L⁻¹ * (S.card : ℝ) := by
      calc (1:ℝ) = L⁻¹ * L := (inv_mul_cancel₀ (ne_of_gt hL)).symm
        _ ≤ L⁻¹ * (S.card : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hcard) (le_of_lt hLpos)
    calc OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2
        = 1 * OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2 := by ring
      _ ≤ (L⁻¹ * (S.card : ℝ)) * OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2 := by
          apply mul_le_mul_of_nonneg_right hLm (sq_nonneg _)
      _ = L⁻¹ * ((S.card : ℝ) * OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S ^ 2) := by ring
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro S _ _
  exact mul_nonneg (le_of_lt (inv_pos.mpr hL)) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

lemma ProofSteps.p9833123c_bias (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) : p * (1 - p) / ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) ≤ (192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) := by
  have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrgt1 : (1:ℝ) < (r:ℝ) := by linarith
  have hm4 : (4:ℕ) ≤ n.sqrt := by omega
  have hmR : (1:ℝ) < ((n.sqrt : ℕ) : ℝ) := by exact_mod_cast (show (1:ℕ) < n.sqrt by omega)
  have hlogm_pos : (0:ℝ) < Real.log ((n.sqrt : ℕ) : ℝ) := Real.log_pos hmR
  have hnsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have hn16 : (16:ℕ) ≤ n := by nlinarith
  have hnR : (1:ℝ) < (n:ℝ) := by exact_mod_cast (show (1:ℕ) < n by omega)
  have hlogn_pos : (0:ℝ) < Real.log (n:ℝ) := Real.log_pos hnR
  have hppos : (0:ℝ) < p*(1-p) := mul_pos hp (by linarith)
  have hσpos : (0:ℝ) < Real.sqrt (p*(1-p)) := Real.sqrt_pos.mpr hppos
  have hσnonneg : (0:ℝ) ≤ Real.sqrt (p*(1-p)) := le_of_lt hσpos
  have hσsq : Real.sqrt (p*(1-p))^2 = p*(1-p) := by rw [Real.sq_sqrt (le_of_lt hppos)]
  have hσle1 : Real.sqrt (p*(1-p)) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [hp, hp1, sq_nonneg p]
  have hrm1 : (0:ℝ) < (r:ℝ) - 1 := by linarith
  have hαpos : (0:ℝ) < (r:ℝ)/((r:ℝ)-1) := div_pos (by linarith) hrm1
  have hαle2 : (r:ℝ)/((r:ℝ)-1) ≤ 2 := by rw [div_le_iff₀ hrm1]; linarith
  have h2α : (0:ℝ) ≤ 2 - (r:ℝ)/((r:ℝ)-1) := by linarith
  have hc_pos : (0:ℝ) < 64 * (r:ℝ) := by positivity
  have h192 : (192:ℝ) * (r:ℝ) = 3 * (64 * (r:ℝ)) := by ring
  have hσ2α : Real.sqrt (p*(1-p)) ^ (2 - (r:ℝ)/((r:ℝ)-1)) ≤ 1 := Real.rpow_le_one hσnonneg hσle1 h2α
  have hlogle : Real.log (n:ℝ) ≤ 3 * Real.log ((n.sqrt:ℕ):ℝ) := by linarith [h2]
  have hlogpow : (Real.log (n:ℝ))^((r:ℝ)/((r:ℝ)-1)) ≤ (3:ℝ)^((r:ℝ)/((r:ℝ)-1)) * (Real.log ((n.sqrt:ℕ):ℝ))^((r:ℝ)/((r:ℝ)-1)) := by
    have h3p : (0:ℝ) ≤ (3:ℝ) := by norm_num
    have hmul : (3 * Real.log ((n.sqrt:ℕ):ℝ))^((r:ℝ)/((r:ℝ)-1)) = (3:ℝ)^((r:ℝ)/((r:ℝ)-1)) * (Real.log ((n.sqrt:ℕ):ℝ))^((r:ℝ)/((r:ℝ)-1)) := Real.mul_rpow h3p (le_of_lt hlogm_pos)
    rw [← hmul]
    exact Real.rpow_le_rpow (le_of_lt hlogn_pos) hlogle (le_of_lt hαpos)
  set σ : ℝ := Real.sqrt (p*(1-p)) with hσdef
  set Lm : ℝ := Real.log ((Nat.sqrt n : ℕ) : ℝ) with hLmdef
  set Ln : ℝ := Real.log (n:ℝ) with hLndef
  set α : ℝ := (r:ℝ)/((r:ℝ)-1) with hαdef
  have hpσ : p*(1-p) = σ^(2:ℝ) := hσsq.symm.trans (Real.rpow_natCast σ 2).symm
  have hσ2r : σ^(2:ℝ) = σ^α * σ^(2-α) := by
    rw [← Real.rpow_add hσpos]
    rw [show α + (2 - α) = (2:ℝ) from by ring]
  have hσsq_le : p*(1-p) ≤ σ^α := by
    rw [hpσ]
    calc σ^(2:ℝ) = σ^α * σ^(2-α) := hσ2r
      _ ≤ σ^α * 1 := mul_le_mul_of_nonneg_left hσ2α (le_of_lt (Real.rpow_pos_of_pos hσpos α))
      _ = σ^α := mul_one _
  have hspos : (0:ℝ) < σ^α := Real.rpow_pos_of_pos hσpos α
  have hbase : (0:ℝ) < σ*Lm/((64:ℝ)*r) := div_pos (mul_pos hσpos hlogm_pos) hc_pos
  have hDpos : (0:ℝ) < (σ*Lm/((64:ℝ)*r))^α := Real.rpow_pos_of_pos hbase α
  have h3m : (1:ℝ) ≤ (3*Lm)/Ln := by
    rw [le_div_iff₀ hlogn_pos]
    linarith [hlogle]
  have hbase_le : σ ≤ ((3*Lm)/Ln)*σ := by
    have h := mul_le_mul_of_nonneg_right h3m (le_of_lt hσpos)
    simpa using h
  have hkey : σ^α ≤ (((3*Lm)/Ln)*σ)^α := Real.rpow_le_rpow hσnonneg hbase_le (le_of_lt hαpos)
  have hcαpos : (0:ℝ) < ((64:ℝ)*r)^α := Real.rpow_pos_of_pos hc_pos α
  have hLmαpos : (0:ℝ) < Lm^α := Real.rpow_pos_of_pos hlogm_pos α
  have hLnαpos : (0:ℝ) < Ln^α := Real.rpow_pos_of_pos hlogn_pos α
  have hden : (σ*Lm/((64:ℝ)*r))^α = σ^α * Lm^α / ((64:ℝ)*r)^α := by
    rw [Real.div_rpow (mul_nonneg hσnonneg (le_of_lt hlogm_pos)) (le_of_lt hc_pos)]
    rw [Real.mul_rpow hσnonneg (le_of_lt hlogm_pos)]
  have hstep1 : p*(1-p)/(σ*Lm/((64:ℝ)*r))^α ≤ σ^α/(σ*Lm/((64:ℝ)*r))^α := div_le_div_of_nonneg_right hσsq_le (le_of_lt hDpos)
  have hstep2 : σ^α/((σ*Lm/((64:ℝ)*r))^α) = ((64:ℝ)*r)^α / Lm^α := by
    rw [hden]
    have h1 : σ^α ≠ 0 := ne_of_gt hspos
    have h2' : Lm^α ≠ 0 := ne_of_gt hLmαpos
    have h3' : ((64:ℝ)*r)^α ≠ 0 := ne_of_gt hcαpos
    field_simp
  have h192pow : ((192:ℝ)*r)^α = (3:ℝ)^α * ((64:ℝ)*r)^α := by
    rw [h192]
    exact Real.mul_rpow (by norm_num) (le_of_lt hc_pos)
  have hcross : ((64:ℝ)*r)^α * Ln^α ≤ ((192:ℝ)*r)^α * Lm^α := by
    calc ((64:ℝ)*r)^α * Ln^α ≤ ((64:ℝ)*r)^α * ((3:ℝ)^α * Lm^α) :=
          mul_le_mul_of_nonneg_left hlogpow (le_of_lt hcαpos)
      _ = (3:ℝ)^α * ((64:ℝ)*r)^α * Lm^α := by ring
      _ = ((192:ℝ)*r)^α * Lm^α := by rw [← h192pow]
  have hdiv : ((64:ℝ)*r)^α / Lm^α ≤ ((192:ℝ)*r)^α / Ln^α := by
    rw [le_div_iff₀ hLnαpos]
    rw [div_mul_eq_mul_div, div_le_iff₀ hLmαpos]
    exact hcross
  have hstep2s : σ^α/(σ*Lm/((64:ℝ)*r))^α ≤ ((192:ℝ)*r)^α / Ln^α := by
    rw [hstep2]
    exact hdiv
  exact hstep1.trans hstep2s

lemma ProofSteps.p9833123c_Lpos (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n) : 0 < (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) := by
  have hm1 : (1:ℝ) < ((n.sqrt : ℕ) : ℝ) := by
    have h2 : (1:ℕ) < n.sqrt := by omega
    exact_mod_cast h2
  have hlog : 0 < Real.log ((n.sqrt : ℕ) : ℝ) := Real.log_pos hm1
  have hp' : (0:ℝ) < 1 - p := by linarith
  have hsq : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp hp')
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hden : (0:ℝ) < 64 * (r:ℝ) := by linarith
  have hbase : 0 < Real.sqrt (p * (1 - p)) * Real.log ((n.sqrt : ℕ) : ℝ) / (64 * (r:ℝ)) :=
    div_pos (mul_pos hsq hlog) hden
  exact Real.rpow_pos_of_pos hbase _

lemma ProofSteps.p9833123c_ti_nonneg (r : Nat) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) : 0 ≤ OpenAIMath186Extension.totalInfluence p f := by
  classical
  rw [OpenAIMath186Extension.totalInfluence]
  refine Finset.sum_nonneg (fun e _ => ?_)
  rw [OpenAIMath186Extension.edgeInfluence]
  refine Finset.sum_nonneg (fun x _ => ?_)
  split_ifs with h
  · rw [OpenAIMath186Extension.weight]
    refine Finset.prod_nonneg (fun i _ => ?_)
    split_ifs with hx
    · exact le_of_lt hp
    · exact le_of_lt (sub_pos.mpr hp1)
  · exact le_refl 0

lemma ProofSteps.lc_tail (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child0 : Prop := (∀ (r : Nat) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child1 : Prop := (∀ (r : Nat) (n : Nat) (p : Real) (f : OpenAIMath186Extension.Config n r → Bool) (L : Real) (hL : 0 < L), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => L < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ L⁻¹ * (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2));
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)), p * (1 - p) / ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) ≤ (192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)));
    let __assembly_child3 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n), 0 < (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)));
    let __assembly_child4 : Prop := (∀ (r : Nat) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool), 0 ≤ OpenAIMath186Extension.totalInfluence p f);
    ∀ (h_p9833123c_dirichlet : __assembly_child0),
    ∀ (h_p9833123c_tailtrunc : __assembly_child1),
    ∀ (h_p9833123c_bias : __assembly_child2),
    ∀ (h_p9833123c_Lpos : __assembly_child3),
    ∀ (h_p9833123c_ti_nonneg : __assembly_child4),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro __assembly_child3
      intro __assembly_child4
      intro h_p9833123c_dirichlet h_p9833123c_tailtrunc h_p9833123c_bias h_p9833123c_Lpos h_p9833123c_ti_nonneg
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2 __assembly_child3 __assembly_child4
      exact (by
        intro r hr n p hp hp1 f _hf h1 h2
        set Lc : Real := (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) with hLc
        have hLpos := h_p9833123c_Lpos r hr n p hp hp1 h1
        have hdir := h_p9833123c_dirichlet r n p hp hp1 f
        have hti := h_p9833123c_ti_nonneg r n p hp hp1 f
        have hbias := h_p9833123c_bias r hr n p hp hp1 h1 h2
        have htail := h_p9833123c_tailtrunc r n p f Lc hLpos
        rw [hdir] at htail
        refine le_trans htail ?_
        have hLHS : Lc⁻¹ * (p * (1 - p) * OpenAIMath186Extension.totalInfluence p f) = (p * (1 - p) / Lc) * OpenAIMath186Extension.totalInfluence p f := by
          rw [div_eq_mul_inv]
          ring
        rw [hLHS]
        exact mul_le_mul_of_nonneg_right hbias hti
      )) (@ProofSteps.p9833123c_dirichlet) (@ProofSteps.p9833123c_tailtrunc) (@ProofSteps.p9833123c_bias) (@ProofSteps.p9833123c_Lpos) (@ProofSteps.p9833123c_ti_nonneg)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.p5859bc5d_variance_split (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) := by
  have hw : ∀ x : OpenAIMath186Extension.Config n r, OpenAIMath186Extension.weight p x = OAI.Problem313.BiasedFourier.weight p x := by
    intro x
    simp [OpenAIMath186Extension.weight, OAI.Problem313.BiasedFourier.weight, OAI.Problem313.BiasedFourier.scalarWeight]
  have hmean : OpenAIMath186Extension.mean p f = OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) ∅ := by
    simp only [OpenAIMath186Extension.mean, OAI.Problem313.BiasedFourier.coeff_empty]
    exact Finset.sum_congr (by ext x; simp) (fun x _ => by rw [hw x])
  have hvar : OpenAIMath186Extension.variance p f = ∑ x, OAI.Problem313.BiasedFourier.weight p x * (OAI.Problem313.boolReal (f x) - OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) ∅) ^ 2 := by
    simp only [OpenAIMath186Extension.variance, hmean]
    exact Finset.sum_congr (by ext x; simp) (fun x _ => by rw [hw x])
  rw [hvar]
  have hparse := (OAI.Problem313.BiasedFourier.parseval hp hp1 (fun x => OAI.Problem313.boolReal (f x))).symm
  set g : OpenAIMath186Extension.Config n r → ℝ := fun x => OAI.Problem313.boolReal (f x) with hg
  have hNE := OAI.Problem313.BiasedFourier.variance_eq_nonempty (ι := OpenAIMath186Extension.Edge n r) (p := p) hp hp1 g
  simp only [hg] at hNE ⊢
  have hsumI : ∀ (I J : Fintype (OpenAIMath186Extension.Config n r)) (F : OpenAIMath186Extension.Config n r → ℝ),
      (@Finset.univ (OpenAIMath186Extension.Config n r) I).sum F =
        (@Finset.univ (OpenAIMath186Extension.Config n r) J).sum F := by
    intro I J F
    exact Finset.sum_congr (Finset.ext (fun x => by simp)) (fun x _ => rfl)
  have hL : (0:ℝ) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : ℝ) / (64 * (r : ℝ))) ^ ((r : ℝ) / ((r : ℝ) - 1)) := by
    apply Real.rpow_nonneg
    apply div_nonneg
    · apply mul_nonneg (Real.sqrt_nonneg _)
      have h4 : (4:ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast (by omega : 4 ≤ Nat.sqrt n)
      exact Real.log_nonneg (by linarith)
    · positivity
  refine (hsumI _ _ _).trans (hNE.trans ?_)
  have U : Finset (Finset (OpenAIMath186Extension.Edge n r)) := Finset.univ
  set E : ℝ := (Real.sqrt (p * ((1 : ℝ) - p)) * Real.log (Nat.sqrt n : ℝ) / ((64 : ℝ) * (r : ℝ))) ^ ((r : ℝ) / ((r : ℝ) - (1 : ℝ))) with hE
  have hL' : (0:ℝ) ≤ E := hL
  have e1 : (Finset.univ.erase (∅ : Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (S.card : ℝ) ≤ E)
      = (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ E) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, and_assoc]
    constructor
    · rintro ⟨hne, hle⟩
      exact ⟨Nat.one_le_iff_ne_zero.mpr (fun h => hne (Finset.card_eq_zero.mp h)), hle⟩
    · rintro ⟨h1', hle⟩
      refine ⟨?_, hle⟩
      intro h0
      rw [h0] at h1'
      simp only [Finset.card_empty] at h1'
      omega
  have e2 : (Finset.univ.erase (∅ : Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => ¬ (S.card : ℝ) ≤ E)
      = (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => E < (S.card : ℝ)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, not_le]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      intro h0
      rw [h0] at h
      simp only [Finset.card_empty, Nat.cast_zero] at h
      linarith
  rw [← e1, ← e2]
  conv_rhs => rw [Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).erase (∅ : Finset (OpenAIMath186Extension.Edge n r))) (p := fun S : Finset (OpenAIMath186Extension.Edge n r) => (S.card : ℝ) ≤ E)]
  exact Finset.sum_congr (Finset.ext (fun S => by simp)) (fun _ _ => rfl)

lemma ProofSteps.p5859bc5d_dirichlet (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f := by
  have hb := OAI.Problem313.BiasedFourier.boolean_dirichlet (ι := OpenAIMath186Extension.Edge n r) hp hp1 f
  rw [hb]
  congr 1
  simp only [OpenAIMath186Extension.totalInfluence]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [OAI.Problem313.Reindex.influence, OpenAIMath186Extension.edgeInfluence]
  refine Finset.sum_congr (by apply Finset.ext; intro x; simp) (fun x _ => ?_)
  have hw : OAI.Problem313.Reindex.weight p x = OpenAIMath186Extension.weight p x := by
    simp only [OAI.Problem313.Reindex.weight, OpenAIMath186Extension.weight]
  rw [hw]
  have hupd : ∀ (b : Bool), @Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b)) x e b = @Function.update (OpenAIMath186Extension.Edge n r) (fun _ => Bool) (Subtype.instDecidableEq) x e b := by
    intro b
    funext z
    simp only [Function.update_apply]
    by_cases hz : z = e <;> simp [hz]
  rw [hupd true]
  rw [hupd false]

lemma ProofSteps.p5859bc5d_nonneg (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f := by
  unfold OpenAIMath186Extension.totalInfluence OpenAIMath186Extension.edgeInfluence OpenAIMath186Extension.weight
  apply Finset.sum_nonneg
  intro e _
  apply Finset.sum_nonneg
  intro x _
  split_ifs with h
  · apply Finset.prod_nonneg
    intro e _
    split_ifs with he
    · exact le_of_lt hp
    · exact le_of_lt (sub_pos.mpr hp1)
  · exact le_refl 0

lemma ProofSteps.p5859bc5d_logpos (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) := by
  have h4 : 4 ≤ Nat.sqrt n := le_trans (by omega) h1
  have h16 : 16 ≤ n := by
    have := Nat.le_sqrt.mp h4
    omega
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact Real.rpow_pos_of_pos hlog _

lemma ProofSteps.lc_fourier (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1))) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child3 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)));
    ∀ (h_var : __assembly_child0),
    ∀ (h_dir : __assembly_child1),
    ∀ (h_nn : __assembly_child2),
    ∀ (h_log : __assembly_child3),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro __assembly_child3
      intro h_var h_dir h_nn h_log
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2 __assembly_child3
      exact (by
        intro r hr n p hp hp1 f hf h1
        refine ⟨h_var r hr n p hp hp1 f hf h1, h_dir r hr n p hp hp1 f hf h1, h_nn r hr n p hp hp1 f hf h1, h_log r hr n p hp hp1 f hf h1⟩
      )) (@ProofSteps.p5859bc5d_variance_split) (@ProofSteps.p5859bc5d_dirichlet) (@ProofSteps.p5859bc5d_nonneg) (@ProofSteps.p5859bc5d_logpos)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.lc_low_capture_cond (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2) : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2 := by
  have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hm4n : 4 ≤ Nat.sqrt n := by omega
  have hn4n : 4 ≤ n := le_trans hm4n (Nat.sqrt_le_self n)
  have hn4 : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn4n
  have hNpos : (0:ℝ) < (n:ℝ) := by linarith
  have hN1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hsqrtN_sq : (Real.sqrt (n:ℝ))^2 = (n:ℝ) := Real.sq_sqrt (le_of_lt hNpos)
  have hsqrtpos : (0:ℝ) < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtge1 : (1:ℝ) ≤ Real.sqrt (n:ℝ) := by nlinarith [hsqrtN_sq, hn4, hsqrtpos]
  have hmle : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n:ℝ) := Real.nat_sqrt_le_real_sqrt
  have hmul : ((Nat.sqrt n : ℝ) - 1) * Real.sqrt (n:ℝ) ≤ (Real.sqrt (n:ℝ) - 1) * Real.sqrt (n:ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hsqrtpos)
    linarith [hmle]
  have hratio : ((Nat.sqrt n : ℝ) - 1) / ((n:ℝ) - 1) ≤ (n:ℝ) ^ (-(1/2:ℝ)) := by
    have key : ((Nat.sqrt n : ℝ) - 1) / ((n:ℝ) - 1) ≤ 1 / Real.sqrt (n:ℝ) := by
      rw [div_le_div_iff₀ hN1 hsqrtpos]
      nlinarith [hmul, hsqrtN_sq, hsqrtge1]
    have hid : (n:ℝ) ^ (-(1/2:ℝ)) = 1 / Real.sqrt (n:ℝ) := by
      rw [Real.rpow_neg (le_of_lt hNpos), ← Real.sqrt_eq_rpow, inv_eq_one_div]
    rw [hid]; exact key
  have hlogm_nonneg : (0:ℝ) ≤ Real.log ((Nat.sqrt n : ℕ):ℝ) := by
    apply le_of_lt
    apply Real.log_pos
    exact_mod_cast (show (1:ℕ) < Nat.sqrt n by omega)
  have hlogm_le : Real.log ((Nat.sqrt n : ℕ):ℝ) ≤ Real.log (n:ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast (show (0:ℕ) < Nat.sqrt n by omega)
    · exact_mod_cast Nat.sqrt_le_self n
  have hσle1 : Real.sqrt (p*(1-p)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [hp, hp1]
  have h64rge1 : (1:ℝ) ≤ 64 * (r:ℝ) := by nlinarith [hr3]
  have h64rpos : (0:ℝ) < 64 * (r:ℝ) := by linarith
  have hLnn : (0:ℝ) ≤ Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ)) := by
    apply div_nonneg
    · exact mul_nonneg (Real.sqrt_nonneg _) hlogm_nonneg
    · exact le_of_lt h64rpos
  have hnum : Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) ≤ Real.log ((Nat.sqrt n : ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_right hσle1 hlogm_nonneg
    simpa using h
  have hstep1 : Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ)) ≤ Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ)) := by
    rw [div_le_div_iff₀ h64rpos h64rpos]
    nlinarith [hnum, h64rpos]
  have hstep2 : Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ)) ≤ Real.log ((Nat.sqrt n : ℕ):ℝ) :=
    div_le_self hlogm_nonneg h64rge1
  have hLle : Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ)) ≤ Real.log (n:ℝ) :=
    le_trans (le_trans hstep1 hstep2) hlogm_le
  have hαnn : (0:ℝ) ≤ (r:ℝ) / ((r:ℝ) - 1) := by
    apply div_nonneg (by positivity) (by linarith)
  have hpow_le : (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) ≤ (Real.log (n:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1)) :=
    Real.rpow_le_rpow hLnn hLle hαnn
  have hB : (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) * (n:ℝ)^(-(1/2:ℝ)) ≤ 1/2 := by
    have hstep : (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) * (n:ℝ)^(-(1/2:ℝ)) ≤ (r:ℝ) * (Real.log (n:ℝ)) ^ ((r:ℝ)/((r:ℝ)-1)) * (n:ℝ)^(-(1/2:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hNpos) _)
      apply mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact le_trans hstep h3
  have hcoef : (0:ℝ) ≤ (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) := by
    apply mul_nonneg (by positivity)
    exact Real.rpow_nonneg hLnn _
  calc (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) * (((Nat.sqrt n : ℕ):ℝ) - 1) / ((n:ℝ) - 1)
      = (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) * ((((Nat.sqrt n : ℕ):ℝ) - 1) / ((n:ℝ) - 1)) := by rw [mul_div_assoc]
    _ ≤ (r:ℝ) * (Real.sqrt (p*(1-p)) * Real.log ((Nat.sqrt n : ℕ):ℝ) / (64*(r:ℝ))) ^ ((r:ℝ)/((r:ℝ)-1)) * ((n:ℝ)^(-(1/2:ℝ))) := mul_le_mul_of_nonneg_left hratio hcoef
    _ ≤ 1/2 := hB

lemma ProofSteps.lc_low_final_glue (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1) : 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f ≤ 2 * (r : Real) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f := by
  have hI : (0 : ℝ) ≤ OpenAIMath186Extension.totalInfluence p f := ProofSteps.p9833123c_ti_nonneg r n p hp hp1 f
  have hlpos : (0 : ℝ) < Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) := ProofSteps.p5859bc5d_logpos r hr n p hp hp1 f hf h1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.zero_le r)
  have hcoef : (↑n.sqrt : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := by
    have hb : (0 : ℝ) ≤ (Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := le_of_lt (inv_pos.mpr hlpos)
    calc (↑n.sqrt : ℝ) ^ (-(1 / 4 : ℝ))
        = (↑n.sqrt : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hlpos), mul_one]
      _ ≤ 1 * (Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := mul_le_mul_of_nonneg_right h4 hb
      _ = (Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := one_mul _
  have hcoef2 : (2 : ℝ) * (r : ℝ) * (↑n.sqrt : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) * (r : ℝ) / Real.log (n : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hcoef (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0)
  exact mul_le_mul_of_nonneg_right hcoef2 hI

lemma ProofSteps.lc_cm_incidence (r : Nat) (hr : 3 ≤ r) (n : Nat) (e : OpenAIMath186Extension.Edge n r) : (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if (e.1 ∩ (B.1)).Nonempty then (1 : Real) else 0) ≤ ((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) := by
  obtain ⟨ef, hfcard⟩ := e
  set m := Nat.sqrt n with hm
  have hrn : r ≤ n := by
    rw [← hfcard]
    calc ef.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ ef
      _ = n := by simp
  have hn3 : 3 ≤ n := le_trans hr hrn
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn0)
  have h1m : 1 ≤ m := by
    rw [hm]
    exact Nat.succ_le_of_lt (Nat.sqrt_pos.mpr hn0)
  have hmn : m ≤ n := by rw [hm]; exact Nat.sqrt_le_self n
  simp only [Subtype.coe_mk]
  have hsub : ∀ x : Finset (Fin n), x ∈ ((Finset.univ : Finset (Fin n)).powersetCard m) ↔ x.card = m := by
    intro x; rw [Finset.mem_powersetCard]; simp
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Fin n)).powersetCard m) (h := hsub) (f := fun B => if (ef ∩ B).Nonempty then (1:ℝ) else 0)]
  have hpt : ∀ a ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      (if (ef ∩ a).Nonempty then (1:ℝ) else 0) ≤ ∑ v ∈ ef, if v ∈ a then (1:ℝ) else 0 := by
    intro a ha
    by_cases hne : (ef ∩ a).Nonempty
    · rw [if_pos hne]
      obtain ⟨v, hv⟩ := hne
      rw [Finset.mem_inter] at hv
      have h0 : ∀ i ∈ ef, (0:ℝ) ≤ (if i ∈ a then (1:ℝ) else 0) := by
        intro i hi; split <;> norm_num
      have hle := Finset.single_le_sum (f := fun v : Fin n => if v ∈ a then (1:ℝ) else 0) h0 hv.1
      rwa [if_pos hv.2] at hle
    · rw [if_neg hne]
      exact Finset.sum_nonneg (fun v hv => by split <;> norm_num)
  have hcn : ∀ v ∈ ef, (∑ a ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), if v ∈ a then (1:ℝ) else 0) = ↑(Nat.choose (n - 1) (m - 1)) := by
    intro v hv
    rw [Finset.sum_boole]
    have hcf : ({v} : Finset (Fin n)) ⊆ (Finset.univ : Finset (Fin n)) := by simp
    have hlem : ({v} : Finset (Fin n)).card ≤ m := by simp [h1m]
    have hcard := Finset.card_filter_powersetCard_subset ({v} : Finset (Fin n)) (Finset.univ : Finset (Fin n)) m hcf hlem
    simp only [Finset.singleton_subset_iff, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
    rw [hcard]
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun v hv => hcn v hv), Finset.sum_const, nsmul_eq_mul, hfcard]
  have hnat : Nat.choose n m * m = n * Nat.choose (n - 1) (m - 1) := by
    have h := Nat.choose_mul (n := n) (k := m) (s := 1) h1m
    rwa [Nat.choose_one_right, Nat.choose_one_right] at h
  have h1 : (m : ℝ) * ((Nat.choose n m : ℕ) : ℝ) = (n : ℝ) * ((Nat.choose (n - 1) (m - 1) : ℕ) : ℝ) := by
    rw [mul_comm (m : ℝ) ((Nat.choose n m : ℕ) : ℝ)]
    exact_mod_cast hnat
  have hA : ((Nat.choose (n - 1) (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((Nat.choose n m : ℕ) : ℝ) / (n : ℝ) := by
    rw [eq_div_iff hnR, mul_comm ((Nat.choose (n - 1) (m - 1) : ℕ) : ℝ) (n : ℝ), ← h1]
  rw [hA]
  exact le_of_eq (by ring)

lemma ProofSteps.lc_cm_normalize (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) : (0 ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) ∧ (0 < ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real)) ∧ (∀ e : OpenAIMath186Extension.Edge n r, 0 ≤ OpenAIMath186Extension.edgeInfluence p f e) ∧ (((((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) * (((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real))) / (((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real)) = 2 * (r : Real) * ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) := by
  have h4m : 4 ≤ Nat.sqrt n := by omega
  have hm_pos : (0:ℝ) < (Nat.sqrt n : ℝ) := by
    have hpos : (0:ℕ) < Nat.sqrt n := by omega
    exact_mod_cast hpos
  have hn4 : 4 ≤ n := le_trans h4m (Nat.sqrt_le_self n)
  have hn_pos : (0:ℝ) < (n : ℝ) := by
    have hpos : (0:ℕ) < n := by omega
    exact_mod_cast hpos
  have hmle : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hC_pos : (0:ℝ) < ((n.choose (Nat.sqrt n) : ℕ) : ℝ) := by
    have hpos : 0 < n.choose (Nat.sqrt n) := Nat.choose_pos hmle
    exact_mod_cast hpos
  have hweight : ∀ x : OpenAIMath186Extension.Config n r, (0:ℝ) ≤ OpenAIMath186Extension.weight p x := by
    intro x
    unfold OpenAIMath186Extension.weight
    apply Finset.prod_nonneg
    intro e he
    split_ifs with hx <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.rpow_nonneg (le_of_lt hm_pos) _
  · exact mul_pos (div_pos hm_pos (by linarith)) hC_pos
  · intro e
    unfold OpenAIMath186Extension.edgeInfluence
    apply Finset.sum_nonneg
    intro x hx
    split_ifs with hcond
    · exact hweight x
    · exact le_refl 0
  · have hden : ((Nat.sqrt n : ℝ) / (2 * (n : ℝ)) * (n.choose (Nat.sqrt n) : ℝ)) ≠ 0 :=
      ne_of_gt (mul_pos (div_pos hm_pos (by linarith)) hC_pos)
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hmne : (Nat.sqrt n : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hCne : ((n.choose (Nat.sqrt n) : ℝ)) ≠ 0 := ne_of_gt hC_pos
    field_simp

lemma ProofSteps.p69e2f462_setup (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) : 2 ≤ Nat.sqrt n ∧ 2 ≤ n ∧ Nat.sqrt n ≤ n ∧ (0 : Real) < (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) := by
  have hLpos : 0 < (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : ℝ) / (64 * (r : ℝ))) ^ ((r : ℝ) / ((r : ℝ) - 1)) := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1
    exact lt_of_lt_of_le zero_lt_one (le_trans h1 hS2)
  have hsqrt2 : 2 ≤ Nat.sqrt n := by
    by_contra hcon
    have hle1 : Nat.sqrt n ≤ 1 := by omega
    have hlog : Real.log ((Nat.sqrt n : Nat) : ℝ) = 0 := by
      have hcases : Nat.sqrt n = 0 ∨ Nat.sqrt n = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have hb : (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : ℝ) / (64 * (r : ℝ))) = 0 := by
      rw [hlog]; ring
    have hzero : (0 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) = 0 := by
      rw [Real.zero_rpow]
      have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact div_ne_zero (by linarith) (by linarith)
    rw [hb, hzero] at hLpos
    exact lt_irrefl 0 hLpos
  have hsqrtle : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  refine ⟨hsqrt2, ?_, hsqrtle, hLpos⟩
  exact le_trans hsqrt2 hsqrtle

lemma ProofSteps.p69e2f462_vbound (r : Nat) (n : Nat) (S : Finset (OpenAIMath186Extension.Edge n r)) : (((S.biUnion (fun e => e.1)).card : Nat) : Real) ≤ (r : Real) * (S.card : Real) := by
  have h1 : (S.biUnion (fun e => e.1)).card ≤ S.card * r := by
    calc (S.biUnion (fun e : OpenAIMath186Extension.Edge n r => e.1)).card ≤ ∑ e ∈ S, (e.1).card := Finset.card_biUnion_le
      _ = ∑ e ∈ S, r := Finset.sum_congr rfl (fun e _ => e.2)
      _ = S.card * r := by rw [Finset.sum_const, smul_eq_mul]
  calc ((S.biUnion (fun e => e.1)).card : Real) ≤ ((S.card * r : Nat) : Real) := by exact_mod_cast h1
    _ = (r : Real) * (S.card : Real) := by push_cast; ring

lemma ProofSteps.p69e2f462_deg (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hm2 : 2 ≤ Nat.sqrt n) : ∃ u ∈ S.biUnion (fun e => e.1), 1 ≤ (S.filter (fun e => u ∈ e.1)).card ∧ ((S.filter (fun e => u ∈ e.1)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e0, he0⟩ := hSne
  have hEne : e0.1.Nonempty := Finset.card_pos.mp (by rw [e0.2]; omega)
  have hVne : (S.biUnion (fun e => e.1)).Nonempty := ⟨e0.1.min' hEne, Finset.mem_biUnion.mpr ⟨e0, he0, Finset.min'_mem _ hEne⟩⟩
  classical
  have hSpos : 0 < S.card := by omega
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hSpos
  have hEne : e0.1.Nonempty := Finset.card_pos.mp (by rw [e0.2]; omega)
  have hVne : (S.biUnion (fun e => e.1)).Nonempty :=
    ⟨e0.1.min' hEne, Finset.mem_biUnion.mpr ⟨e0, he0, Finset.min'_mem _ hEne⟩⟩
  obtain ⟨u, huV, hmin⟩ :=
    Finset.exists_min_image (s := S.biUnion (fun e => e.1))
      (f := fun u : Fin n => (S.filter (fun e : OpenAIMath186Extension.Edge n r => u ∈ e.1)).card) hVne
  refine ⟨u, huV, ?_, ?_⟩
  · obtain ⟨e, heS, hue⟩ := Finset.mem_biUnion.mp huV
    have hpos : 0 < (S.filter (fun e : OpenAIMath186Extension.Edge n r => u ∈ e.1)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hue⟩⟩
    omega
  have hsum : (∑ x ∈ S.biUnion (fun e => e.1), (S.filter (fun e => x ∈ e.1)).card) = r * S.card := by
    have key : ∀ x : Fin n, (S.filter (fun e => x ∈ e.1)) = (Finset.univ.filter (fun j : OpenAIMath186Extension.Edge n r => j ∈ S ∧ x ∈ j.1)) := by
      intro x
      ext j
      simp [Finset.mem_filter]
    simp only [key]
    rw [← Finset.sum_card_eq_sum_biUnion_card (fun e => e.1) S]
    have hcalc : (∑ j ∈ S, (j.1).card) = S.card * r := by
      rw [Finset.sum_congr rfl (fun j _ => j.2), Finset.sum_const, smul_eq_mul]
    rw [hcalc]
    exact Nat.mul_comm _ _
  have hminbound : ((S.filter (fun e => u ∈ e.1)).card : ℝ) ≤ (r : ℝ) * (S.card : ℝ) / ((S.biUnion (fun e => e.1)).card : ℝ) := by
    have h1 : (S.biUnion (fun e => e.1)).card • (S.filter (fun e => u ∈ e.1)).card ≤ ∑ x ∈ S.biUnion (fun e => e.1), (S.filter (fun e => x ∈ e.1)).card :=
      Finset.card_nsmul_le_sum (S.biUnion (fun e => e.1)) (fun x => (S.filter (fun e => x ∈ e.1)).card) ((S.filter (fun e => u ∈ e.1)).card) (fun x hx => hmin x hx)
    rw [hsum] at h1
    rw [nsmul_eq_mul] at h1
    have h2 : ((S.biUnion (fun e => e.1)).card : ℝ) * ((S.filter (fun e => u ∈ e.1)).card : ℝ) ≤ (r : ℝ) * (S.card : ℝ) := by exact_mod_cast h1
    have hvpos : (0:ℝ) < ((S.biUnion (fun e => e.1)).card : ℝ) := by
      have hpos : 0 < (S.biUnion (fun e => e.1)).card := Finset.card_pos.mpr hVne
      exact_mod_cast hpos
    rw [le_div_iff₀ hvpos]
    linarith [h2]
  set s : ℝ := (S.card : ℝ) with hs
  set v : ℝ := ((S.biUnion fun e => e.1).card : ℝ) with hv
  set d : ℝ := ((S.filter fun e => u ∈ e.1).card : ℝ) with hd
  set K : ℝ := √(p * ((1:ℝ) - p)) * Real.log (↑n.sqrt) / ((64:ℝ) * (r:ℝ)) with hK
  have hcard : S.card ≤ (S.biUnion fun e => e.1).card ^ r := by
    have hinj : Function.Injective (fun e : OpenAIMath186Extension.Edge n r => e.1) := fun a b h => Subtype.ext h
    have hsub : S.image (fun e : OpenAIMath186Extension.Edge n r => e.1) ⊆ (S.biUnion fun e => e.1).powersetCard r := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨e, heS, rfl⟩ := hx
      rw [Finset.mem_powersetCard]
      exact ⟨fun y hy => Finset.mem_biUnion.mpr ⟨e, heS, hy⟩, e.2⟩
    have hcl := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard] at hcl
    exact le_trans hcl (Nat.choose_le_pow _ r)
  have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hrne : (r:ℝ) ≠ 0 := ne_of_gt hrpos
  have hrm1 : (r:ℝ) - 1 ≠ 0 := by intro hh; linarith
  have hexp_nonneg : (0:ℝ) ≤ ((r:ℝ) - 1) / (r:ℝ) := by apply div_nonneg <;> linarith
  have hspos : 0 < s := by rw [hs]; exact_mod_cast hSpos
  have hvpos : 0 < v := by rw [hv]; exact_mod_cast Finset.card_pos.mpr hVne
  have hcardR : s ≤ v ^ r := by rw [hs, hv]; exact_mod_cast hcard
  have hlog : 0 ≤ Real.log ((n.sqrt : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ n.sqrt by omega))
  have hK0 : 0 ≤ K := by
    rw [hK]
    apply div_nonneg
    · apply mul_nonneg (Real.sqrt_nonneg _) hlog
    · apply mul_nonneg (by norm_num) (le_of_lt hrpos)
  have hu : s ^ (1 / (↑r:ℝ)) ≤ v := by
    have hpow : s ^ (1 / (↑r:ℝ)) ≤ (v ^ r) ^ (1 / (↑r:ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hspos) hcardR (div_nonneg (by norm_num) (le_of_lt hrpos))
    rwa [← Real.rpow_natCast v r, ← Real.rpow_mul hvpos.le,
      show (↑r:ℝ) * (1 / (↑r:ℝ)) = 1 by rw [mul_one_div, div_self hrne], Real.rpow_one] at hpow
  have hspow : 0 < s ^ (1 / (↑r:ℝ)) := Real.rpow_pos_of_pos hspos _
  have hsv1 : s / v ≤ s / s ^ (1 / (↑r:ℝ)) := by
    rw [le_div_iff₀ hspow, div_mul_eq_mul_div, div_le_iff₀ hvpos]
    exact mul_le_mul_of_nonneg_left hu (le_of_lt hspos)
  have hexp : (1:ℝ) - 1 / (↑r:ℝ) = ((↑r:ℝ) - 1) / (↑r:ℝ) := by rw [sub_div, div_self hrne]
  have hsub : s / s ^ (1 / (↑r:ℝ)) = s ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) := by
    have h1 : s / s ^ (1 / (↑r:ℝ)) = s ^ ((1:ℝ) - 1 / (↑r:ℝ)) := by
      rw [Real.rpow_sub hspos, Real.rpow_one]
    rw [h1, hexp]
  have hsv : s / v ≤ s ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) := le_trans hsv1 (le_of_eq hsub)
  have hA : s ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) ≤ K := by
    have hstep : s ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) ≤ (K ^ ((↑r:ℝ) / ((↑r:ℝ) - 1))) ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hspos) hS2 hexp_nonneg
    have hKm : (K ^ ((↑r:ℝ) / ((↑r:ℝ) - 1))) ^ (((↑r:ℝ) - 1) / (↑r:ℝ)) = K := by
      rw [← Real.rpow_mul hK0]
      rw [show ((↑r:ℝ) / ((↑r:ℝ) - 1)) * (((↑r:ℝ) - 1) / (↑r:ℝ)) = 1 by field_simp]
      rw [Real.rpow_one]
    rwa [hKm] at hstep
  have hsv_r : d ≤ (↑r:ℝ) * (s / v) := by
    rw [← mul_div_assoc]
    exact hminbound
  have hdK : d ≤ (↑r:ℝ) * K :=
    le_trans hsv_r (mul_le_mul_of_nonneg_left (le_trans hsv hA) (le_of_lt hrpos))
  have hRK : (↑r:ℝ) * K = √(p * ((1:ℝ) - p)) * Real.log (↑n.sqrt) / (64:ℝ) := by
    rw [hK]
    field_simp
  calc d ≤ (↑r:ℝ) * K := hdK
    _ = √(p * ((1:ℝ) - p)) * Real.log (↑n.sqrt) / (64:ℝ) := hRK

lemma ProofSteps.p69e2f462_prob (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2) (u : Fin n) (huV : u ∈ S.biUnion (fun e => e.1)) (hv : (((S.biUnion (fun e => e.1)).card : Nat) : Real) ≤ (r : Real) * (S.card : Real)) (hm2 : 2 ≤ Nat.sqrt n) (hmn : Nat.sqrt n ≤ n) : ((Nat.sqrt n : Nat) : Real) / (2 * (n : Real)) ≤ OAI.Problem313.blockProbability (Finset.univ : Finset (Fin n)) (Nat.sqrt n) (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u}) := by
  classical
  let Lv : ℝ := (√(p * (1 - p)) * Real.log ((n.sqrt : ℕ) : ℝ) / (64 * (r : ℝ))) ^ ((r : ℝ) / ((r : ℝ) - 1))
  have hVU : S.biUnion (fun e => e.1) ⊆ (Finset.univ : Finset (Fin n)) := fun x _ => Finset.mem_univ x
  have hVL : ((S.biUnion (fun e => e.1)).card : ℝ) ≤ (r : ℝ) * Lv := by
    have h1 : ((S.biUnion (fun e => e.1)).card : ℝ) ≤ (r : ℝ) * (S.card : ℝ) := hv
    have h2 : (r : ℝ) * (S.card : ℝ) ≤ (r : ℝ) * Lv := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hS2
    exact le_trans h1 h2
  have hD : 0 < (n : ℝ) - 1 := by
    have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_trans hm2 hmn)
    linarith
  have hBnn : 0 ≤ ((n.sqrt : ℕ) : ℝ) - 1 := by
    have h2 : (2:ℝ) ≤ ((n.sqrt:ℕ):ℝ) := by exact_mod_cast hm2
    linarith
  have hkey : ((S.biUnion (fun e => e.1)).card : ℝ) - 1 ≤ (r : ℝ) * Lv := by linarith [hVL]
  have hcapL : (r : ℝ) * Lv * (((n.sqrt : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1/2 := hcap
  have hrl : (r : ℝ) * Lv * (((n.sqrt : ℕ) : ℝ) - 1) ≤ (1/2) * ((n : ℝ) - 1) := (div_le_iff₀ hD).mp hcapL
  have hstep : (((S.biUnion (fun e => e.1)).card : ℝ) - 1) * (((n.sqrt : ℕ) : ℝ) - 1) ≤ (1/2) * ((n : ℝ) - 1) := by
    have hAB : (((S.biUnion (fun e => e.1)).card : ℝ) - 1) * (((n.sqrt : ℕ) : ℝ) - 1) ≤ (r : ℝ) * Lv * (((n.sqrt : ℕ) : ℝ) - 1) := mul_le_mul_of_nonneg_right hkey hBnn
    linarith [hAB, hrl]
  have hcollision : (((S.biUnion (fun e => e.1)).card : ℝ) - 1) * (((n.sqrt : ℕ) : ℝ) - 1) / (((Finset.univ : Finset (Fin n)).card : ℝ) - 1) ≤ 1/2 := by
    rw [show ((Finset.univ : Finset (Fin n)).card : ℝ) = (n:ℝ) by simp]
    rw [div_le_iff₀ hD]
    exact hstep
  have key := OAI.Problem313.blockProbability_singleton_inter_ge_half (Finset.univ : Finset (Fin n)) (S.biUnion (fun e => e.1)) hVU huV hm2 (by simpa using hmn) hcollision
  simpa using key

lemma ProofSteps.p69e2f462_count (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (u : Fin n) (huV : u ∈ S.biUnion (fun e => e.1)) (hd1 : 1 ≤ (S.filter (fun e => u ∈ e.1)).card) (hdk : ((S.filter (fun e => u ∈ e.1)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64) (hprob : ((Nat.sqrt n : Nat) : Real) / (2 * (n : Real)) ≤ OAI.Problem313.blockProbability (Finset.univ : Finset (Fin n)) (Nat.sqrt n) (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u})) : (((Nat.sqrt n : Nat) : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ ∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0 := by
  set V := S.biUnion (fun e => e.1)
  set m := Nat.sqrt n
  set V := S.biUnion (fun e => e.1)
  set m := Nat.sqrt n
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard m).card = n.choose m := by
    rw [Finset.card_powersetCard]
    simp
  rw [OAI.Problem313.blockProbability_eq, hcard] at hprob
  have hmul : (↑(Nat.sqrt n) : ℝ) / ((2 : ℝ) * ↑n) * ↑(n.choose (Nat.sqrt n)) ≤ ↑(((Finset.univ : Finset (Fin n)).powersetCard (Nat.sqrt n)).filter (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u})).card := by
    have hd : (0 : ℝ) < ↑(n.choose (Nat.sqrt n)) := by
      exact_mod_cast Nat.choose_pos (Nat.sqrt_le_self n)
    calc (↑(Nat.sqrt n) : ℝ) / ((2 : ℝ) * ↑n) * ↑(n.choose (Nat.sqrt n))
        ≤ (↑(((Finset.univ : Finset (Fin n)).powersetCard (Nat.sqrt n)).filter (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u})).card / ↑(n.choose (Nat.sqrt n))) * ↑(n.choose (Nat.sqrt n)) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hd)
          exact hprob
      _ = ↑(((Finset.univ : Finset (Fin n)).powersetCard (Nat.sqrt n)).filter (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u})).card := by
          rw [div_mul_cancel₀ _ (ne_of_gt hd)]
  classical
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard (Nat.sqrt n)).card = n.choose (Nat.sqrt n) := by
    rw [Finset.card_powersetCard]
    simp
  classical
  set s : Finset (Finset (Fin n)) := (Finset.powersetCard (Nat.sqrt n) Finset.univ).filter (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u}) with hs
  have hmul' : (↑(Nat.sqrt n) : ℝ) / ((2 : ℝ) * ↑n) * ↑(n.choose (Nat.sqrt n)) ≤ ↑s.card := by
    rw [hs]
    exact hmul
  have hsub : ∀ B ∈ s, B.card = Nat.sqrt n := by
    intro B hB
    rw [hs] at hB
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have hP : ∀ B ∈ s, 1 ≤ (S.filter (fun e => (e.1 ∩ B).Nonempty)).card ∧ ((S.filter (fun e => (e.1 ∩ B).Nonempty)).card : ℝ) ≤ √(p * ((1:ℝ) - p)) * Real.log (↑(Nat.sqrt n)) / 64 := by
    intro B hB
    rw [hs] at hB
    obtain ⟨hBcard, hBV⟩ := Finset.mem_filter.mp hB
    have huB : u ∈ B := by
      have hmem : u ∈ B ∩ (S.biUnion (fun e => e.1)) := by rw [hBV]; simp
      exact (Finset.mem_inter.mp hmem).1
    have hiff : ∀ e ∈ S, (e.1 ∩ B).Nonempty ↔ u ∈ e.1 := by
      intro e he
      constructor
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        obtain ⟨hxe, hxB⟩ := hx
        have hxV : x ∈ S.biUnion (fun e => e.1) := Finset.subset_biUnion_of_mem (fun e => e.1) he hxe
        have hxs : x ∈ ({u} : Finset (Fin n)) := by
          rw [← hBV]
          exact Finset.mem_inter.mpr ⟨hxB, hxV⟩
        rw [Finset.mem_singleton] at hxs
        simpa [hxs] using hxe
      · intro hue
        exact ⟨u, Finset.mem_inter.mpr ⟨hue, huB⟩⟩
    have hfilt : S.filter (fun e => (e.1 ∩ B).Nonempty) = S.filter (fun e => u ∈ e.1) :=
      Finset.filter_congr (fun e he => hiff e he)
    rw [hfilt]
    exact ⟨hd1, hdk⟩
  have hcount_eq : s.card = (Finset.univ.filter (fun B : {B : Finset (Fin n) // B.card = Nat.sqrt n} => B.1 ∈ s)).card := by
    apply Finset.card_bij (fun (B : Finset (Fin n)) (hB : B ∈ s) => (⟨B, hsub B hB⟩ : {B : Finset (Fin n) // B.card = Nat.sqrt n}))
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hB
    · intro B1 hB1 B2 hB2 heq
      exact congrArg Subtype.val heq
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact ⟨B.1, hB, Subtype.ext rfl⟩
  have hcount : (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, (if B.1 ∈ s then (1:ℝ) else 0)) = ↑s.card := by
    rw [Finset.sum_boole]
    rw [← hcount_eq]
  have hPgoal : ∀ B : {B : Finset (Fin n) // B.card = Nat.sqrt n},
      (if B.1 ∈ s then (1:ℝ) else 0) ≤ (if (1 ≤ (S.filter (fun e => (e.1 ∩ B.1).Nonempty)).card ∧ ((S.filter (fun e => (e.1 ∩ B.1).Nonempty)).card : ℝ) ≤ √(p * ((1:ℝ) - p)) * Real.log (↑(Nat.sqrt n)) / 64) then (1:ℝ) else 0) := by
    intro B
    by_cases hB : B.1 ∈ s
    · have hp := hP B.1 hB
      simp [hB, hp]
    · rw [if_neg hB]
      split <;> norm_num
  have hsum_le : (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, (if B.1 ∈ s then (1:ℝ) else 0)) ≤
      (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, (if (1 ≤ (S.filter (fun e => (e.1 ∩ B.1).Nonempty)).card ∧ ((S.filter (fun e => (e.1 ∩ B.1).Nonempty)).card : ℝ) ≤ √(p * ((1:ℝ) - p)) * Real.log (↑(Nat.sqrt n)) / 64) then (1:ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro B _
    exact hPgoal B
  exact le_trans hmul' (hcount.symm.trans_le hsum_le)

lemma ProofSteps.lc_cm_capture (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2) : ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), 2 ≤ Nat.sqrt n ∧ 2 ≤ n ∧ Nat.sqrt n ≤ n ∧ (0 : Real) < (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)));
    let __assembly_child1 : Prop := (∀ (r : Nat) (n : Nat) (S : Finset (OpenAIMath186Extension.Edge n r)), (((S.biUnion (fun e => e.1)).card : Nat) : Real) ≤ (r : Real) * (S.card : Real));
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hm2 : 2 ≤ Nat.sqrt n), ∃ u ∈ S.biUnion (fun e => e.1), 1 ≤ (S.filter (fun e => u ∈ e.1)).card ∧ ((S.filter (fun e => u ∈ e.1)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64);
    let __assembly_child3 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2) (u : Fin n) (huV : u ∈ S.biUnion (fun e => e.1)) (hv : (((S.biUnion (fun e => e.1)).card : Nat) : Real) ≤ (r : Real) * (S.card : Real)) (hm2 : 2 ≤ Nat.sqrt n) (hmn : Nat.sqrt n ≤ n), ((Nat.sqrt n : Nat) : Real) / (2 * (n : Real)) ≤ OAI.Problem313.blockProbability (Finset.univ : Finset (Fin n)) (Nat.sqrt n) (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u}));
    let __assembly_child4 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (u : Fin n) (huV : u ∈ S.biUnion (fun e => e.1)) (hd1 : 1 ≤ (S.filter (fun e => u ∈ e.1)).card) (hdk : ((S.filter (fun e => u ∈ e.1)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64) (hprob : ((Nat.sqrt n : Nat) : Real) / (2 * (n : Real)) ≤ OAI.Problem313.blockProbability (Finset.univ : Finset (Fin n)) (Nat.sqrt n) (fun B => B ∩ (S.biUnion (fun e => e.1)) = {u})), (((Nat.sqrt n : Nat) : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ ∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0);
    ∀ (h_setup : __assembly_child0),
    ∀ (h_vbound : __assembly_child1),
    ∀ (h_deg : __assembly_child2),
    ∀ (h_prob : __assembly_child3),
    ∀ (h_count : __assembly_child4),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro __assembly_child3
      intro __assembly_child4
      intro h_setup h_vbound h_deg h_prob h_count
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2 __assembly_child3 __assembly_child4
      exact (by
        intro r hr n p hp hp1 S hS1 hS2 hcap
        obtain ⟨hm2, hn2, hmn, hLpos⟩ := h_setup r hr n p hp hp1 S hS1 hS2
        obtain ⟨u, huV, hd1, hdk⟩ := h_deg r hr n p hp hp1 S hS1 hS2 hm2
        exact h_count r hr n p hp hp1 S u huV hd1 hdk (h_prob r hr n p hp hp1 S hS1 hS2 hcap u huV (h_vbound r n S) hm2 hmn)
      )) (@ProofSteps.p69e2f462_setup) (@ProofSteps.p69e2f462_vbound) (@ProofSteps.p69e2f462_deg) (@ProofSteps.p69e2f462_prob) (@ProofSteps.p69e2f462_count)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.pb55f41af_rep (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) : (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0) = (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_filter]
  · rw [Finset.sum_filter]

lemma ProofSteps.pb55f41af_mass (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = (∑ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), OAI.Problem313.BiasedFourier.weight p y * (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0)) := by
  classical
  rw [Finset.sum_filter]
  simp only [Finset.one_le_card]
  rw [OAI.Problem313.BiasedFourier.restriction_low_degree_mass_subtype (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty) hp hp1 (fun x => OAI.Problem313.boolReal (f x)) (Real.sqrt (p * (1 - p)) * Real.log ((n.sqrt : ℕ) : ℝ) / 64)]
  rfl

lemma ProofSteps.pb55f41af_perY_lowdeg (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) :
  ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool),
  (∀ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty},
    OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real))
  → (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0)
    ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i) := by
  intro y horbit
  have hm : (1:ℝ) ≤ (n.sqrt:ℝ) := by
    have h : (1:ℕ) ≤ n.sqrt := by omega
    exact_mod_cast h
  have key := OAI.Problem313.BiasedFourier.low_degree_estimate (p := p) hp hp1
    (fun x => f (OAI.Problem313.RestrictionInfluence.join (ι := OpenAIMath186Extension.Edge n r) (fun e => (e.1 ∩ B.1).Nonempty) x y))
    (n.sqrt:ℝ) hm horbit
  have hexp : (-(1/4:ℝ)) = (-1:ℝ)/4 := by norm_num
  rw [hexp]
  simpa only [Function.comp_def, OAI.Problem313.restrictionInfluence_eq_reindexInfluence] using key

lemma ProofSteps.pb55f41af_orb_fam (r : Nat) (hr : 3 ≤ r) (n : Nat) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) :
  ∀ (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
    ∃ S : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty},
      ((Nat.sqrt n : Nat) : Real) ≤ (S.card : Real) ∧
        ∀ j ∈ S, ∃ τ : Equiv.Perm (Fin n),
          (∀ u : Fin n, u ∉ (B.1) → τ u = u) ∧
            OpenAIMath186Extension.permEdge τ i.1 = j.1 := by
  intro i
  have hAle : (i.1.1 ∩ B.1 : Finset (Fin n)).card ≤ r := by
    have h : (i.1.1 ∩ B.1 : Finset (Fin n)).card ≤ (i.1.1 : Finset (Fin n)).card :=
      Finset.card_le_card (by intro x hx; exact (Finset.mem_inter.mp hx).1)
    have hi : (i.1.1 : Finset (Fin n)).card = r := i.1.2
    omega
  have hltm : r < Nat.sqrt n := by omega
  have hBcard : (B.1 : Finset (Fin n)).card = Nat.sqrt n := B.2
  have hAcard_lt : (i.1.1 ∩ B.1 : Finset (Fin n)).card < (B.1 : Finset (Fin n)).card := by
    rw [hBcard]; omega
  obtain ⟨a0, ha0⟩ := i.2
  have ha0i : a0 ∈ (i.1.1 : Finset (Fin n)) := (Finset.mem_inter.mp ha0).1
  have ha0B : a0 ∈ (B.1 : Finset (Fin n)) := (Finset.mem_inter.mp ha0).2
  have hw_ex : ∃ w ∈ (B.1 : Finset (Fin n)), w ∉ (i.1.1 ∩ B.1 : Finset (Fin n)) := by
    by_contra h; push_neg at h
    have hle := Finset.card_le_card h
    omega
  obtain ⟨w, hwB, hwA⟩ := hw_ex
  have hwi : w ∉ (i.1.1 : Finset (Fin n)) := fun h => hwA (Finset.mem_inter.mpr ⟨h, hwB⟩)
  have testsymm : ∀ (x y : Fin n), (Equiv.swap x y).symm = Equiv.swap x y := by
    intro x y; exact Equiv.symm_swap x y
  have testrefl : (Equiv.refl (Fin n)).symm a0 = a0 := by simp
  have mem_permEdge : ∀ (π : Equiv.Perm (Fin n)) (e : OpenAIMath186Extension.Edge n r) (x : Fin n),
      (x ∈ (OpenAIMath186Extension.permEdge π e).1) ↔ π.symm x ∈ e.1 := by
    intro π e x
    simp only [OpenAIMath186Extension.permEdge]
    exact Finset.mem_map_equiv
  have swap_fix : ∀ (u v : Fin n), u ∈ (B.1 : Finset (Fin n)) → v ∈ (B.1 : Finset (Fin n)) →
      ∀ x : Fin n, x ∉ (B.1 : Finset (Fin n)) → Equiv.swap u v x = x := by
    intro u v hu hv x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hu)) (fun h => hx (h ▸ hv))
  let tau : Fin n → Equiv.Perm (Fin n) := fun b =>
    if b = a0 then (Equiv.refl (Fin n))
    else if b ∈ (i.1.1 : Finset (Fin n)) then Equiv.swap b w
    else Equiv.swap a0 b
  have tau_fix : ∀ b, b ∈ (B.1 : Finset (Fin n)) → ∀ u : Fin n, u ∉ (B.1 : Finset (Fin n)) → tau b u = u := by
    intro b hb u hu
    by_cases hba : b = a0
    · rw [show tau b = Equiv.refl (Fin n) from by simp [tau, hba]]
      rfl
    · by_cases hbA : b ∈ (i.1.1 : Finset (Fin n))
      · rw [show tau b = Equiv.swap b w from by simp [tau, hba, hbA]]
        exact swap_fix b w hb hwB u hu
      · rw [show tau b = Equiv.swap a0 b from by simp [tau, hba, hbA]]
        exact swap_fix a0 b ha0B hb u hu
  have meetProof : ∀ b, b ∈ (B.1 : Finset (Fin n)) →
      ((OpenAIMath186Extension.permEdge (tau b) i.1).1 ∩ B.1).Nonempty := by
    intro b hb
    by_cases hba : b = a0
    · refine ⟨a0, ?_⟩
      rw [Finset.mem_inter]
      refine ⟨(mem_permEdge (tau b) i.1 a0).mpr ?_, ha0B⟩
      rw [show tau b = (Equiv.refl (Fin n)) from by simp [tau, hba]]
      simpa using ha0i
    · by_cases hbA : b ∈ (i.1.1 : Finset (Fin n))
      · refine ⟨w, ?_⟩
        rw [Finset.mem_inter]
        refine ⟨(mem_permEdge (tau b) i.1 w).mpr ?_, hwB⟩
        rw [show tau b = Equiv.swap b w from by simp [tau, hba, hbA]]
        rw [Equiv.symm_swap b w, Equiv.swap_apply_right]
        exact hbA
      · refine ⟨b, ?_⟩
        rw [Finset.mem_inter]
        refine ⟨(mem_permEdge (tau b) i.1 b).mpr ?_, hb⟩
        rw [show tau b = Equiv.swap a0 b from by simp [tau, hba, hbA]]
        rw [Equiv.symm_swap a0 b, Equiv.swap_apply_right]
        exact ha0i
  let eFun : Fin n → {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ B.1).Nonempty} := fun b =>
    if hb : b ∈ (B.1 : Finset (Fin n)) then ⟨OpenAIMath186Extension.permEdge (tau b) i.1, meetProof b hb⟩
    else ⟨OpenAIMath186Extension.permEdge (Equiv.refl (Fin n)) i.1,
      ⟨a0, by rw [Finset.mem_inter]; exact ⟨(mem_permEdge (Equiv.refl (Fin n)) i.1 a0).mpr (by simpa using ha0i), ha0B⟩⟩⟩
  refine ⟨(B.1 : Finset (Fin n)).image eFun, ?_, ?_⟩
  case refine_2 =>
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨b, hb, hbj⟩ := hj
    subst hbj
    refine ⟨tau b, tau_fix b hb, ?_⟩
    show OpenAIMath186Extension.permEdge (tau b) i.1 = (eFun b).1
    simp only [eFun, dif_pos hb]
  have memPhi : ∀ b (hb : b ∈ (B.1 : Finset (Fin n))) (x : Fin n),
      (x ∈ (eFun b).1.1 ↔ (tau b).symm x ∈ (i.1.1 : Finset (Fin n))) := by
    intro b hb x
    have h1 : (eFun b).1.1 = (OpenAIMath186Extension.permEdge (tau b) i.1).1 := by
      simp only [eFun, dif_pos hb]
    rw [h1]
    exact mem_permEdge (tau b) i.1 x
  have hbw : ∀ b, b ∈ (i.1.1 : Finset (Fin n)) → b ≠ w := by
    intro b hbin h; exact hwi (h ▸ hbin)
  have factA' : ∀ b (hb : b ∈ (B.1 : Finset (Fin n))), b = a0 → ∀ x,
      (x ∈ (eFun b).1.1 ↔ x ∈ (i.1.1 : Finset (Fin n))) := by
    intro b hb hba x
    have htau : tau b = Equiv.refl (Fin n) := by simp [tau, hba]
    rw [memPhi b hb x, htau]
    simp
  have factB' : ∀ b (hb : b ∈ (B.1 : Finset (Fin n))), b ≠ a0 → b ∈ (i.1.1 : Finset (Fin n)) → ∀ x,
      (x ∈ (eFun b).1.1 ↔ (x ∈ (i.1.1 : Finset (Fin n)) ∧ x ≠ b) ∨ x = w) := by
    intro b hb hba hbA x
    have htau : tau b = Equiv.swap b w := by simp [tau, hba, hbA]
    have hsymm : (tau b).symm = Equiv.swap b w := by rw [htau]; exact Equiv.symm_swap b w
    rw [memPhi b hb x, hsymm]
    by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_left b w]
      constructor
      · intro h; exact absurd h hwi
      · intro h; rcases h with ⟨_, h2⟩ | h2
        · exact absurd rfl h2
        · exact absurd h2 (hbw b hbA)
    · by_cases hxw : x = w
      · rw [hxw, Equiv.swap_apply_right b w]
        constructor
        · intro h; exact Or.inr rfl
        · intro h; exact hbA
      · rw [show Equiv.swap b w x = x from by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact hxb
          · exact hxw]
        constructor
        · intro h; exact Or.inl ⟨h, hxb⟩
        · intro h; rcases h with ⟨h1, _⟩ | h2
          · exact h1
          · exact absurd h2 hxw
  have factC' : ∀ b (hb : b ∈ (B.1 : Finset (Fin n))), b ≠ a0 → b ∉ (i.1.1 : Finset (Fin n)) → ∀ x,
      (x ∈ (eFun b).1.1 ↔ (x ∈ (i.1.1 : Finset (Fin n)) ∧ x ≠ a0) ∨ x = b) := by
    intro b hb hba hbA x
    have htau : tau b = Equiv.swap a0 b := by simp [tau, hba, hbA]
    have hsymm : (tau b).symm = Equiv.swap a0 b := by rw [htau]; exact Equiv.symm_swap a0 b
    rw [memPhi b hb x, hsymm]
    by_cases hxa : x = a0
    · rw [hxa, Equiv.swap_apply_left a0 b]
      constructor
      · intro h; exact absurd h hbA
      · intro h; rcases h with ⟨_, h2⟩ | h2
        · exact absurd rfl h2
        · exact absurd h2.symm hba
    · by_cases hxb : x = b
      · rw [hxb, Equiv.swap_apply_right a0 b]
        constructor
        · intro h; exact Or.inr rfl
        · intro h; exact ha0i
      · rw [show Equiv.swap a0 b x = x from by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact hxa
          · exact hxb]
        constructor
        · intro h; exact Or.inl ⟨h, hxa⟩
        · intro h; rcases h with ⟨h1, _⟩ | h2
          · exact h1
          · exact absurd h2 hxb
  have hinj : Set.InjOn eFun ((B.1 : Finset (Fin n)) : Set (Fin n)) := by
    intro b1 hb1 b2 hb2 heq
    by_cases h1a : b1 = a0
    · by_cases h2a : b2 = a0
      · exact h1a.trans h2a.symm
      · by_cases h2i : b2 ∈ (i.1.1 : Finset (Fin n))
        · have hw2 : w ∈ (eFun b2).1.1 := (factB' b2 hb2 h2a h2i w).mpr (Or.inr rfl)
          have hw1 : w ∉ (eFun b1).1.1 := fun h => hwi ((factA' b1 hb1 h1a w).mp h)
          exact absurd (heq.symm ▸ hw2) hw1
        · have ha02 : a0 ∉ (eFun b2).1.1 := by
            intro h
            rcases (factC' b2 hb2 h2a h2i a0).mp h with ⟨_, h2⟩ | h2
            · exact h2 rfl
            · exact h2a h2.symm
          exact absurd (heq ▸ ((factA' b1 hb1 h1a a0).mpr ha0i)) ha02
    · by_cases h1i : b1 ∈ (i.1.1 : Finset (Fin n))
      · by_cases h2a : b2 = a0
        · have hw1 : w ∈ (eFun b1).1.1 := (factB' b1 hb1 h1a h1i w).mpr (Or.inr rfl)
          have hw2 : w ∉ (eFun b2).1.1 := fun h => hwi ((factA' b2 hb2 h2a w).mp h)
          exact absurd (heq ▸ hw1) hw2
        · by_cases h2i : b2 ∈ (i.1.1 : Finset (Fin n))
          · by_cases h12 : b1 = b2
            · exact h12
            · have hb1in2 : b1 ∈ (eFun b2).1.1 :=
                (factB' b2 hb2 h2a h2i b1).mpr (Or.inl ⟨h1i, h12⟩)
              have hb1not1 : b1 ∉ (eFun b1).1.1 := by
                intro h
                rcases (factB' b1 hb1 h1a h1i b1).mp h with ⟨_, h2⟩ | h2
                · exact h2 rfl
                · exact hbw b1 h1i h2
              exact absurd (heq.symm ▸ hb1in2) hb1not1
          · have ha01 : a0 ∈ (eFun b1).1.1 :=
              (factB' b1 hb1 h1a h1i a0).mpr (Or.inl ⟨ha0i, fun h => h1a h.symm⟩)
            have ha02 : a0 ∉ (eFun b2).1.1 := by
              intro h
              rcases (factC' b2 hb2 h2a h2i a0).mp h with ⟨_, h2⟩ | h2
              · exact h2 rfl
              · exact h2a h2.symm
            exact absurd (heq ▸ ha01) ha02
      · by_cases h2a : b2 = a0
        · have ha01 : a0 ∉ (eFun b1).1.1 := by
            intro h
            rcases (factC' b1 hb1 h1a h1i a0).mp h with ⟨_, h2⟩ | h2
            · exact h2 rfl
            · exact h1a h2.symm
          exact absurd (heq.symm ▸ ((factA' b2 hb2 h2a a0).mpr ha0i)) ha01
        · by_cases h2i : b2 ∈ (i.1.1 : Finset (Fin n))
          · have ha02 : a0 ∈ (eFun b2).1.1 :=
              (factB' b2 hb2 h2a h2i a0).mpr (Or.inl ⟨ha0i, fun h => h2a h.symm⟩)
            have ha01 : a0 ∉ (eFun b1).1.1 := by
              intro h
              rcases (factC' b1 hb1 h1a h1i a0).mp h with ⟨_, h2⟩ | h2
              · exact h2 rfl
              · exact h1a h2.symm
            exact absurd (heq.symm ▸ ha02) ha01
          · by_cases h12 : b1 = b2
            · exact h12
            · have hb1in1 : b1 ∈ (eFun b1).1.1 :=
                (factC' b1 hb1 h1a h1i b1).mpr (Or.inr rfl)
              have hb1not2 : b1 ∉ (eFun b2).1.1 := by
                intro h
                rcases (factC' b2 hb2 h2a h2i b1).mp h with ⟨h2, _⟩ | h2
                · exact h1i h2
                · exact h12 h2
              exact absurd (heq ▸ hb1in1) hb1not2
  have hcard : (Finset.image eFun (B.1 : Finset (Fin n))).card = (B.1 : Finset (Fin n)).card :=
    Finset.card_image_of_injOn hinj
  rw [hcard, hBcard]

lemma ProofSteps.pb55f41af_orb_infl (r : Nat) (n : Nat) (p : Real)
  (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f)
  (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) :
  ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool)
    (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty})
    (τ : Equiv.Perm (Fin n)),
    (∀ u : Fin n, u ∉ (B.1) → τ u = u) →
      ∀ (hP : ((OpenAIMath186Extension.permEdge τ i.1).1 ∩ (B.1)).Nonempty),
        OAI.Problem313.Reindex.influence p
            (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))
            ⟨OpenAIMath186Extension.permEdge τ i.1, hP⟩
          = OAI.Problem313.Reindex.influence p
            (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i := by
  intro y i τ hτ hP
  classical
  have hBgen : ∀ (π : Equiv.Perm (Fin n)), (∀ u : Fin n, u ∉ B.1 → π u = u) →
      ∀ v : Fin n, v ∈ B.1 → π v ∈ B.1 := by
    intro π hπ v hv
    by_contra h
    have h1 : π (π v) = π v := hπ (π v) h
    have h4 : π.symm (π (π v)) = π.symm (π v) := congrArg π.symm h1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h4
    exact h (h4.symm ▸ hv)
  have hB : ∀ v : Fin n, v ∈ B.1 → τ v ∈ B.1 := hBgen τ hτ
  have hτ' : ∀ u : Fin n, u ∉ B.1 → τ.symm u = u := by
    intro u hu
    have h1 : τ (τ.symm u) = u := Equiv.apply_symm_apply τ u
    have h2 : τ (τ.symm u) = τ.symm u := by
      refine hτ (τ.symm u) ?_
      intro hmem
      have h3 : τ (τ.symm u) ∈ B.1 := hB (τ.symm u) hmem
      rw [h1] at h3
      exact hu h3
    rw [h1] at h2
    exact h2.symm
  have hB' : ∀ v : Fin n, v ∈ B.1 → τ.symm v ∈ B.1 := hBgen τ.symm hτ'
  have hPτ : ∀ e : OpenAIMath186Extension.Edge n r,
      (e.1 ∩ B.1).Nonempty → ((OpenAIMath186Extension.permEdge τ e).1 ∩ B.1).Nonempty := by
    intro e he
    obtain ⟨v, hv⟩ := he
    rw [Finset.mem_inter] at hv
    refine ⟨τ v, ?_⟩
    rw [Finset.mem_inter]
    refine ⟨?_, hB v hv.2⟩
    show τ v ∈ Finset.map (Equiv.toEmbedding τ) e.1
    exact Finset.mem_map.mpr ⟨v, hv.1, rfl⟩
  have hPτs : ∀ e : OpenAIMath186Extension.Edge n r,
      (e.1 ∩ B.1).Nonempty → ((OpenAIMath186Extension.permEdge τ.symm e).1 ∩ B.1).Nonempty := by
    intro e he
    obtain ⟨v, hv⟩ := he
    rw [Finset.mem_inter] at hv
    refine ⟨τ.symm v, ?_⟩
    rw [Finset.mem_inter]
    refine ⟨?_, hB' v hv.2⟩
    show τ.symm v ∈ Finset.map (Equiv.toEmbedding τ.symm) e.1
    exact Finset.mem_map.mpr ⟨v, hv.1, rfl⟩
  have hPe_cancel : ∀ (π : Equiv.Perm (Fin n)) (e : OpenAIMath186Extension.Edge n r),
      OpenAIMath186Extension.permEdge π.symm (OpenAIMath186Extension.permEdge π e) = e := by
    intro π e
    apply Subtype.ext
    show Finset.map (Equiv.toEmbedding π.symm) (Finset.map (Equiv.toEmbedding π) e.1) = e.1
    ext v
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, ha⟩
      have hbv : b = v := by simpa using ha
      rw [hbv] at hb
      exact hb
    · intro hv
      exact ⟨π v, ⟨v, hv, rfl⟩, by simp⟩
  have hPτneg : ∀ e : OpenAIMath186Extension.Edge n r,
      ¬ (e.1 ∩ B.1).Nonempty → ¬ ((OpenAIMath186Extension.permEdge τ.symm e).1 ∩ B.1).Nonempty := by
    intro e he h2
    have hpc : OpenAIMath186Extension.permEdge τ (OpenAIMath186Extension.permEdge τ.symm e) = e := by
      simpa using hPe_cancel τ.symm e
    exact he (hpc ▸ hPτ (OpenAIMath186Extension.permEdge τ.symm e) h2)
  have hfix : ∀ e : OpenAIMath186Extension.Edge n r,
      ¬ (e.1 ∩ B.1).Nonempty → OpenAIMath186Extension.permEdge τ.symm e = e := by
    intro e he
    apply Subtype.ext
    show Finset.map (Equiv.toEmbedding τ.symm) e.1 = e.1
    ext v
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have hwB : w ∉ B.1 := fun h => he ⟨w, Finset.mem_inter.mpr ⟨hw, h⟩⟩
      have hwv' : τ.symm w = v := by simpa using hwv
      rw [← hwv', hτ' w hwB]
      exact hw
    · intro hv
      have hvB : v ∉ B.1 := fun h => he ⟨v, Finset.mem_inter.mpr ⟨hv, h⟩⟩
      exact ⟨v, hv, by simpa using hτ' v hvB⟩
  let σ : Equiv.Perm {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ B.1).Nonempty} :=
    { toFun := fun a => ⟨OpenAIMath186Extension.permEdge τ a.1, hPτ a.1 a.2⟩
      invFun := fun a => ⟨OpenAIMath186Extension.permEdge τ.symm a.1, hPτs a.1 a.2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact hPe_cancel τ a.1
      right_inv := by
        intro a
        apply Subtype.ext
        exact hPe_cancel τ.symm a.1 }
  let F : ({e : OpenAIMath186Extension.Edge n r // (e.1 ∩ B.1).Nonempty} → Bool) → Bool :=
    fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty) x y)
  have hjoin : ∀ x : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ B.1).Nonempty} → Bool,
      OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty)
          (OAI.Problem313.Reindex.config σ x) y
        = OpenAIMath186Extension.permuteConfig τ
            (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty) x y) := by
    intro x
    funext e
    simp only [OpenAIMath186Extension.permuteConfig, OAI.Problem313.RestrictionInfluence.join]
    by_cases h : (e.1 ∩ B.1).Nonempty
    · have h2 : ((OpenAIMath186Extension.permEdge τ.symm e).1 ∩ B.1).Nonempty := hPτs e h
      rw [dif_pos h, dif_pos h2]
      simp only [OAI.Problem313.Reindex.config]
      exact congrArg x (Subtype.ext rfl)
    · have h2 : ¬ ((OpenAIMath186Extension.permEdge τ.symm e).1 ∩ B.1).Nonempty := hPτneg e h
      rw [dif_neg h, dif_neg h2]
      exact congrArg y (Subtype.ext (hfix e h).symm)
  have hfg : ∀ x : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ B.1).Nonempty} → Bool,
      F (OAI.Problem313.Reindex.config σ x) = F x := by
    intro x
    change f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty)
        (OAI.Problem313.Reindex.config σ x) y)
      = f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ B.1).Nonempty) x y)
    rw [hjoin x]
    exact hf τ _
  have hmain := OAI.Problem313.Reindex.influence_config σ p F F hfg i
  have hσi : σ i = ⟨OpenAIMath186Extension.permEdge τ i.1, hP⟩ := Subtype.ext rfl
  rw [hσi] at hmain
  exact hmain

lemma ProofSteps.pb55f41af_perY_orbit (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) :
  ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool) (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
    OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i
    ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool) (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
      OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i
      ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool) (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
        OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i
        ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
        ∃ S : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty},
          ((Nat.sqrt n : Nat) : Real) ≤ (S.card : Real) ∧
            ∀ j ∈ S, ∃ τ : Equiv.Perm (Fin n),
              (∀ u : Fin n, u ∉ (B.1) → τ u = u) ∧
                OpenAIMath186Extension.permEdge τ i.1 = j.1);
    let __assembly_child1 : Prop := (∀ (r : Nat) (n : Nat) (p : Real) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool)
        (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty})
        (τ : Equiv.Perm (Fin n)),
        (∀ u : Fin n, u ∉ (B.1) → τ u = u) →
          ∀ (hP : ((OpenAIMath186Extension.permEdge τ i.1).1 ∩ (B.1)).Nonempty),
            OAI.Problem313.Reindex.influence p
                (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))
                ⟨OpenAIMath186Extension.permEdge τ i.1, hP⟩
              = OAI.Problem313.Reindex.influence p
                (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i);
    ∀ (h_pb55f41af_orb_fam : __assembly_child0),
    ∀ (h_pb55f41af_orb_infl : __assembly_child1),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro h_pb55f41af_orb_fam h_pb55f41af_orb_infl
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1
      exact (by
        intro r hr n p hp hp1 f hf h1 B y i
        obtain ⟨S, hcard, horbit⟩ := h_pb55f41af_orb_fam r hr n h1 B i
        have hm : (0 : Real) < ((Nat.sqrt n : Nat) : Real) := by
          have hpos : (0 : Nat) < Nat.sqrt n := by omega
          exact_mod_cast hpos
        refine OAI.Problem313.Reindex.influence_le_total_div (le_of_lt hp) (le_of_lt hp1) (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i S hm hcard ?_
        intro j hj
        obtain ⟨τ, hτ, hτj⟩ := horbit j hj
        have hP : ((OpenAIMath186Extension.permEdge τ i.1).1 ∩ (B.1)).Nonempty := by
          rw [hτj]
          exact j.2
        have hEq := h_pb55f41af_orb_infl r n p f hf B y i τ hτ hP
        have hjj : j = ⟨OpenAIMath186Extension.permEdge τ i.1, hP⟩ := Subtype.ext hτj.symm
        rw [hjj]
        exact hEq
      )) (@ProofSteps.pb55f41af_orb_fam) (@ProofSteps.pb55f41af_orb_infl)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.pb55f41af_perY (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) : ∀ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool) (i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}),
        OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i
        ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ (y : {e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool),
      (∀ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty},
        OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i ≤ (∑ j : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.Reindex.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) j) / ((Nat.sqrt n : Nat) : Real))
      → (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0)
        ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i));
    ∀ (h_orbit_all : __assembly_child0),
    ∀ (h_lowdeg : __assembly_child1),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro h_orbit_all h_lowdeg
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1
      exact (by
        intro r hr n p hp hp1 f hf h1 B y
        exact h_lowdeg r hr n p hp hp1 f hf h1 B y (h_orbit_all r hr n p hp hp1 f hf h1 B y)
      )) (@ProofSteps.pb55f41af_perY_orbit) (@ProofSteps.pb55f41af_perY_lowdeg)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.pb55f41af_ineq (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = (∑ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), OAI.Problem313.BiasedFourier.weight p y * (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0)));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), ∀ y : ({e : OpenAIMath186Extension.Edge n r // ¬(e.1 ∩ (B.1)).Nonempty} → Bool), (∑ A : Finset {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, if A.Nonempty ∧ (A.card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y))) A) ^ 2 else 0) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p (fun x => f (OAI.Problem313.RestrictionInfluence.join (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) x y)) i));
    ∀ (h_pb55f41af_mass : __assembly_child0),
    ∀ (h_pb55f41af_perY : __assembly_child1),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro h_pb55f41af_mass h_pb55f41af_perY
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1
      exact (by
        intro r hr n p hp hp1 f hf h1 B
        classical
        have hS : (∑ i : {e : OpenAIMath186Extension.Edge n r // (e.1 ∩ (B.1)).Nonempty}, OAI.Problem313.RestrictionInfluence.influence p f ↑i) = (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e) := by
          rw [Finset.sum_subtype (p := fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) (s := (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)) (h := fun e => by simp) (f := fun e => OpenAIMath186Extension.edgeInfluence p f e)]
          apply Finset.sum_congr rfl
          intro i _
          simp only [OAI.Problem313.RestrictionInfluence.influence, OAI.Problem313.RestrictionInfluence.weight, OpenAIMath186Extension.edgeInfluence, OpenAIMath186Extension.weight]
        have hmain := OAI.Problem313.original_mass_bound_of_conditional (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty) p (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64) (((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) _ f hp.le hp1.le (h_pb55f41af_mass r hr n p hp hp1 f hf h1 B) (h_pb55f41af_perY r hr n p hp hp1 f hf h1 B)
        refine hmain.trans (le_of_eq ?_)
        rw [hS]
      )) (@ProofSteps.pb55f41af_mass) (@ProofSteps.pb55f41af_perY)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.lc_cm_block (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) : (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0) := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0)) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0));
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0) = (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e ∈ (Finset.univ : Finset (OpenAIMath186Extension.Edge n r)).filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty), OpenAIMath186Extension.edgeInfluence p f e));
    ∀ (h_pb55f41af_rep : __assembly_child0),
    ∀ (h_pb55f41af_ineq : __assembly_child1),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro h_pb55f41af_rep h_pb55f41af_ineq
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1
      exact (by
        intro r hr n p hp hp1 f hf h1 B
        obtain ⟨hrepS, hrepE⟩ := h_pb55f41af_rep r hr n p hp hp1 f hf h1 B
        rw [hrepS, hrepE]
        exact h_pb55f41af_ineq r hr n p hp hp1 f hf h1 B
      )) (@ProofSteps.pb55f41af_rep) (@ProofSteps.pb55f41af_ineq)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.lc_low_captured_mass (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}), (∑ S : Finset (OpenAIMath186Extension.Edge n r), (if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2 else 0)) ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * (∑ e : OpenAIMath186Extension.Edge n r, if (e.1 ∩ (B.1)).Nonempty then OpenAIMath186Extension.edgeInfluence p f e else 0));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (S : Finset (OpenAIMath186Extension.Edge n r)) (hS1 : 1 ≤ S.card) (hS2 : (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real) ≤ (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64 then (1 : Real) else 0));
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (e : OpenAIMath186Extension.Edge n r), (∑ B : {B : Finset (Fin n) // B.card = Nat.sqrt n}, if (e.1 ∩ (B.1)).Nonempty then (1 : Real) else 0) ≤ ((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real));
    let __assembly_child3 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), (0 ≤ ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) ∧ (0 < ((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real)) ∧ (∀ e : OpenAIMath186Extension.Edge n r, 0 ≤ OpenAIMath186Extension.edgeInfluence p f e) ∧ (((((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) * (((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real))) / (((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real)) = 2 * (r : Real) * ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))));
    ∀ (h_lc_cm_block : __assembly_child0),
    ∀ (h_lc_cm_capture : __assembly_child1),
    ∀ (h_lc_cm_incidence : __assembly_child2),
    ∀ (h_lc_cm_normalize : __assembly_child3),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro __assembly_child3
      intro h_lc_cm_block h_lc_cm_capture h_lc_cm_incidence h_lc_cm_normalize
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2 __assembly_child3
      exact (by
        intro r hr n p hp hp1 f hf h1 hcap
        obtain ⟨hmnn, hcpos, hInonneg, hcoef⟩ := h_lc_cm_normalize r hr n p hp hp1 f hf h1
        have hmain := OAI.Problem313.BlockAverage.captured_mass_le
          (fun _ : {B : Finset (Fin n) // B.card = Nat.sqrt n} => (1 : Real))
          (fun S : Finset (OpenAIMath186Extension.Edge n r) => (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2)
          (fun e : OpenAIMath186Extension.Edge n r => OpenAIMath186Extension.edgeInfluence p f e)
          (fun (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) (S : Finset (OpenAIMath186Extension.Edge n r)) => 1 ≤ (S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card ∧ ((S.filter (fun e : OpenAIMath186Extension.Edge n r => (e.1 ∩ (B.1)).Nonempty)).card : Real) ≤ Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / 64)
          (fun (B : {B : Finset (Fin n) // B.card = Nat.sqrt n}) (e : OpenAIMath186Extension.Edge n r) => (e.1 ∩ (B.1)).Nonempty)
          ((Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))))
          (((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)))
          (((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real))
          (((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real))
          (by intro b; exact zero_le_one)
          (by intro s; exact sq_nonneg _)
          hInonneg
          hmnn
          hcpos
          (by
            intro s hs
            exact h_lc_cm_capture r hr n p hp hp1 s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2 hcap)
          (fun b => h_lc_cm_block r hr n p hp hp1 f hf h1 b)
          (fun i => h_lc_cm_incidence r hr n i)
        have hfin : ((((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real))) * (((r : Real) * (Nat.sqrt n : Real) / (n : Real)) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real))) / (((Nat.sqrt n : Real) / (2 * (n : Real))) * ((Nat.choose n (Nat.sqrt n) : Nat) : Real)) * (∑ e : OpenAIMath186Extension.Edge n r, OpenAIMath186Extension.edgeInfluence p f e) = 2 * (r : Real) * ((Nat.sqrt n : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f := by
          rw [hcoef]
          rfl
        exact le_trans hmain (le_of_eq hfin)
      )) (@ProofSteps.lc_cm_block) (@ProofSteps.lc_cm_capture) (@ProofSteps.lc_cm_incidence) (@ProofSteps.lc_cm_normalize)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.lc_low (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1) : (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ (2 * (r : Real)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ (2 * (r : Real)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ (2 * (r : Real)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2), (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2);
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (hcap : (r : Real) * ((Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))) * (((Nat.sqrt n : Nat) : Real) - 1) / ((n : Real) - 1) ≤ 1 / 2), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), 2 * (r : Real) * (((Nat.sqrt n : Nat) : Real)) ^ (-(1 / 4 : Real)) * OpenAIMath186Extension.totalInfluence p f ≤ 2 * (r : Real) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f);
    ∀ (h_lc_low_capture_cond : __assembly_child0),
    ∀ (h_lc_low_captured_mass : __assembly_child1),
    ∀ (h_lc_low_final_glue : __assembly_child2),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro h_lc_low_capture_cond h_lc_low_captured_mass h_lc_low_final_glue
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2
      exact (by
        intro r hr n p hp hp1 f hf h1 h2 h3 h4
        have hcap := h_lc_low_capture_cond r hr n p hp hp1 h1 h2 h3
        exact le_trans (h_lc_low_captured_mass r hr n p hp hp1 f hf h1 hcap) (h_lc_low_final_glue r hr n p hp hp1 f hf h1 h4)
      )) (@ProofSteps.lc_low_capture_cond) (@ProofSteps.lc_low_captured_mass) (@ProofSteps.lc_low_final_glue)
  apply __assembly_complete
  all_goals assumption

lemma ProofSteps.large_case (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1) : OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f := by
  have __assembly_complete : (∀ (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f) :=
    (show (let __assembly_parent : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (N : Nat) (hN3 : 3 ≤ N) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1/2 : Real)) ≤ 1/2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1/4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), OpenAIMath186Extension.variance p f ≤ (max ((2:Real)*(r:Real) + (192*(r:Real)) ^ ((r:Real)/((r:Real)-1))) ((Real.log (N:Real)) ^ ((r:Real)/((r:Real)-1))/4) / (Real.log (n:Real)) ^ ((r:Real)/((r:Real)-1))) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child0 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n), OpenAIMath186Extension.variance p f = (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) + (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ∧ (∑ S : Finset (OpenAIMath186Extension.Edge n r), (S.card : Real) * (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) = p * (1 - p) * OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) ≤ OpenAIMath186Extension.totalInfluence p f ∧ (0 : Real) < (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)));
    let __assembly_child1 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)) (h3 : (r : Real) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * (n : Real) ^ (-(1 / 2 : Real)) ≤ 1 / 2) (h4 : ((Nat.sqrt n : Nat) : Real) ^ (-(1 / 4 : Real)) * (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ 1), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => 1 ≤ S.card ∧ (S.card : Real) ≤ (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1))), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ (2 * (r : Real)) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f);
    let __assembly_child2 : Prop := (∀ (r : Nat) (hr : 3 ≤ r) (n : Nat) (p : Real) (hp : 0 < p) (hp1 : p < 1) (f : OpenAIMath186Extension.Config n r → Bool) (hf : OpenAIMath186Extension.VertexInvariant f) (h1 : r + 1 ≤ Nat.sqrt n) (h2 : Real.log (n : Real) / 3 ≤ Real.log ((Nat.sqrt n : Nat) : Real)), (∑ S ∈ (Finset.univ : Finset (Finset (OpenAIMath186Extension.Edge n r))).filter (fun S => (Real.sqrt (p * (1 - p)) * Real.log ((Nat.sqrt n : Nat) : Real) / (64 * (r : Real))) ^ ((r : Real) / ((r : Real) - 1)) < (S.card : Real)), (OAI.Problem313.BiasedFourier.coeff p (fun x => OAI.Problem313.boolReal (f x)) S) ^ 2) ≤ ((192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) * OpenAIMath186Extension.totalInfluence p f);
    ∀ (h_lc_fourier : __assembly_child0),
    ∀ (h_lc_low : __assembly_child1),
    ∀ (h_lc_tail : __assembly_child2),
    __assembly_parent) from by
      intro __assembly_parent
      intro __assembly_child0
      intro __assembly_child1
      intro __assembly_child2
      intro h_lc_fourier h_lc_low h_lc_tail
      dsimp +zetaDelta only at *
      clear __assembly_parent __assembly_child0 __assembly_child1 __assembly_child2
      exact (by
        intro r hr N hN3 n p hp hp1 f hf h1 h2 h3 h4
        obtain ⟨hvar, hdir, hInn, hlogn⟩ := h_lc_fourier r hr n p hp hp1 f hf h1
        rw [hvar]
        have hlow := h_lc_low r hr n p hp hp1 f hf h1 h2 h3 h4
        have htail := h_lc_tail r hr n p hp hp1 f hf h1 h2
        have hcoef : (2 * (r : Real) + (192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) ≤ max ((2 : Real) * (r : Real) + (192 * (r : Real)) ^ ((r : Real) / ((r : Real) - 1))) ((Real.log (N : Real)) ^ ((r : Real) / ((r : Real) - 1)) / 4) / (Real.log (n : Real)) ^ ((r : Real) / ((r : Real) - 1)) := div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hlogn)
        refine le_trans (add_le_add hlow htail) ?_
        rw [← add_mul, ← add_div]
        exact mul_le_mul_of_nonneg_right hcoef hInn
      )) (@ProofSteps.lc_fourier) (@ProofSteps.lc_low) (@ProofSteps.lc_tail)
  apply __assembly_complete
  all_goals assumption
