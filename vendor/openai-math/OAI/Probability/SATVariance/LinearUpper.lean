import OAI.Probability.SATVariance.SupportProbabilities
import OAI.Probability.SATVariance.Potential3

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory

namespace RandomKSAT

open scoped Classical ENNReal

lemma sum_ite_linear_le {M : ℕ} (ordinary : ℕ → Prop) [DecidablePred ordinary]
    {A Z : ℝ} (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hcount : (∑ i ∈ Finset.range M, if ordinary i then (0 : ℝ) else 1) ≤ Z) :
    (∑ i ∈ Finset.range M, if ordinary i then A else (1 : ℝ)) ≤ M * A + Z := by
  have hsplit : (∑ i ∈ Finset.range M, if ordinary i then A else (1 : ℝ)) =
      A * (∑ i ∈ Finset.range M, if ordinary i then (1 : ℝ) else 0) +
        (∑ i ∈ Finset.range M, if ordinary i then (0 : ℝ) else 1) := by
    calc
      (∑ i ∈ Finset.range M, if ordinary i then A else (1 : ℝ))
          = ∑ i ∈ Finset.range M,
              (A * (if ordinary i then (1 : ℝ) else 0) +
                (if ordinary i then (0 : ℝ) else 1)) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : ordinary i <;> simp [h]
      _ = A * (∑ i ∈ Finset.range M, if ordinary i then (1 : ℝ) else 0) +
            (∑ i ∈ Finset.range M, if ordinary i then (0 : ℝ) else 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hcard : (∑ i ∈ Finset.range M, if ordinary i then (1 : ℝ) else 0) ≤ M := by
    calc
      (∑ i ∈ Finset.range M, if ordinary i then (1 : ℝ) else 0) ≤
          ∑ _i ∈ Finset.range M, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun i _ => by split <;> norm_num)
      _ = M := by simp
  nlinarith

lemma integrated_occupationReward_three_scaled {u d M : ℕ} {K : ℝ} (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary] (mask : ℕ → Finset (Assignment u))
    {Z : ℝ} (hZ : 0 ≤ Z) (hZd : Z ≤ d)
    (hcount : (∑ i ∈ Finset.range M, if ordinary i then (0 : ℝ) else 1) ≤ Z)
    (hscale : (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
        K * ((d : ℝ) ^ ((3 : ℝ) / 2)))
    (S : Finset (Assignment u)) :
    markovSum (scheduledStep u 3 ordinary mask) (occupationReward u 2 d) M S ≤
      ((3 : ℝ) + K + 1) * ((d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hmain := occupationReward_three_markov_le (u := u) (d := d) (L := M) hu hd ordinary mask S
  have hsum := sum_ite_linear_le ordinary (A := (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)))
    (Z := Z) (by positivity) hZ hcount
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hpowu : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg u) _
  have hpowd : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hterm : (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ))) ≤
      K * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    convert hscale using 1 <;> ring
  have hzle : Z ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
      simpa using h
    nlinarith
  calc
    markovSum (scheduledStep u 3 ordinary mask) (occupationReward u 2 d) M S
        ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) +
            ∑ i ∈ Finset.range M,
              (if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1) := hmain
    _ ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) +
          ((M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ))) + Z) := by
          exact add_le_add_right hsum _
    _ ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) +
          (K * (d : ℝ) ^ ((3 : ℝ) / 2) + (d : ℝ) ^ ((3 : ℝ) / 2)) := by
          exact add_le_add_right (add_le_add hterm hzle) _
    _ = ((3 : ℝ) + K + 1) * (d : ℝ) ^ ((3 : ℝ) / 2) := by ring

lemma rootRewards_square_no_collision_three {u d M : ℕ} {K : ℝ} (hu : 3 ≤ u) (hd : 1 ≤ d)
    (a : Assignment 3) (env : ℕ → RootData u 3)
    (hV : (collisionSet (fun i : Fin M => env i)).card = 0)
    {Z : ℝ} (hZ : 0 ≤ Z) (hZd : Z ≤ d)
    (hcount : ((incidentSet (fun i : Fin M => env i)).card : ℝ) ≤ Z)
    (hscale : (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
        K * ((d : ℝ) ^ ((3 : ℝ) / 2))) :
    favg (fun z : Fin M → RefreshNoise u 3 =>
      (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (env i) (z i)))^2) ≤
      2 * ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (deletionQ 3 d)^2 := by
  have hru : 3 ≤ u := hu
  have htests (m) (j : Fin 3) :
      (testIndices a (fun i : Fin M => env i) m j).card ≤ d := by
    have hh := testIndices_card_le a (fun i : Fin M => env i) m j
    have hh' : ((incidentSet (fun i : Fin M => env i)).card : ℝ) ≤ d := hcount.trans hZd
    exact hh.trans (by exact_mod_cast hh')
  have hh := rootRewards_square_test_bound hru a env Finset.univ
    (fun j _ => available_of_no_collision a (fun i : Fin M => env i) hV j) htests hZ hcount
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hh
  have hm := markovSum_mono _
    (scheduledStep_mono u 3 (fun i => rootSize (env i).1 = 0) (fun i => dataMask (env i) a))
    (weighted_all_tests (by omega : 2 ≤ 2) hru hd hZ hZd) M
      (Finset.univ : Finset (Assignment u))
  rw [markovSum_mul _ (scheduledStep_mul _ _ _ _)] at hm
  have hsum := integrated_occupationReward_three_scaled (u := u) (d := d) (M := M) (K := K) hu hd
    (fun i => rootSize (env i).1 = 0) (fun i => dataMask (env i) a)
    (Z := Z) hZ hZd (by rw [incidentSet_sum]; exact hcount) hscale Finset.univ
  have hQ : 0 ≤ deletionQ 3 d := deletionQ_nonneg (d := d) (by omega : 2 ≤ 2)
  have hp := mul_le_mul_of_nonneg_left hsum hQ
  have hL : 0 < lifetimeC 3 + 1 := by
    have hc := lifetimeC_pos (by omega : 1 ≤ 2)
    linarith
  have hdef : deletionQ 3 d = (lifetimeC 3 + 1) * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    unfold deletionQ
    have hb : lifetimeBeta 3 = (3 : ℝ) / 2 := by
      rw [lifetimeBeta]
      norm_num
    rw [hb]
  have hprod : (deletionQ 3 d) * ((3 : ℝ) + K + 1) * (d : ℝ) ^ ((3 : ℝ) / 2) =
      ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (deletionQ 3 d)^2 := by
    rw [hdef]
    field_simp [hL.ne']
  have hm' : markovSum (scheduledStep u 3 (fun i => rootSize (env i).1 = 0)
      (fun i => dataMask (env i) a)) (fun S =>
        (lifetime u 3 S + Z) * (alive u S * blockKill u 2 S d ^ 3)) M
      (Finset.univ : Finset (Assignment u)) ≤
      deletionQ 3 d * markovSum (scheduledStep u 3 (fun i => rootSize (env i).1 = 0)
        (fun i => dataMask (env i) a)) (occupationReward u 2 d) M Finset.univ := by
    simpa only [Nat.add_sub_cancel, show 2 + 1 = 3 by rfl] using hm
  calc
    favg (fun z : Fin M → RefreshNoise u 3 =>
      (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (env i) (z i)))^2)
        ≤ 2 * markovSum (scheduledStep u 3 (fun i => rootSize (env i).1 = 0)
            (fun i => dataMask (env i) a)) (fun S =>
              (lifetime u 3 S + Z) * (alive u S * blockKill u 2 S d ^ 3)) M Finset.univ := by
          simpa only [Nat.add_sub_cancel] using hh
    _ ≤ 2 * (deletionQ 3 d * markovSum (scheduledStep u 3
            (fun i => rootSize (env i).1 = 0) (fun i => dataMask (env i) a))
            (occupationReward u 2 d) M Finset.univ) := by
          exact mul_le_mul_of_nonneg_left hm' (by norm_num)
    _ ≤ 2 * (deletionQ 3 d * (((3 : ℝ) + K + 1) * (d : ℝ) ^ ((3 : ℝ) / 2))) := by
          exact mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = 2 * ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (deletionQ 3 d)^2 := by
          have hprod' : (deletionQ 3 d) * (((3 : ℝ) + K + 1) * (d : ℝ) ^ ((3 : ℝ) / 2)) =
              ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (deletionQ 3 d)^2 := by
            simpa [mul_assoc] using hprod
          rw [hprod']
          ring

lemma occupationScale_of_M_le {u d M : ℕ} (hu : 3 ≤ u) {K : ℝ} (hK : 0 ≤ K)
    (hM : (M : ℝ) ≤ K * (u : ℝ) ^ 3) :
    (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
      K * ((d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hd : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu3 : 0 ≤ (u : ℝ) ^ 3 := pow_nonneg (le_of_lt hu0) 3
  have huneg : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := Real.rpow_nonneg (le_of_lt hu0) _
  have h1 : (M : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) ≤ K := by
    have hprod : ((u : ℝ) ^ 3) * ((u : ℝ) ^ ((-3 : ℝ))) = 1 := by
      have hsum := Real.rpow_add hu0 (3 : ℝ) (-3 : ℝ)
      norm_num at hsum
      rw [Real.rpow_neg (le_of_lt hu0)]
      simpa [mul_assoc] using hsum.symm
    have hmul : (M : ℝ) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
        (K * (u : ℝ) ^ 3) * ((u : ℝ) ^ ((-3 : ℝ))) :=
      mul_le_mul_of_nonneg_right hM huneg
    calc
      (M : ℝ) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
          K * ((u : ℝ) ^ 3 * ((u : ℝ) ^ ((-3 : ℝ)))) := by
        convert hmul using 1 <;> ring
      _ = K := by rw [hprod, mul_one]
  calc
    (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * ((u : ℝ) ^ ((-3 : ℝ)))
        = (M : ℝ) * ((u : ℝ) ^ ((-3 : ℝ))) * ((d : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ K * ((d : ℝ) ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_right h1 hd

lemma rootRewards_square_conditioned_three {u M : ℕ} (hu : 3 ≤ u) {K : ℝ} (hK : 0 ≤ K)
    (hM : (M : ℝ) ≤ K * (u : ℝ) ^ 3) (a : Assignment 3) (env : ℕ → RootData u 3) :
    let Z := (incidentSet (fun i : Fin M => env i)).card
    let V : ℝ := (collisionSet (fun i : Fin M => env i)).card
    let Q := deletionQ 3 (max 1 Z)
    let C3 := ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)
    favg (fun z : Fin M → RefreshNoise u 3 =>
      (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (env i) (z i)))^2) ≤
      8*C3*Q^2 + 2*M*Q*V + (M : ℝ)^2*V*(V-1) := by
  dsimp only
  let Z := (incidentSet (fun i : Fin M => env i)).card
  let V := (collisionSet (fun i : Fin M => env i)).card
  let Q := deletionQ 3 (max 1 Z)
  let C3 := ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)
  have hC3 : 0 ≤ C3 := by
    have hL : 0 < lifetimeC 3 + 1 := by linarith [lifetimeC_pos (by omega : 1 ≤ 2)]
    dsimp [C3]
    positivity
  have hscale : ∀ (d : ℕ), (M : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * ((u : ℝ) ^ ((-3 : ℝ))) ≤
      K * ((d : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro d
    exact occupationScale_of_M_le hu hK hM
  have hQ : 0 ≤ Q := deletionQ_nonneg (d := max 1 Z) (by omega : 2 ≤ 2)
  have hZF : ((Z : ℕ) : ℝ) ≤ (max 1 Z : ℕ) := by exact_mod_cast le_max_right 1 Z
  have hterm : 0 ≤ 8*C3*Q^2 := by positivity
  change _ ≤ 8*C3*Q^2+2*M*Q*(V : ℝ)+(M : ℝ)^2*V*(V-1)
  by_cases hV : V = 0
  · have hh := rootRewards_square_no_collision_three (u := u) (d := max 1 Z) (M := M) (K := K) hu
      (le_max_left 1 Z) a env hV (Nat.cast_nonneg Z) hZF (le_refl (Z : ℝ))
      (hscale (max 1 Z))
    have hcoef : 0 ≤ ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) := hC3
    have hX : 0 ≤ deletionQ 3 (max 1 Z) ^ 2 := sq_nonneg _
    have hCX : 0 ≤ (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)) *
        deletionQ 3 (max 1 Z) ^ 2 := mul_nonneg hcoef hX
    calc
      favg (fun z : Fin M → RefreshNoise u 3 =>
        (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (env i) (z i)))^2)
          ≤ 2 * ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) *
              deletionQ 3 (max 1 Z) ^ 2 := hh
      _ = 2 * ((((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)) *
              deletionQ 3 (max 1 Z) ^ 2) := by ring
      _ ≤ 8 * ((((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)) *
              deletionQ 3 (max 1 Z) ^ 2) := by
            exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hCX
      _ = 8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)) *
              deletionQ 3 (max 1 Z) ^ 2 := by ring
      _ = 8 * C3 * Q ^ 2 + 2 * M * Q * (V : ℝ) + (M : ℝ)^2 * V * (V - 1) := by
          dsimp only [C3, Q]
          simp [hV]
  by_cases hV1 : V ≤ 1
  · have he : V = 1 := by omega
    have hh := rootRewards_square_one_collision (r := 2) (by omega : 2 ≤ 2) hu
      (le_max_left 1 Z) a env hV1 (Nat.cast_nonneg Z) hZF (le_refl (Z : ℝ))
    simp only [he, Nat.cast_one, mul_one, sub_self, mul_zero, add_zero]
    exact hh.trans (le_add_of_nonneg_left hterm)
  · have hv : (2 : ℝ) ≤ V := by exact_mod_cast (by omega : 2 ≤ V)
    have htriv : favg (fun z : Fin M → RefreshNoise u 3 =>
        (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (env i) (z i)))^2) ≤ (M : ℝ)^2 := by
      have := clause_nonempty u 3 (by omega)
      have := clause_nonempty u 2 (by omega)
      exact (favg_mono (fun z => pow_le_pow_left₀ (dataRewards_nonneg a _ _) (dataRewards_le_length a _ _) 2)).trans_eq (favg_const _)
    have hfac : 1 ≤ (V : ℝ)*(V-1) := by nlinarith
    have hmfac := mul_le_mul_of_nonneg_left hfac (sq_nonneg (M : ℝ))
    have hmQ : 0 ≤ 2*M*Q*(V : ℝ) := by positivity
    nlinarith


lemma rootRewards_square_poly_three {u M : ℕ} (hu : 3 ≤ u) {K : ℝ} (hK : 0 ≤ K)
    (hM : (M : ℝ) ≤ K * (u : ℝ) ^ 3) (a : Assignment 3) (ps : Fin M → RootData u 3) :
    favg (fun z : Fin M → RefreshNoise u 3 =>
      (dataRewards (forcedReward a) Finset.univ (fun i => refreshData a (ps i) (z i)))^2) ≤
      8 * (((3 : ℝ) + K + 1) * (lifetimeC 3 + 1)) *
        (1 + wordCount rootIncident ps)^3 +
      2 * M * (lifetimeC 3 + 1) *
        (wordCount rootCollision ps * (1 + wordCount rootIncident ps)^2) +
      (M : ℝ)^2 * (wordCount rootCollision ps * (wordCount rootCollision ps - 1)) := by
  let hne (t : RootType 3) : Nonempty (Clause u (3 - rootSize t)) := clause_nonempty _ _ (by omega)
  let : Nonempty (RootData u 3) := ⟨⟨fun _ => none, Classical.choice (hne _)⟩⟩
  have hh := rootRewards_square_conditioned_three (M := M) hu hK hM a (extendWord ps)
  simp only [extendWord_fin] at hh
  let Z := (incidentSet ps).card
  let V : ℝ := (collisionSet ps).card
  let Q := deletionQ 3 (max 1 Z)
  let C := lifetimeC 3 + 1
  have hC : 0 < C := by
    dsimp [C]
    have hc := lifetimeC_pos (by omega : 1 ≤ 2)
    linarith
  have hq := deletionQ_poly_bound (Z := Z) (by omega : 2 ≤ 2)
  have hq2 := deletionQ_sq_poly_bound (Z := Z) (by omega : 2 ≤ 2)
  change Q ≤ C * (1 + (Z : ℝ))^2 at hq
  change Q^2 ≤ C^2 * (1 + (Z : ℝ))^3 at hq2
  have hC3 : 0 ≤ ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) := by
    have hnum : 0 ≤ (3 : ℝ) + K + 1 := by nlinarith
    exact div_nonneg hnum hC.le
  have hfirst0 : 8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * Q^2) ≤
      8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (C^2 * (1 + (Z : ℝ))^3)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 hC3) (by norm_num)
  have hfirst : 8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * Q^2) ≤
      8 * (((3 : ℝ) + K + 1) * C) * (1 + (Z : ℝ))^3 := by
    have hCpos : (lifetimeC 3 + 1 : ℝ) ≠ 0 := hC.ne'
    have hid : ((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) * (C^2) =
        ((3 : ℝ) + K + 1) * C := by
      dsimp [C]
      field_simp [hCpos]
    have hcoe : 8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1) *
        (C^2 * (1 + (Z : ℝ))^3)) =
        8 * (((3 : ℝ) + K + 1) * C) * (1 + (Z : ℝ))^3 := by
      dsimp [C]
      field_simp [hCpos]
    exact hfirst0.trans_eq hcoe
  have hsecond : 2 * M * Q * (V : ℝ) ≤ 2 * M * C *
      (V * (1 + (Z : ℝ))^2) := by
    have hm := mul_le_mul_of_nonneg_left hq
      (show 0 ≤ 2 * M * (V : ℝ) by positivity)
    nlinarith
  change _ ≤ 8 * (((3 : ℝ) + K + 1) / (lifetimeC 3 + 1)) * Q^2 +
      2 * M * Q * (V : ℝ) + (M : ℝ)^2 * V * (V - 1) at hh
  rw [wordCount_incident, wordCount_collision]
  change _ ≤ 8 * (((3 : ℝ) + K + 1) * C) * (1 + (Z : ℝ))^3 +
      2 * M * C * (V * (1 + (Z : ℝ))^2) +
      (M : ℝ)^2 * (V * (V - 1))
  nlinarith


def deletionMomentC3 (K A D : ℝ) : ℝ :=
  48*Real.exp 1*(((3 : ℝ) + K + 1) * (lifetimeC 3 + 1)) *
    Real.exp ((Real.exp 1 - 1) * A) +
  4*(Real.exp 1)^2*(lifetimeC 3 + 1)*D*Real.exp ((Real.exp 1 - 1) * A) + D^2

lemma deletionMomentC3_nonneg {K A D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) :
    0 ≤ deletionMomentC3 K A D := by
  unfold deletionMomentC3
  have hc : 0 ≤ lifetimeC 3 + 1 := by
    have h := lifetimeC_pos (by omega : 1 ≤ 2)
    linarith
  positivity

lemma rootRewards_square_avg_three {u M : ℕ} (hu : 3 ≤ u) {K A D : ℝ} (hK : 0 ≤ K)
    (hM : (M : ℝ) ≤ K * (u : ℝ) ^ 3) (a : Assignment 3)
    (hA : M * hitProbability (rootIncident (u := u) (k := 3)) ≤ A)
    (hD : (M : ℝ)^2 * hitProbability (rootCollision (u := u) (k := 3)) ≤ D) :
    favg (fun ps : Fin M → RootData u 3 =>
      (dataRewards (forcedReward a) Finset.univ ps)^2) ≤ deletionMomentC3 K A D := by
  let hne (t : RootType 3) : Nonempty (Clause u (3 - rootSize t)) := clause_nonempty _ _ (by omega)
  let : Nonempty (RootData u 3) := ⟨⟨fun _ => none, Classical.choice (hne _)⟩⟩
  let C := lifetimeC 3 + 1
  let E := Real.exp ((Real.exp 1 - 1) * A)
  let q := hitProbability (rootCollision (u := u) (k := 3))
  have hC : 0 ≤ C := by
    dsimp [C]
    have h := lifetimeC_pos (by omega : 1 ≤ 2)
    linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hq : 0 ≤ q := hitProbability_nonneg _
  have hD0 : 0 ≤ D := le_trans (mul_nonneg (sq_nonneg (M : ℝ)) hq) hD
  have hstat := favg_pointwise_refresh (refreshData a) (favg_refreshData hu a) M
    (fun ps : Fin M → RootData u 3 =>
      (dataRewards (forcedReward a) Finset.univ ps)^2)
  have hpoly := favg_mono (fun ps : Fin M → RootData u 3 =>
    rootRewards_square_poly_three (M := M) hu hK hM a ps)
  rw [hstat] at hpoly
  simp only [favg_add, favg_mul] at hpoly
  have h3 := wordCount_cube_bound (rootIncident (u := u) (k := 3)) M hA
  have h2 := subcount_sq_bound (rootIncident (u := u) (k := 3)) rootCollision
    (fun _ hc => by unfold rootIncident rootCollision at *; omega) M hA
  have hf := wordCount_factorial_second_bound (rootCollision (u := u) (k := 3)) M
  have h3' := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 8 * (((3 : ℝ) + K + 1) * C) by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M * C by positivity)
  have hf' := mul_le_mul_of_nonneg_left hf (sq_nonneg (M : ℝ))
  have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*(Real.exp 1)^2*C*E by positivity)
  have hDsq := pow_le_pow_left₀ (show 0 ≤ (M : ℝ)^2*q by positivity) hD 2
  change _ ≤ (48*Real.exp 1*(((3 : ℝ) + K + 1) * (lifetimeC 3 + 1))*E +
      4*(Real.exp 1)^2*(lifetimeC 3 + 1)*D*E + D^2)
  change _ ≤ 8*(((3 : ℝ) + K + 1) * C)*
      favg (fun ps : Fin M → RootData u 3 => (1 + wordCount rootIncident ps)^3) +
    2*M*C*favg (fun ps : Fin M → RootData u 3 =>
      wordCount rootCollision ps * (1 + wordCount rootIncident ps)^2) +
    (M : ℝ)^2*favg (fun ps : Fin M → RootData u 3 =>
      wordCount rootCollision ps * (wordCount rootCollision ps - 1)) at hpoly
  dsimp only [E, q] at hDsq hD' hD0
  dsimp only [C, E] at hpoly ⊢
  nlinarith


lemma rootRewards_square_density_three {n u M : ℕ} (hu : 3 ≤ u)
    (e : Fin 3 ⊕ Fin u ≃ Fin n) (a : Assignment 3)
    {B : ℝ} (hB : 0 ≤ B) (hM : (M : ℝ) ≤ B * (n : ℝ)) :
    favg (fun ps : Fin M → RootData u 3 =>
      (dataRewards (forcedReward a) Finset.univ ps)^2) ≤
      deletionMomentC3 (2*B) (B*(3 : ℕ)^2) (2*B^2*(3 : ℕ)^4) := by
  have hn : 3 + u = n := by
    have hh := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_fin] using hh
  have hu1 : 1 ≤ u := by omega
  have hun : (u : ℝ) ≤ (u : ℝ)^3 := by
    have hu1r : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    nlinarith [sq_nonneg ((u : ℝ) - 1), sq_nonneg (u : ℝ)]
  have hnu : (n : ℝ) ≤ 2 * (u : ℝ) := by
    have hn' : (n : ℝ) = (3 : ℝ) + u := by
      norm_num
      exact_mod_cast hn.symm
    have huR : (3 : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  have hMK : (M : ℝ) ≤ (2*B) * (u : ℝ)^3 := by
    calc
      (M : ℝ) ≤ B * (n : ℝ) := hM
      _ ≤ B * (2 * (u : ℝ)) := mul_le_mul_of_nonneg_left hnu hB
      _ = (2*B) * (u : ℝ) := by ring
      _ ≤ (2*B) * (u : ℝ)^3 := mul_le_mul_of_nonneg_left hun (by nlinarith)
  apply rootRewards_square_avg_three (K := 2*B) (A := B*(3 : ℕ)^2)
    (D := 2*B^2*(3 : ℕ)^4) hu (by nlinarith) hMK a
  · have hp := rootIncident_scaled (by omega : 3 ≤ n) e
    have hm := mul_le_mul_of_nonneg_right hM
      (hitProbability_nonneg (rootIncident (u := u) (k := 3)))
    have hb := mul_le_mul_of_nonneg_left hp hB
    nlinarith
  · have hq := rootCollision_scaled (by omega : 2 ≤ n) (by omega : 1 ≤ 3) (by omega) e
    have hm := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) M) hM 2
    have hm' := mul_le_mul_of_nonneg_right hm
      (hitProbability_nonneg (rootCollision (u := u) (k := 3)))
    have hb := mul_le_mul_of_nonneg_left hq (sq_nonneg B)
    nlinarith
