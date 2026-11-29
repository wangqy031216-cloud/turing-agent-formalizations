import OAI.Probability.SATVariance.LifetimePotential

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory

namespace RandomKSAT

open scoped Classical ENNReal

def g2 (u : ℕ) (S : Finset (Assignment u)) : ℝ :=
  alive u S - clauseStep u 2 (alive u) S

def g3 (u : ℕ) (S : Finset (Assignment u)) : ℝ :=
  alive u S - clauseStep u 3 (alive u) S

def potentialP (u d : ℕ) (S : Finset (Assignment u)) : ℝ :=
  ∑ j ∈ Finset.range d, blockKill u 2 S j

lemma clauseStep_alive_le_alive {u s : ℕ} (hsu : s ≤ u)
    (S : Finset (Assignment u)) :
    clauseStep u s (alive u) S ≤ alive u S := by
  have hne : Nonempty (Clause u s) := clause_nonempty u s hsu
  unfold clauseStep
  calc
    favg (fun c : Clause u s => alive u (S.filter (Satisfies c)))
        ≤ favg (fun _ : Clause u s => alive u S) := by
          exact favg_mono fun c => alive_mono (u := u)
            (Finset.filter_subset (p := Satisfies c) S)
    _ = alive u S := favg_const (alive u S)

lemma g2_nonneg {u : ℕ} (hu : 2 ≤ u) (S : Finset (Assignment u)) : 0 ≤ g2 u S := by
  exact sub_nonneg.mpr (clauseStep_alive_le_alive hu S)

lemma g3_nonneg {u : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u)) : 0 ≤ g3 u S := by
  exact sub_nonneg.mpr (clauseStep_alive_le_alive hu S)

lemma g2_eq_blockKill_one {u : ℕ} (hu : 2 ≤ u) {S : Finset (Assignment u)}
    (hS : S.Nonempty) : g2 u S = blockKill u 2 S 1 := by
  change alive u S - clauseStep u 2 (alive u) S = blockKill u 2 S 1
  rw [blockKill_iterate hu S 1]
  dsimp [alive]
  simp [hS, Function.iterate_one]

lemma g3_eq_blockKill_one {u : ℕ} (hu : 3 ≤ u) {S : Finset (Assignment u)}
    (hS : S.Nonempty) : g3 u S = blockKill u 3 S 1 := by
  change alive u S - clauseStep u 3 (alive u) S = blockKill u 3 S 1
  rw [blockKill_iterate hu S 1]
  dsimp [alive]
  simp [hS, Function.iterate_one]

lemma g2_eq_zero_of_empty {u : ℕ} {S : Finset (Assignment u)} (hS : ¬ S.Nonempty) :
    g2 u S = 0 := by
  have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  rw [he]
  unfold g2 alive clauseStep
  simp [favg]

lemma g3_eq_zero_of_empty {u : ℕ} {S : Finset (Assignment u)} (hS : ¬ S.Nonempty) :
    g3 u S = 0 := by
  have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  rw [he]
  unfold g3 alive clauseStep
  simp [favg]

lemma killRatio_three_two_lower {u b : ℕ} (hu : 3 ≤ u) (hbu0 : b ≤ u) (hb3 : 3 ≤ b) :
    (b : ℝ) / (6 * (u : ℝ)) ≤ ((b : ℝ) - 2) / (2 * ((u : ℝ) - 2)) := by
  have hbu : b ≤ u := hbu0
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hden1 : 0 < 6 * (u : ℝ) := mul_pos (by norm_num) hu0
  have hden2 : 0 < 2 * ((u : ℝ) - 2) := by
    have hu2 : (2 : ℝ) < u := by exact_mod_cast (by omega : 2 < u)
    positivity
  apply (div_le_div_iff₀ hden1 hden2).2
  have hb3' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have hbu' : (b : ℝ) ≤ u := by exact_mod_cast hbu
  nlinarith [hb3', hbu']

lemma rpow_two_thirds_inv {a : ℝ} (ha : 0 < a) :
    (a ^ ((-2 : ℝ))) ^ ((3 : ℝ) / 2) = a ^ ((-3 : ℝ)) := by
  have h := Real.rpow_mul (by exact_mod_cast (le_of_lt ha) : (0 : ℝ) ≤ a)
    (-2 : ℝ) ((3 : ℝ) / 2)
  have harg : (-2 : ℝ) * ((3 : ℝ) / 2) = (-3 : ℝ) := by norm_num
  simpa [harg] using h.symm


lemma rpow_split_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * x ^ ((2 : ℝ)⁻¹) := by
  have h := Real.rpow_add_of_nonneg hx (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have harg : (1 : ℝ) + (2 : ℝ)⁻¹ = (3 : ℝ) / 2 := by norm_num
  rw [← harg, h, Real.rpow_one]

lemma one_clause_power_blockKill {u : ℕ} (hu : 3 ≤ u) {S : Finset (Assignment u)}
    (hS : S.Nonempty) :
    (blockKill u 2 S 1) ^ ((3 : ℝ) / 2) ≤
      3 * blockKill u 3 S 1 + (u : ℝ) ^ ((-3 : ℝ)) := by
  let b := (frozen S).card
  have hbu : b ≤ u := by
    change (frozen S).card ≤ u
    exact frozen_card_le S
  by_cases hb1 : b < 2
  · rw [blockKill_one (by omega : 2 ≤ u) hS, blockKill_one hu hS]
    change (killRatio u b 2) ^ ((3 : ℝ) / 2) ≤ 3 * killRatio u b 3 + (u : ℝ) ^ ((-3 : ℝ))
    have hx0 : killRatio u b 2 = 0 := killRatio_eq_zero hb1
    have hy0 : killRatio u b 3 = 0 := killRatio_eq_zero (by omega)
    rw [hx0, hy0]
    have h0 : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
    rw [h0]
    norm_num
  · by_cases hb3lt : b < 3
    · have hb : b = 2 := by omega
      rw [blockKill_one (by omega : 2 ≤ u) hS, blockKill_one hu hS]
      have hbf : (frozen S).card = 2 := by
        dsimp [b] at hb
        exact hb
      rw [hbf]
      have hy0 : killRatio u 2 3 = 0 := killRatio_eq_zero (by omega)
      rw [hy0]
      simp only [mul_zero]
      have hx0 : 0 ≤ killRatio u 2 2 := killRatio_nonneg u 2 2
      have hxle' : killRatio u 2 2 ≤ (u : ℝ) ^ ((-2 : ℝ)) := by
        have hd := killRatio_le_density_pow (u := u) (b := 2) (s := 2)
          (by exact_mod_cast (by omega : 2 ≤ u)) (by omega : 2 ≤ u)
        have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
        calc
          killRatio u 2 2 ≤ ((2 : ℝ) / (2 * (u : ℝ))) ^ 2 := by
            simpa using hd
          _ = (u : ℝ) ^ ((-2 : ℝ)) := by
            have h2 : ((2 : ℝ) / (2 * (u : ℝ))) ^ 2 = ((u : ℝ)⁻¹) ^ 2 := by
              field_simp
            have hpow : (u : ℝ) ^ ((-2 : ℝ)) = ((u : ℝ)⁻¹) ^ 2 := by
              rw [Real.rpow_neg (by positivity : 0 ≤ (u : ℝ))]
              field_simp [pow_two]
              exact (Real.rpow_natCast (u : ℝ) 2).symm
            rw [h2, hpow.symm]
      have hmono := Real.rpow_le_rpow hx0 hxle' (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
      have hu0 : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hmul := rpow_two_thirds_inv hu0
      rw [hmul] at hmono
      simpa [zero_add] using hmono
    · have hb3 : 3 ≤ b := by omega
      rw [blockKill_one (by omega : 2 ≤ u) hS, blockKill_one hu hS]
      change (killRatio u b 2) ^ ((3 : ℝ) / 2) ≤ 3 * killRatio u b 3 + (u : ℝ) ^ ((-3 : ℝ))
      have hroot : (killRatio u b 2) ^ ((2 : ℝ)⁻¹) ≤ (b : ℝ) / (2 * (u : ℝ)) :=
        killRatio_root_le (by omega : 0 < 2) hbu (by omega : 2 ≤ u)
      have hsucc_raw := killRatio_succ (u := u) (b := b) (s := 2) (by omega : 2 < u)
        (by omega : 2 ≤ b)
      have hsucc : killRatio u b 3 =
          killRatio u b 2 * (((b : ℝ) - 2) / (2 * ((u : ℝ) - 2))) := by
        simpa [Nat.cast_sub (show (2 : ℕ) ≤ b by omega),
          Nat.cast_sub (show (2 : ℕ) ≤ u by omega), mul_div_assoc] using hsucc_raw
      let x : ℝ := killRatio u b 2
      let f : ℝ := ((b : ℝ) - 2) / (2 * ((u : ℝ) - 2))
      let y : ℝ := killRatio u b 3
      have hx0 : 0 ≤ x := by exact killRatio_nonneg u b 2
      have hyacc : y = x * f := by
        dsimp [x, f, y]
        exact hsucc
      have hfactor : (b : ℝ) / (6 * (u : ℝ)) ≤ f := by
        dsimp [f]
        exact killRatio_three_two_lower hu hbu hb3
      have hrootFactor : (b : ℝ) / (2 * (u : ℝ)) ≤ 3 * f := by
        have hmul := mul_le_mul_of_nonneg_left hfactor (by norm_num : (0 : ℝ) ≤ 3)
        have h3eq : (3 : ℝ) * ((b : ℝ) / (6 * (u : ℝ))) = (b : ℝ) / (2 * (u : ℝ)) := by
          field_simp
          ring
        simpa [h3eq] using hmul
      have hsplit := rpow_split_three_halves hx0
      have hroot3 : x ^ ((2 : ℝ)⁻¹) ≤ 3 * f := hroot.trans hrootFactor
      have hmul : x ^ ((3 : ℝ) / 2) ≤ x * (3 * f) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hroot3 hx0
      have hxymul : x * (3 * f) = 3 * y := by
        rw [← mul_assoc, hyacc]
        ring
      rw [hxymul] at hmul
      dsimp [y, x] at hmul
      have hnonneg : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := by positivity
      nlinarith


lemma clauseStep_sub (u s : ℕ) (f g : Finset (Assignment u) → ℝ) :
    clauseStep u s (fun S => f S - g S) =
      fun S => clauseStep u s f S - clauseStep u s g S := by
  funext S
  unfold clauseStep
  exact favg_sub (fun c : Clause u s => f (S.filter (Satisfies c)))
    (fun c : Clause u s => g (S.filter (Satisfies c)))

lemma clauseStep_iterate_sub (u s : ℕ) (f g : Finset (Assignment u) → ℝ) (j : ℕ) :
    (clauseStep u s)^[j] (fun T => f T - g T) =
      fun T => (clauseStep u s)^[j] f T - (clauseStep u s)^[j] g T := by
  induction j with
  | zero => simp
  | succ j ih =>
      funext T
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rw [ih]
      simp [clauseStep_sub]

lemma clauseStep_one_sub (u s : ℕ) (hsu : s ≤ u)
    (f : Finset (Assignment u) → ℝ) :
    clauseStep u s (fun S => 1 - f S) =
      fun S => 1 - clauseStep u s f S := by
  let := clause_nonempty u s hsu
  funext S
  unfold clauseStep
  have h := favg_sub (fun _ : Clause u s => (1 : ℝ))
    (fun c : Clause u s => f (S.filter (Satisfies c)))
  simpa [favg_const] using h

lemma blockKill_succ_sub {u s : ℕ} (hsu : s ≤ u) (S : Finset (Assignment u)) (j : ℕ) :
    blockKill u s S (j+1) - blockKill u s S j =
      (clauseStep u s)^[j] (fun T : Finset (Assignment u) => alive u T - clauseStep u s (alive u) T) S := by
  rw [blockKill_iterate hsu S (j+1), blockKill_iterate hsu S j]
  have h := clauseStep_iterate_sub u s (alive u) (clauseStep u s (alive u)) j
  change (1 - (clauseStep u s)^[j+1] (alive u) S) - (1 - (clauseStep u s)^[j] (alive u) S) = _
  rw [Function.iterate_succ_apply]
  rw [h]
  ring_nf

lemma blockKill_three_drift_sub {u : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u)) (j : ℕ) :
    clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j =
      (clauseStep u 2)^[j] (fun T : Finset (Assignment u) => alive u T - clauseStep u 3 (alive u) T) S := by
  have hu2 : 2 ≤ u := by omega
  have hsub := clauseStep_iterate_sub u 2 (alive u) (clauseStep u 3 (alive u)) j
  have hb := fun T => blockKill_iterate hu2 T j
  simp_rw [hb]
  -- first term: clauseStep u 3 of (fun T => 1 - step2^[j] alive T)
  rw [clauseStep_one_sub u 3 hu (fun T => (clauseStep u 2)^[j] (alive u) T)]
  change (1 - clauseStep u 3 ((clauseStep u 2)^[j] (alive u)) S) - (1 - (clauseStep u 2)^[j] (alive u) S) = _
  have hcomm := (clauseStep_comm u 3 2).iterate_right j
  have hc : clauseStep u 3 ((clauseStep u 2)^[j] (alive u)) S =
      (clauseStep u 2)^[j] (clauseStep u 3 (alive u)) S := by
    exact congrFun (hcomm (alive u)) S
  rw [hc]
  rw [hsub]
  ring


lemma favg_rpow_le.{u_1} {α : Type u_1} [Fintype α] [Nonempty α]
    (X : α → ℝ) (hX : ∀ a, 0 ≤ X a) {p : ℝ} (hp : 1 ≤ p) :
    (favg X)^p ≤ favg (fun a => (X a)^p) := by
  classical
  let w : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hw : ∀ i ∈ (Finset.univ : Finset α), 0 ≤ w i := fun i _ => by
    exact inv_nonneg.mpr (by positivity)
  have hwsum : ∑ i ∈ (Finset.univ : Finset α), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_one]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := α))
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (s := (Finset.univ : Finset α)) w X
    hw hwsum (fun i hi => hX i) hp
  change (∑ i ∈ (Finset.univ : Finset α), w i * X i) ^ p ≤
    ∑ i ∈ (Finset.univ : Finset α), w i * (X i) ^ p at h
  have hs1 : (∑ i ∈ (Finset.univ : Finset α), w i * X i) = favg X := by
    dsimp [w]
    rw [← Finset.mul_sum]
    dsimp [favg]
    field_simp
  have hs2 : (∑ i ∈ (Finset.univ : Finset α), w i * (X i) ^ p) =
      favg (fun a => (X a) ^ p) := by
    dsimp [w]
    rw [← Finset.mul_sum]
    dsimp [favg]
    field_simp
  simpa [hs1, hs2] using h

lemma clauseStep_mul (u s : ℕ) (c : ℝ) (f : Finset (Assignment u) → ℝ) :
    clauseStep u s (fun S => c * f S) = fun S => c * clauseStep u s f S := by
  funext S
  unfold clauseStep
  rw [favg_mul]

lemma clauseStep_affine (u s : ℕ) (hsu : s ≤ u) (a b : ℝ)
    (f : Finset (Assignment u) → ℝ) :
    clauseStep u s (fun S => a * f S + b) = fun S => a * clauseStep u s f S + b := by
  let := clause_nonempty u s hsu
  funext S
  unfold clauseStep
  rw [favg_add, favg_mul]
  simp [favg_const]

lemma clauseStep_iterate_affine (u s : ℕ) (hsu : s ≤ u) (a b : ℝ)
    (f : Finset (Assignment u) → ℝ) (j : ℕ) :
    (clauseStep u s)^[j] (fun S => a * f S + b) =
      fun S => a * ((clauseStep u s)^[j] f) S + b := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, clauseStep_affine u s hsu,
        Function.iterate_succ_apply']

lemma clauseStep_rpow_le (u s : ℕ) (hsu : s ≤ u)
    (X : Finset (Assignment u) → ℝ) (hX : ∀ S, 0 ≤ X S) {p : ℝ} (hp : 1 ≤ p)
    (S : Finset (Assignment u)) :
    (clauseStep u s X S)^p ≤ clauseStep u s (fun T => (X T)^p) S := by
  let := clause_nonempty u s hsu
  unfold clauseStep
  exact favg_rpow_le (fun c : Clause u s => X (S.filter (Satisfies c)))
    (fun c => hX _) hp

lemma clauseStep_iterate_rpow_le (u s : ℕ) (hsu : s ≤ u)
    (X : Finset (Assignment u) → ℝ) (hX : ∀ S, 0 ≤ X S) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) (S : Finset (Assignment u)) :
    ((clauseStep u s)^[j] X S)^p ≤ (clauseStep u s)^[j] (fun T => (X T)^p) S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep := clauseStep_rpow_le u s hsu ((clauseStep u s)^[j] X)
        (fun T => by
          rw [clauseStep_iterate_avg]
          exact favg_nonneg fun _ => hX _) hp S
      have hmono : clauseStep u s (fun T => (((clauseStep u s)^[j] X) T)^p) S ≤
          clauseStep u s ((clauseStep u s)^[j] (fun T => (X T)^p)) S := by
        exact (clauseStep_mono u s (fun T => ih T)) S
      exact hstep.trans hmono



lemma potentialP_nonneg {u d : ℕ} (S : Finset (Assignment u)) :
    0 ≤ potentialP u d S := by
  unfold potentialP
  exact Finset.sum_nonneg (fun j _ => blockKill_nonneg u 2 S j)

lemma potentialP_le {u d : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u)) :
    potentialP u d S ≤ (d : ℝ) := by
  unfold potentialP
  calc
    (∑ j ∈ Finset.range d, blockKill u 2 S j) ≤ ∑ _j ∈ Finset.range d, (1 : ℝ) := by
      exact Finset.sum_le_sum fun j _ => blockKill_le_one (by omega) S j
    _ = (d : ℝ) := by simp

lemma occupationReward_three_eq_alive {u d : ℕ} (S : Finset (Assignment u)) :
    occupationReward u 2 d S =
      alive u S * (blockKill u 2 S d) ^ ((3 : ℝ) / 2) := by
  by_cases hS : S.Nonempty
  · simp [occupationReward, occupationGamma, alive, hS, lifetimeBeta]
    norm_num
  · simp [occupationReward, occupationGamma, alive, hS, lifetimeBeta]



lemma blockKill_antitone {u s : ℕ} (hsu : s ≤ u) {S T : Finset (Assignment u)}
    (hST : S ⊆ T) (g : ℕ) : blockKill u s T g ≤ blockKill u s S g := by
  let := streamLaw_probability u s hsu
  have hsub : {ω : Stream u s | SetSAT S ω g} ⊆
      {ω : Stream u s | SetSAT T ω g} := by
    intro ω hω
    obtain ⟨a, ha, haω⟩ := hω
    exact ⟨a, hST ha, haω⟩
  have hm : (streamLaw u s {ω | SetSAT S ω g}).toReal ≤
      (streamLaw u s {ω | SetSAT T ω g}).toReal := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [blockKill_compl hsu, blockKill_compl hsu]
  exact sub_le_sub_left hm 1

lemma potentialP_antitone {u d : ℕ} (hu : 3 ≤ u) {S T : Finset (Assignment u)}
    (hST : T ⊆ S) : potentialP u d S ≤ potentialP u d T := by
  unfold potentialP
  exact Finset.sum_le_sum fun j _ => blockKill_antitone (by omega) hST j

lemma g2_pow_le_three_g3 {u : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u)) :
    (g2 u S)^((3 : ℝ) / 2) ≤ 3 * g3 u S + (u : ℝ) ^ ((-3 : ℝ)) := by
  by_cases hS : S.Nonempty
  · simpa [g2_eq_blockKill_one (by omega) hS, g3_eq_blockKill_one hu hS]
      using one_clause_power_blockKill hu hS
  · have hg2 : g2 u S = 0 := g2_eq_zero_of_empty hS
    have hg3 : g3 u S = 0 := g3_eq_zero_of_empty hS
    rw [hg2, hg3]
    have h0 : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
    rw [h0]
    have hnonneg : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := by positivity
    nlinarith

lemma sum_rpow_card_le {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin d, a i) ^ ((3 : ℝ) / 2) ≤
      ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * ∑ i : Fin d, (a i) ^ ((3 : ℝ) / 2) := by
  by_cases hd : d = 0
  · subst d
    simp
  · let p : ℝ := (3 : ℝ) / 2
    have hp : p = (3 : ℝ) / 2 := rfl
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hd)
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd0
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (fun _ : Fin d => (d : ℝ)⁻¹) i :=
      fun i _ => inv_nonneg.mpr hd0.le
    have hw' : ∑ i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hdne
    have h := Real.rpow_arith_mean_le_arith_mean_rpow (s := (Finset.univ : Finset (Fin d)))
      (w := fun _ : Fin d => (d : ℝ)⁻¹) (z := a) hw hw' (fun i hi => ha i)
      (by norm_num [p] : (1 : ℝ) ≤ p)
    have hA : (∑ i : Fin d, (d : ℝ)⁻¹ * a i) = (∑ i : Fin d, a i) / (d : ℝ) := by
      rw [← Finset.mul_sum]
      field_simp [hdne]
    have hB : (∑ i : Fin d, (d : ℝ)⁻¹ * (a i) ^ p) =
        (∑ i : Fin d, (a i) ^ p) / (d : ℝ) := by
      rw [← Finset.mul_sum]
      field_simp [hdne]
    have h' : ((∑ i : Fin d, a i) / (d : ℝ)) ^ p ≤
        (∑ i : Fin d, (a i) ^ p) / (d : ℝ) := by
      simpa [hA, hB] using h
    have hmain := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ p)
    have hleft : (d : ℝ) ^ p * ((∑ i : Fin d, a i) / (d : ℝ)) ^ p =
        (∑ i : Fin d, a i) ^ p := by
      have hsum0 : 0 ≤ ∑ i : Fin d, a i := Finset.sum_nonneg (fun i _ => ha i)
      rw [Real.div_rpow hsum0 hd0.le p]
      field_simp [hdne]
    have hright : (d : ℝ) ^ p * ((∑ i : Fin d, (a i) ^ p) / (d : ℝ)) =
        ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * ∑ i : Fin d, (a i) ^ p := by
      calc
        (d : ℝ) ^ p * ((∑ i : Fin d, (a i) ^ p) / (d : ℝ)) =
            (d : ℝ) ^ p * ((∑ i : Fin d, (a i) ^ p) * (d : ℝ)⁻¹) := by rw [div_eq_mul_inv]
        _ = ((d : ℝ) ^ p * (d : ℝ)⁻¹) * ∑ i : Fin d, (a i) ^ p := by ring
        _ = ((d : ℝ) ^ p / (d : ℝ)) * ∑ i : Fin d, (a i) ^ p := by ring_nf
        _ = ((d : ℝ) ^ (p - 1)) * ∑ i : Fin d, (a i) ^ p := by
          rw [Real.rpow_sub_one hdne p]
        _ = ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * ∑ i : Fin d, (a i) ^ p := by
          norm_num [p]
    rw [hleft, hright] at hmain
    exact hmain



lemma blockKill_zero_of_nonempty {u s : ℕ} (hsu : s ≤ u) {S : Finset (Assignment u)}
    (hS : S.Nonempty) : blockKill u s S 0 = 0 := by
  rw [blockKill_iterate hsu S 0]
  simp [alive, hS]

lemma blockKill_increment_power_le {u : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u))
    (j : ℕ) :
    (blockKill u 2 S (j+1) - blockKill u 2 S j)^((3 : ℝ) / 2) ≤
      3 * (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j) +
        (u : ℝ) ^ ((-3 : ℝ)) := by
  let c : ℝ := (u : ℝ) ^ ((-3 : ℝ))
  have hu2 : 2 ≤ u := by omega
  have hinc2 : blockKill u 2 S (j+1) - blockKill u 2 S j =
      (clauseStep u 2)^[j] (g2 u) S := blockKill_succ_sub hu2 S j
  have hinc3 : clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j =
      (clauseStep u 2)^[j] (g3 u) S := blockKill_three_drift_sub hu S j
  rw [hinc2, hinc3]
  have hjens := clauseStep_iterate_rpow_le u 2 hu2 (g2 u) (g2_nonneg hu2)
    (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2) j S
  have hpoint : ∀ T : Finset (Assignment u), (g2 u T)^((3 : ℝ) / 2) ≤ 3 * g3 u T + c := by
    intro T
    exact g2_pow_le_three_g3 hu T
  have hmono : (clauseStep u 2)^[j] (fun T => (g2 u T)^((3 : ℝ) / 2)) S ≤
      (clauseStep u 2)^[j] (fun T => 3 * g3 u T + c) S := by
    exact ((clauseStep_mono u 2).iterate j) hpoint S
  have haff : (clauseStep u 2)^[j] (fun T => 3 * g3 u T + c) S =
      3 * ((clauseStep u 2)^[j] (g3 u)) S + c := by
    exact congrFun (clauseStep_iterate_affine u 2 hu2 3 c (g3 u) j) S
  calc
    ((clauseStep u 2)^[j] (g2 u) S)^((3 : ℝ) / 2)
        ≤ (clauseStep u 2)^[j] (fun T => (g2 u T)^((3 : ℝ) / 2)) S := hjens
    _ ≤ (clauseStep u 2)^[j] (fun T => 3 * g3 u T + c) S := hmono
    _ = 3 * ((clauseStep u 2)^[j] (g3 u)) S + c := haff

lemma clauseStep_sum {u s : ℕ} {ι : Type*} (t : Finset ι)
    (f : ι → Finset (Assignment u) → ℝ) (S : Finset (Assignment u)) :
    clauseStep u s (fun T => ∑ i ∈ t, f i T) S = ∑ i ∈ t, clauseStep u s (f i) S := by
  unfold clauseStep
  rw [favg_sum]

lemma potentialP_sum_drift {u d : ℕ} (hu : 3 ≤ u) (S : Finset (Assignment u)) :
    (∑ j ∈ Finset.range d,
        (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j)) =
      clauseStep u 3 (potentialP u d) S - potentialP u d S := by
  rw [Finset.sum_sub_distrib]
  have h3 : ∑ j ∈ Finset.range d, clauseStep u 3 (fun T => blockKill u 2 T j) S =
      clauseStep u 3 (potentialP u d) S := by
    exact (clauseStep_sum (Finset.range d) (fun j T => blockKill u 2 T j) S).symm
  rw [h3]
  rfl

lemma potential_drift {u d : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d)
    (S : Finset (Assignment u)) :
    alive u S * (blockKill u 2 S d)^((3 : ℝ) / 2) ≤
      ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * (3 * (clauseStep u 3 (potentialP u d) S - potentialP u d S) +
        (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ))) := by
  by_cases hS : S.Nonempty
  · have hu2 : 2 ≤ u := by omega
    have hzero : blockKill u 2 S 0 = 0 := blockKill_zero_of_nonempty hu2 hS
    let inc : ℕ → ℝ := fun j => blockKill u 2 S (j+1) - blockKill u 2 S j
    have htel : blockKill u 2 S d = ∑ j ∈ Finset.range d, inc j := by
      have h := Finset.sum_range_sub (fun j => blockKill u 2 S j) d
      change (∑ j ∈ Finset.range d, (blockKill u 2 S (j+1) - blockKill u 2 S j)) =
        blockKill u 2 S d - blockKill u 2 S 0 at h
      rw [hzero, sub_zero] at h
      exact h.symm
    have hinc_nonneg (j : ℕ) : 0 ≤ inc j := by
      change 0 ≤ blockKill u 2 S (j+1) - blockKill u 2 S j
      rw [blockKill_succ_sub hu2 S j]
      rw [clauseStep_iterate_avg]
      exact favg_nonneg fun _ => g2_nonneg hu2 _
    have hperj (j : ℕ) :
        (inc j)^((3 : ℝ) / 2) ≤
          3 * (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j) +
            (u : ℝ) ^ ((-3 : ℝ)) := by
      exact blockKill_increment_power_le hu S j
    have hsum_inc_pow : (∑ j ∈ Finset.range d, inc j ^ ((3 : ℝ) / 2)) ≤
        3 * (∑ j ∈ Finset.range d,
          (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j)) +
          (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := by
      have hle := Finset.sum_le_sum (s := Finset.range d)
        (f := fun j => inc j ^ ((3 : ℝ) / 2))
        (g := fun j => 3 * (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j) +
          (u : ℝ) ^ ((-3 : ℝ))) (fun j _ => hperj j)
      have hrhs : (∑ j ∈ Finset.range d,
          (3 * (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j) +
            (u : ℝ) ^ ((-3 : ℝ)))) =
          3 * (∑ j ∈ Finset.range d,
            (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j)) +
            (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := by
        let X : ℕ → ℝ := fun j => clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j
        have hsplit := Finset.sum_add_distrib (s := Finset.range d)
          (f := fun j => 3 * X j) (g := fun _ => (u : ℝ) ^ ((-3 : ℝ)))
        rw [hsplit]
        rw [← Finset.mul_sum]
        have hs : ∑ _j ∈ Finset.range d, (u : ℝ) ^ ((-3 : ℝ)) = (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hs]
      calc
        ∑ j ∈ Finset.range d, inc j ^ ((3 : ℝ) / 2) ≤
            ∑ j ∈ Finset.range d,
              (3 * (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j) +
                (u : ℝ) ^ ((-3 : ℝ))) := hle
        _ = 3 * (∑ j ∈ Finset.range d,
              (clauseStep u 3 (fun T => blockKill u 2 T j) S - blockKill u 2 S j)) +
              (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := hrhs
    have hpowsum_le : (blockKill u 2 S d)^((3 : ℝ) / 2) ≤
        ((d : ℝ) ^ ((2 : ℝ)⁻¹)) *
          (3 * (clauseStep u 3 (potentialP u d) S - potentialP u d S) +
            (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ))) := by
      calc
        (blockKill u 2 S d)^((3 : ℝ) / 2)
            = (∑ j ∈ Finset.range d, inc j)^((3 : ℝ) / 2) := by rw [htel]
        _ = (∑ i : Fin d, inc i)^((3 : ℝ) / 2) := by rw [Fin.sum_univ_eq_sum_range]
        _ ≤ ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * ∑ i : Fin d, (inc i)^((3 : ℝ) / 2) := by
          exact sum_rpow_card_le (fun i : Fin d => inc i) (fun i => hinc_nonneg i)
        _ = ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * ∑ j ∈ Finset.range d, (inc j)^((3 : ℝ) / 2) := by
          exact congrArg (fun x : ℝ => ((d : ℝ) ^ ((2 : ℝ)⁻¹)) * x)
            (Fin.sum_univ_eq_sum_range (fun j => (inc j)^((3 : ℝ) / 2)) d)
        _ ≤ ((d : ℝ) ^ ((2 : ℝ)⁻¹)) *
          (3 * (clauseStep u 3 (potentialP u d) S - potentialP u d S) +
            (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ))) := by
          rw [← potentialP_sum_drift hu S]
          exact mul_le_mul_of_nonneg_left hsum_inc_pow
            (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    simpa [alive, hS] using hpowsum_le
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he]
    have hpot : potentialP u d ∅ = (d : ℝ) := by
      unfold potentialP
      trans ∑ _j ∈ Finset.range d, (1 : ℝ)
      · apply Finset.sum_congr rfl
        intro j hj
        exact blockKill_empty (u := u) (s := 2) (by omega) j
      · simp [Finset.sum_const, nsmul_eq_mul]
    have hstep : clauseStep u 3 (potentialP u d) ∅ = (d : ℝ) := by
      let := clause_nonempty u 3 hu
      unfold clauseStep
      simp [hpot]
      exact favg_const (α := Clause u 3) (c := (d : ℝ))
    have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (le_trans zero_le_one hd)
    have hc0 : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := by positivity
    have hnonneg : 0 ≤ ((d : ℝ) ^ ((2 : ℝ)⁻¹)) *
        (3 * (clauseStep u 3 (potentialP u d) ∅ - potentialP u d ∅) +
          (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ))) := by
      rw [hstep, hpot]
      have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (le_trans zero_le_one hd)
      have hs0 : 0 ≤ (d : ℝ) ^ ((2 : ℝ)⁻¹) := by positivity
      have hu0 : 0 ≤ (u : ℝ) ^ ((-3 : ℝ)) := by positivity
      have hinner : 0 ≤ 3 * ((d : ℝ) - (d : ℝ)) + (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := by
        ring_nf
        exact mul_nonneg hd0 hu0
      exact mul_nonneg hs0 hinner
    rw [show alive u ∅ * (blockKill u 2 ∅ d)^((3 : ℝ) / 2) = 0 by
      unfold alive
      simp]
    exact hnonneg



lemma occupationReward_three_markov_le {u d L : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary]
    (mask : ℕ → Finset (Assignment u))
    (S : Finset (Assignment u)) :
    markovSum (scheduledStep u 3 ordinary mask) (occupationReward u 2 d) L S ≤
      3 * (d : ℝ) ^ ((3 : ℝ) / 2) +
        ∑ i ∈ Finset.range L,
          (if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1) := by
  let A : ℝ := (d : ℝ) ^ ((2 : ℝ)⁻¹)
  let τ : Finset (Assignment u) → ℝ := fun T => 3 * A * ((d : ℝ) - potentialP u d T)
  have hA : 0 ≤ A := by positivity
  have hτ : ∀ T, 0 ≤ τ T := by
    intro T
    dsimp [τ]
    exact mul_nonneg (mul_nonneg (by norm_num) hA)
      (sub_nonneg.mpr (potentialP_le hu T))
  have hτ_initial : τ S ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
    have hz : (d : ℝ) ^ ((2 : ℝ)⁻¹) * (d : ℝ) =
        (d : ℝ) ^ ((3 : ℝ) / 2) := by
      have h := Real.rpow_add_of_nonneg (by positivity : (0 : ℝ) ≤ d)
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (0 : ℝ) ≤ 1)
      have harg : (2 : ℝ)⁻¹ + 1 = (3 : ℝ) / 2 := by norm_num
      rw [← harg, h, Real.rpow_one]
    have h0 : τ S ≤ 3 * (d : ℝ) ^ ((2 : ℝ)⁻¹) * (d : ℝ) := by
      dsimp [τ, A]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (potentialP_nonneg S))
        (mul_nonneg (by norm_num) hA)
    have hz3 : 3 * (d : ℝ) ^ ((2 : ℝ)⁻¹) * (d : ℝ) =
        3 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
      nlinarith [hz]
    calc
      τ S ≤ 3 * (d : ℝ) ^ ((2 : ℝ)⁻¹) * (d : ℝ) := h0
      _ = 3 * (d : ℝ) ^ ((3 : ℝ) / 2) := hz3
  have hdrift : ∀ i T,
      occupationReward u 2 d T + scheduledStep u 3 ordinary mask i τ T ≤
        τ T + (if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1) := by
    intro i T
    by_cases hord : ordinary i
    · have hstep : scheduledStep u 3 ordinary mask i τ T =
          3 * A * ((d : ℝ) - clauseStep u 3 (potentialP u d) T) := by
        unfold scheduledStep
        rw [if_pos hord]
        dsimp [τ]
        have hfun : (fun T : Finset (Assignment u) =>
            3 * A * ((d : ℝ) - potentialP u d T)) =
            (fun T => -(3 * A) * potentialP u d T + 3 * A * (d : ℝ)) := by
          funext T
          ring
        rw [hfun]
        rw [clauseStep_affine u 3 hu (-(3 * A)) (3 * A * (d : ℝ)) (potentialP u d)]
        ring
      rw [hstep]
      have hq := blockKill_nonneg u 2 T d
      have hq1 : blockKill u 2 T d ≤ 1 := blockKill_le_one (by omega) T d
      have hf : occupationReward u 2 d T ≤
          alive u T * (blockKill u 2 T d) ^ ((3 : ℝ) / 2) := by
        rw [occupationReward_three_eq_alive]
      have hpot := potential_drift hu hd T
      have hz : (d : ℝ) ^ ((2 : ℝ)⁻¹) * (d : ℝ) =
          (d : ℝ) ^ ((3 : ℝ) / 2) := by
        have h := Real.rpow_add_of_nonneg (by positivity : (0 : ℝ) ≤ d)
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (0 : ℝ) ≤ 1)
        have harg : (2 : ℝ)⁻¹ + 1 = (3 : ℝ) / 2 := by norm_num
        rw [← harg, h, Real.rpow_one]
      calc
        occupationReward u 2 d T + 3 * A * ((d : ℝ) - clauseStep u 3 (potentialP u d) T)
            ≤ alive u T * (blockKill u 2 T d) ^ ((3 : ℝ) / 2) +
                3 * A * ((d : ℝ) - clauseStep u 3 (potentialP u d) T) := by
              exact add_le_add_left hf _
        _ ≤ A * (3 * (clauseStep u 3 (potentialP u d) T - potentialP u d T) +
              (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ))) +
              3 * A * ((d : ℝ) - clauseStep u 3 (potentialP u d) T) := by
              exact add_le_add_left hpot _
        _ = 3 * A * ((d : ℝ) - potentialP u d T) +
              A * (d : ℝ) * (u : ℝ) ^ ((-3 : ℝ)) := by ring
        _ = τ T + (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) := by
          dsimp [τ, A]
          rw [hz]
        _ ≤ τ T + (if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1) := by
          simp [hord]
    · have hf : occupationReward u 2 d T ≤ 1 :=
        occupationReward_le_one (by omega : 2 ≤ 2) (by omega : 3 ≤ u) d T
      have hstep : scheduledStep u 3 ordinary mask i τ T = τ (T ∩ mask i) := by
        unfold scheduledStep
        rw [if_neg hord]
      rw [hstep]
      have hPsub : potentialP u d T ≤ potentialP u d (T ∩ mask i) := by
        exact potentialP_antitone hu (Finset.inter_subset_left : T ∩ mask i ⊆ T)
      have hdsub : (d : ℝ) - potentialP u d (T ∩ mask i) ≤ (d : ℝ) - potentialP u d T := by
        linarith
      have htmask : τ (T ∩ mask i) ≤ τ T := by
        dsimp [τ]
        exact mul_le_mul_of_nonneg_left hdsub
          (mul_nonneg (by norm_num) hA)
      calc
        occupationReward u 2 d T + τ (T ∩ mask i) ≤ 1 + τ T := add_le_add hf htmask
        _ = τ T + 1 := by ring
        _ ≤ τ T + (if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1) := by
          simp [hord]
  have hsum := markovSum_potential (scheduledStep u 3 ordinary mask)
    (scheduledStep_mono u 3 ordinary mask)
    (scheduledStep_add_const hu ordinary mask) (occupationReward u 2 d) τ hτ
    (fun i => if ordinary i then (d : ℝ) ^ ((3 : ℝ) / 2) * (u : ℝ) ^ ((-3 : ℝ)) else 1)
    hdrift L S
  nlinarith [hsum, hτ_initial]

end RandomKSAT

end

end OAI
