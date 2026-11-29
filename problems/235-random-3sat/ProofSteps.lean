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

lemma ProofSteps.occupation_reward_sharp (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.lifetime u 3 S * OAI.RandomKSAT.occupationReward u 2 d S ≤ OAI.RandomKSAT.lifetimeC 3 * (d : ℝ) ^ (3 / 2 : ℝ)
 := by
  have h := OAI.RandomKSAT.occupationReward_product (u := u) (r := 2) (d := d) (by norm_num) (by omega) hd S
  have hb : OAI.RandomKSAT.lifetimeBeta 3 = 3/2 := by
    unfold OAI.RandomKSAT.lifetimeBeta
    norm_num
  simpa [hb] using h

lemma ProofSteps.delay_sum_bound (n : ℕ) (hn : 6 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hper : ∀ i : Fin (OAI.RandomKSAT.cap n 10),
      OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 =>
        (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ)) ≤ C) :
    (∑ i : Fin (OAI.RandomKSAT.cap n 10),
      OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 =>
        (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ))) ≤ (10 * C) * (n : ℝ)
 := by
  have hstep : (∑ i : Fin (OAI.RandomKSAT.cap n 10), OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 => (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ)))
      ≤ ∑ _i : Fin (OAI.RandomKSAT.cap n 10), C :=
    Finset.sum_le_sum (fun i _ => hper i)
  have hconst : (∑ _i : Fin (OAI.RandomKSAT.cap n 10), C) = (OAI.RandomKSAT.cap n 10 : ℝ) * C := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcap : (OAI.RandomKSAT.cap n 10 : ℝ) ≤ 10 * (n : ℝ) := by
    unfold OAI.RandomKSAT.cap
    exact Nat.floor_le (by positivity)
  have hmul : (OAI.RandomKSAT.cap n 10 : ℝ) * C ≤ (10 * (n : ℝ)) * C :=
    mul_le_mul_of_nonneg_right hcap hC
  have hfin : (10 * (n : ℝ)) * C = (10 * C) * (n : ℝ) := by ring
  linarith [hstep, hconst, hmul, hfin]

lemma ProofSteps.capped_variance_from_uniform
    (C : ℝ) (hC : 0 ≤ C)
    (hper : ∀ n : ℕ, 6 ≤ n → ∀ i : Fin (OAI.RandomKSAT.cap n 10),
      OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 =>
        (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ)) ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 6 ≤ n →
      ProbabilityTheory.variance (OAI.RandomKSAT.T 10) (OAI.RandomKSAT.streamLaw n 3) ≤ D * (n : ℝ)
 := by
  refine ⟨10 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro n hn
  have homit : ProbabilityTheory.variance (OAI.RandomKSAT.T 10) (OAI.RandomKSAT.streamLaw n 3)
      ≤ ∑ i : Fin (OAI.RandomKSAT.cap n 10), OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 => (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ)) :=
    OAI.RandomKSAT.capped_coordinate_omission (n := n) (k := 3) (by omega) (10 : ℝ)
  have hsum := ProofSteps.delay_sum_bound n hn C hC (hper n hn)
  linarith

lemma ProofSteps.survival_zero (n : ℕ) : Random3Sat.survival n 0 = 1
 := by
  unfold Random3Sat.survival Random3Sat.clauseTuples
  simp
  simp [Random3Sat.Satisfiable]

lemma ProofSteps.card_properClauses (n : ℕ) (hn : 3 ≤ n) :
    (Random3Sat.properClauses n).card = 8 * n.choose 3
 := by
  skip
  simp [Random3Sat.properClauses, Random3Sat.Clause.support]
  rw [← Fintype.card_subtype (fun x : Fin n → Option Bool => ({i | x i ≠ none} : Finset (Fin n)).card = 3)]
  change Fintype.card {x : Fin n → Option Bool // (Random3Sat.Clause.support x).card = 3} = 8 * n.choose 3
  let e :
      {x : Fin n → Option Bool // (Random3Sat.Clause.support x).card = 3} ≃
        (Σ S : {S : Finset (Fin n) // S.card = 3},
          (S.1 → {b : Option Bool // b ≠ none})) :=
    { toFun := fun x =>
        ⟨⟨Random3Sat.Clause.support x.1, x.2⟩,
         fun i => ⟨x.1 i.1, (Finset.mem_filter.mp i.2).2⟩⟩
      invFun := fun y =>
        let S : Finset (Fin n) := y.1
        let f : S → {b : Option Bool // b ≠ none} := y.2
        ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else none, by
          have hsupp : Random3Sat.Clause.support
              (fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else none) = S := by
            ext i
            rw [Random3Sat.Clause.support]
            by_cases h : i ∈ S
            · simp [h, (f ⟨i, h⟩).2]
            · simp [h]
          simpa [hsupp] using y.1.2⟩
      left_inv := ?_
      right_inv := ?_ }
  rw [Fintype.card_congr e]
  rw [Fintype.card_sigma]
  trans (∑ S : {S : Finset (Fin n) // S.card = 3}, 8)
  · apply Finset.sum_congr rfl
    intro S hS
    rw [Fintype.card_fun]
    have hcardS : Fintype.card (S.1 : Type) = 3 := by
      rw [Fintype.card_coe, S.2]
    have hcardB : Fintype.card {b : Option Bool // b ≠ none} = 2 := by
      rw [Fintype.card_subtype]
      decide
    rw [hcardS, hcardB]
    norm_num
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
    simp [mul_comm]
  intro x
  apply Subtype.ext
  funext i
  dsimp only
  by_cases h : i ∈ Random3Sat.Clause.support (↑x)
  · simp [h]
  · have hx : (↑x : Fin n → Option Bool) i = none := by
      by_contra hx
      exact h (by
        rw [Random3Sat.Clause.support]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    simp [h, hx]
  intro y
  dsimp only
  rcases y with ⟨S, f⟩
  dsimp only
  apply Sigma.ext
  apply Subtype.ext
  dsimp only
  ext i
  simp only [Random3Sat.Clause.support, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ (↑S : Finset (Fin n)) <;> simp [h]
  exact (f ⟨i, h⟩).2
  apply Function.hfunext
  apply congrArg (fun s : Finset (Fin n) => ↥s)
  dsimp only
  ext i
  simp only [Random3Sat.Clause.support, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ (↑S : Finset (Fin n)) <;> simp [h]
  exact (f ⟨i, h⟩).2
  intro a a' h
  have hdom : ∀ i : Fin n,
      i ∈ Random3Sat.Clause.support
        (fun i => if h : i ∈ S.1 then (f ⟨i, h⟩).1 else none) ↔ i ∈ S.1 := by
    intro i
    simp only [Random3Sat.Clause.support, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S.1
    · have hg : (if h : i ∈ S.1 then (f ⟨i, h⟩).1 else none) ≠ none := by
        rw [dif_pos hi]
        exact (f ⟨i, hi⟩).2
      exact iff_of_true hg hi
    · have hg : (if h : i ∈ S.1 then (f ⟨i, h⟩).1 else none) = none := dif_neg hi
      exact iff_of_false (by simpa [hg]) hi
  have hval : (a : Fin n) = (a' : Fin n) :=
    (Subtype.heq_iff_coe_eq hdom).mp h
  refine (Subtype.heq_iff_coe_eq (fun _ => Iff.rfl)).mpr ?_
  dsimp only
  rw [hval, dif_pos a'.2]

lemma ProofSteps.survival_bounds (n m : ℕ) (hn : 3 ≤ n) :
    0 ≤ Random3Sat.survival n m ∧ Random3Sat.survival n m ≤ 1
 := by
  unfold Random3Sat.survival
  constructor
  · positivity
  have hp : 0 < (Random3Sat.properClauses n).card := by
    rw [ProofSteps.card_properClauses n hn]
    exact Nat.mul_pos (by norm_num) (Nat.choose_pos hn)
  have hpR : (0 : ℝ) < (Random3Sat.properClauses n).card := by exact_mod_cast hp
  rw [div_le_one (pow_pos hpR m)]
  have hnat : ({F ∈ Random3Sat.clauseTuples n m | Random3Sat.Satisfiable F}.card)
      ≤ (Random3Sat.clauseTuples n m).card := Finset.card_filter_le _ _
  have hcard : (Random3Sat.clauseTuples n m).card = (Random3Sat.properClauses n).card ^ m := by
    simp [Random3Sat.clauseTuples]
  have hnat' : ({F ∈ Random3Sat.clauseTuples n m | Random3Sat.Satisfiable F}.card)
      ≤ (Random3Sat.properClauses n).card ^ m := by
    simpa [hcard] using hnat
  exact_mod_cast hnat'

lemma ProofSteps.survival_mono (n : ℕ) (hn : 3 ≤ n) :
    ∀ m : ℕ, Random3Sat.survival n (m + 1) ≤ Random3Sat.survival n m
 := by
  intro m
  let s1 : Finset (Fin (m + 1) → Random3Sat.Clause n) :=
    (Random3Sat.clauseTuples n (m + 1)).filter fun F => Random3Sat.Satisfiable F
  let s0 : Finset (Fin m → Random3Sat.Clause n) :=
    (Random3Sat.clauseTuples n m).filter fun F => Random3Sat.Satisfiable F
  have hcard : s1.card ≤ (s0 ×ˢ (Random3Sat.properClauses n)).card := by
    refine Finset.card_le_card_of_injOn (fun F => (Fin.tail F, F 0)) ?_ ?_
    · intro F hF
      rw [Finset.mem_coe, Finset.mem_product]
      constructor
      · change Fin.tail F ∈ s0
        rw [Finset.mem_filter]
        have hF' : F ∈ s1 := hF
        dsimp only [s1] at hF'
        rw [Finset.mem_filter] at hF'
        obtain ⟨hFtuple, x, hx⟩ := hF'
        have hprop : ∀ i : Fin (m + 1), F i ∈ Random3Sat.properClauses n :=
          Fintype.mem_piFinset.mp hFtuple
        exact ⟨Fintype.mem_piFinset.mpr (fun i => hprop i.succ),
          ⟨x, fun i => hx i.succ⟩⟩
      · have hF' : F ∈ s1 := hF
        dsimp only [s1] at hF'
        rw [Finset.mem_filter] at hF'
        obtain ⟨hFtuple, _⟩ := hF'
        exact Fintype.mem_piFinset.mp hFtuple 0
    · intro F hF G hG hFG
      have htail : Fin.tail F = Fin.tail G := congrArg Prod.fst hFG
      have hzero : F 0 = G 0 := congrArg Prod.snd hFG
      calc
        F = Fin.cons (F 0) (Fin.tail F) := (Fin.cons_self_tail F).symm
        _ = Fin.cons (G 0) (Fin.tail G) := by rw [hzero, htail]
        _ = G := Fin.cons_self_tail G
  have hcard' : s1.card ≤ s0.card * (Random3Sat.properClauses n).card := by
    simpa [Finset.card_product] using hcard
  have hphi_nat : 0 < (Random3Sat.properClauses n).card := by
    rw [ProofSteps.card_properClauses n hn]
    exact Nat.mul_pos (by norm_num) (Nat.choose_pos hn)
  have hphi : (0 : ℝ) < ((Random3Sat.properClauses n).card : ℝ) := by
    exact_mod_cast hphi_nat
  have hcardR : (s1.card : ℝ) ≤ (s0.card : ℝ) * ((Random3Sat.properClauses n).card : ℝ) := by
    exact_mod_cast hcard'
  have hstep : (s1.card : ℝ) / ((Random3Sat.properClauses n).card : ℝ) ^ (m + 1)
      ≤ (s0.card : ℝ) / ((Random3Sat.properClauses n).card : ℝ) ^ m := by
    calc
      (s1.card : ℝ) / ((Random3Sat.properClauses n).card : ℝ) ^ (m + 1)
          ≤ ((s0.card : ℝ) * ((Random3Sat.properClauses n).card : ℝ))
              / ((Random3Sat.properClauses n).card : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right hcardR (pow_nonneg hphi.le _)
      _ = (s0.card : ℝ) / ((Random3Sat.properClauses n).card : ℝ) ^ m := by
        rw [pow_succ]
        field_simp [ne_of_gt hphi]
  simpa [Random3Sat.survival, s1, s0] using hstep

lemma ProofSteps.clause_unsatisfied_count (n : ℕ) (x : Fin n → Bool) :
    ((Random3Sat.properClauses n).filter fun c => ¬ c.Sat x).card = n.choose 3
 := by
  let f : Finset (Fin n) → Random3Sat.Clause n :=
    fun S i => if i ∈ S then some (Bool.not (x i)) else none
  have hf_support : ∀ S, (f S).support = S := by
    intro S
    ext i
    simp [f, Random3Sat.Clause.support]
  have hf_unsat : ∀ S : Finset (Fin n), ¬ (f S).Sat x := by
    intro S
    rintro ⟨i, hi⟩
    by_cases h : i ∈ S
    · simp [f, h] at hi
    · simp [f, h] at hi
  have hmem : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      f S ∈ (Random3Sat.properClauses n).filter (fun c => ¬ c.Sat x) := by
    intro S hS
    rw [Finset.mem_filter]
    constructor
    · simp [Random3Sat.properClauses, hf_support S, (Finset.mem_powersetCard.mp hS).2]
    · exact hf_unsat S
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun S _ => f S) hmem ?_ ?_
  · intro S1 hS1 S2 hS2 h
    rw [← hf_support S1, ← hf_support S2, h]
  · intro c hc
    refine ⟨c.support, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      constructor
      · simp
      · simpa [Random3Sat.properClauses] using (Finset.mem_filter.mp hc).1
    · funext i
      simp only [f]
      by_cases hi : i ∈ c.support
      · rw [if_pos hi]
        have hci : c i ≠ none := by simpa [Random3Sat.Clause.support] using hi
        cases hcval : c i with
        | none => exact absurd hcval hci
        | some b =>
          have hb : b = Bool.not (x i) := by
            have hnot : b ≠ x i := by
              intro hbx
              exact (Finset.mem_filter.mp hc).2 ⟨i, by rw [hcval, hbx]⟩
            cases b <;> cases hx : x i <;> simp_all
          rw [hb]
      · rw [if_neg hi]
        have hci : c i = none := by
          by_contra hne
          exact hi (by simpa [Random3Sat.Clause.support] using hne)
        rw [hci]

lemma ProofSteps.clause_satisfied_count (n : ℕ) (hn : 3 ≤ n) (x : Fin n → Bool) :
    ((Random3Sat.properClauses n).filter fun c => c.Sat x).card = 7 * n.choose 3
 := by
  have h := Finset.card_filter_add_card_filter_not (s := Random3Sat.properClauses n)
    (p := fun c : Random3Sat.Clause n => c.Sat x)
  rw [ProofSteps.clause_unsatisfied_count n x, ProofSteps.card_properClauses n hn] at h
  omega

lemma ProofSteps.clause_kill_probability (n : ℕ) (hn : 3 ≤ n) (x : Fin n → Bool) :
    (((Random3Sat.properClauses n).filter fun c => c.Sat x).card : ℝ) /
      ((Random3Sat.properClauses n).card : ℝ) = (7 / 8 : ℝ)
 := by
  have hC : (n.choose 3 : ℝ) ≠ 0 := by
    have hpos : 0 < n.choose 3 := Nat.choose_pos hn
    exact_mod_cast ne_of_gt hpos
  rw [ProofSteps.clause_satisfied_count n hn x, ProofSteps.card_properClauses n hn]
  push_cast
  field_simp

lemma ProofSteps.survival_tail (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    Random3Sat.survival n m ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m
 := by
  simp only [Random3Sat.survival, Random3Sat.clauseTuples]
  skip
  classical
  have hsub : {F ∈ Fintype.piFinset (fun _ : Fin m => Random3Sat.properClauses n) | Random3Sat.Satisfiable F}
      ⊆ (Finset.univ : Finset (Fin n → Bool)).biUnion
          (fun x => Fintype.piFinset (fun _ : Fin m => (Random3Sat.properClauses n).filter (fun c => c.Sat x))) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨hFproper, hsat⟩ := hF
    rw [Random3Sat.Satisfiable] at hsat
    obtain ⟨x, hx⟩ := hsat
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_filter]
    exact ⟨(Fintype.mem_piFinset.mp hFproper) j, hx j⟩
  skip
  have hcard : ({F ∈ Fintype.piFinset (fun _ : Fin m => Random3Sat.properClauses n) | Random3Sat.Satisfiable F}).card
      ≤ 2 ^ n * (7 * n.choose 3) ^ m := by
    calc
      ({F ∈ Fintype.piFinset (fun _ : Fin m => Random3Sat.properClauses n) | Random3Sat.Satisfiable F}).card
          ≤ ((Finset.univ : Finset (Fin n → Bool)).biUnion
              (fun x => Fintype.piFinset (fun _ : Fin m => (Random3Sat.properClauses n).filter (fun c => c.Sat x)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin n → Bool)),
            (Fintype.piFinset (fun _ : Fin m => (Random3Sat.properClauses n).filter (fun c => c.Sat x))).card :=
            Finset.card_biUnion_le
      _ = ∑ _x ∈ (Finset.univ : Finset (Fin n → Bool)), (7 * n.choose 3) ^ m := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ProofSteps.clause_satisfied_count n hn x]
      _ = 2 ^ n * (7 * n.choose 3) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hproper : ((Random3Sat.properClauses n).card : ℝ) = 8 * (n.choose 3 : ℝ) := by
    rw [ProofSteps.card_properClauses n hn]
    norm_num [Nat.cast_mul]
  have hchoose : (0 : ℝ) < (n.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have hdenpos : (0 : ℝ) < ((Random3Sat.properClauses n).card : ℝ) := by
    rw [hproper]
    positivity
  rw [div_le_iff₀ (pow_pos hdenpos m)]
  have hcardR : ({F ∈ Fintype.piFinset (fun _ : Fin m => Random3Sat.properClauses n) | Random3Sat.Satisfiable F}.card : ℝ)
      ≤ (2 : ℝ) ^ n * ((7 : ℝ) * (n.choose 3 : ℝ)) ^ m := by
    exact_mod_cast hcard
  rw [hproper]
  refine le_trans hcardR ?_
  have hpow : ((7 : ℝ) * (n.choose 3 : ℝ)) ^ m =
      (7 / 8 : ℝ) ^ m * (8 * (n.choose 3 : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpow]
  ring
  rfl

lemma ProofSteps.survival_summable (n : ℕ) (hn : 3 ≤ n) :
    Summable (fun m : ℕ => Random3Sat.survival n m)
 := by
  have hgeom : Summable (fun m : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m) := by
    exact Summable.mul_left ((2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact Summable.of_nonneg_of_le
    (fun m => (ProofSteps.survival_bounds n m hn).1)
    (fun m => ProofSteps.survival_tail n hn m) hgeom

lemma ProofSteps.weighted_survival_summable (n : ℕ) (hn : 3 ≤ n) :
    Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * Random3Sat.survival n m)
 := by
  have hbase : Summable (fun m : ℕ => (7 / 8 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : Summable (fun m : ℕ => (m : ℝ) * (7 / 8 : ℝ) ^ m) := by
    simpa [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1
        (r := (7 / 8 : ℝ)) (by norm_num))
  have hw : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * (7 / 8 : ℝ) ^ m) := by
    have h2 : Summable (fun m : ℕ => 2 * ((m : ℝ) * (7 / 8 : ℝ) ^ m)) :=
      hmul.mul_left 2
    have hone : Summable (fun m : ℕ => 1 * (7 / 8 : ℝ) ^ m) :=
      hbase.mul_left 1
    have h := h2.add hone
    convert h using 1
    ext m
    ring
  have hf : Summable (fun m : ℕ =>
      (2 * (m : ℝ) + 1) * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m)) := by
    have h := hw.mul_left ((2 : ℝ) ^ n)
    convert h using 1
    ext m
    ring
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by positivity) (ProofSteps.survival_bounds n m hn).1)
    (fun m => mul_le_mul_of_nonneg_left (ProofSteps.survival_tail n hn m) (by positivity))
    hf

lemma ProofSteps.survival_incidence (n : ℕ) (hn : 3 ≤ n) :
    (∑' m : ℕ, Random3Sat.survival n m) =
      ∑' k : ℕ, ((k : ℝ) + 1) * (Random3Sat.survival n k - Random3Sat.survival n (k + 1))
 := by
  skip
  let s : ℕ → ℝ := fun m => Random3Sat.survival n m
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (s k - s (k + 1))
  change (∑' m : ℕ, s m) = ∑' k : ℕ, a k
  have htail : ∀ m : ℕ, s m ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
    intro m
    simpa [s] using ProofSteps.survival_tail n hn m
  have hgeom : Summable (fun N : ℕ => (N : ℝ) * (7 / 8 : ℝ) ^ N) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k := 1) (r := (7 / 8 : ℝ)) (hr := by norm_num)
  have hNr : Filter.Tendsto (fun N : ℕ => (N : ℝ) * (7 / 8 : ℝ) ^ N) Filter.atTop (nhds 0) :=
    hgeom.tendsto_atTop_zero
  have hs : Summable s := by
    simpa [s] using ProofSteps.survival_summable n hn
  have hw : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * s m) := by
    simpa [s] using ProofSteps.weighted_survival_summable n hn
  have hnonneg : ∀ m : ℕ, 0 ≤ s m := fun m => (ProofSteps.survival_bounds n m hn).1
  have hmono : ∀ m : ℕ, s (m + 1) ≤ s m := by
    intro m
    simpa [s] using ProofSteps.survival_mono n hn m
  have hdiff_nonneg : ∀ k : ℕ, 0 ≤ s k - s (k + 1) := by
    intro k
    linarith [hmono k]
  have hw1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * s k) := by
    refine Summable.of_nonneg_of_le (f := fun k : ℕ => (2 * (k : ℝ) + 1) * s k) ?_ ?_ hw
    · intro k
      exact mul_nonneg (by positivity) (hnonneg k)
    · intro k
      have hk : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hk (hnonneg k)
  have ha : Summable a := by
    refine Summable.of_nonneg_of_le (f := fun k : ℕ => ((k : ℝ) + 1) * s k) ?_ ?_ hw1
    · intro k
      exact mul_nonneg (by positivity) (hdiff_nonneg k)
    · intro k
      change ((k : ℝ) + 1) * (s k - s (k + 1)) ≤ ((k : ℝ) + 1) * s k
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) (hnonneg (k + 1))]
  let b : ℕ → ℝ := fun k => -((k : ℝ) * s k)
  have hterm : ∀ k : ℕ, a k = (b (k + 1) - b k) + s k := by
    intro k
    dsimp [a, b]
    push_cast
    ring
  have hpartial : ∀ N : ℕ,
      (Finset.range N).sum a = (Finset.range N).sum s - (N : ℝ) * s N := by
    intro N
    calc
      (Finset.range N).sum a = (Finset.range N).sum (fun k => (b (k + 1) - b k) + s k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hterm k
      _ = (Finset.range N).sum (fun k => b (k + 1) - b k) + (Finset.range N).sum s := by
        rw [Finset.sum_add_distrib]
      _ = (b N - b 0) + (Finset.range N).sum s := by
        rw [Finset.sum_range_sub b N]
      _ = (Finset.range N).sum s - (N : ℝ) * s N := by
        dsimp [b]
        push_cast
        ring
  have hg : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ n * ((N : ℝ) * (7 / 8 : ℝ) ^ N)) Filter.atTop (nhds 0) := by
    simpa using hNr.const_mul ((2 : ℝ) ^ n)
  have hzero : Filter.Tendsto (fun N : ℕ => (N : ℝ) * s N) Filter.atTop (nhds 0) := by
    refine squeeze_zero ?_ ?_ hg
    · intro N
      exact mul_nonneg (by positivity) (hnonneg N)
    · intro N
      calc
        (N : ℝ) * s N ≤ (N : ℝ) * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left (htail N) (by positivity)
        _ = (2 : ℝ) ^ n * ((N : ℝ) * (7 / 8 : ℝ) ^ N) := by ring
  have hs_tend : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum s) Filter.atTop (nhds (∑' m : ℕ, s m)) :=
    hs.hasSum.tendsto_sum_nat
  have hsub := hs_tend.sub hzero
  have hmain : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum a) Filter.atTop (nhds (∑' m : ℕ, s m)) := by
    simpa [hpartial] using hsub
  have ha_tend : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum a) Filter.atTop (nhds (∑' k : ℕ, a k)) :=
    ha.hasSum.tendsto_sum_nat
  exact (tendsto_nhds_unique ha_tend hmain).symm

lemma ProofSteps.survival_mass (n : ℕ) (hn : 3 ≤ n) :
    Summable (fun k : ℕ => Random3Sat.survival n k - Random3Sat.survival n (k + 1)) ∧
      (∑' k : ℕ, (Random3Sat.survival n k - Random3Sat.survival n (k + 1))) = 1
 := by
  have hs : Summable (fun m : ℕ => Random3Sat.survival n m) := ProofSteps.survival_summable n hn
  have hs' : Summable (fun k : ℕ => Random3Sat.survival n (k+1)) := hs.comp_injective (fun a b h => Nat.succ.inj h)
  have ha : Summable (fun k : ℕ => Random3Sat.survival n k - Random3Sat.survival n (k+1)) := hs.sub hs'
  constructor
  · exact ha
  · have hpartial : ∀ N : ℕ, (Finset.range N).sum (fun k : ℕ => Random3Sat.survival n k - Random3Sat.survival n (k+1)) = Random3Sat.survival n 0 - Random3Sat.survival n N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have hlim := ha.hasSum.tendsto_sum_nat
    have hlim2 : Filter.Tendsto (fun N : ℕ => Random3Sat.survival n 0 - Random3Sat.survival n N) Filter.atTop (nhds ((Random3Sat.survival n 0) - 0)) := by
      exact tendsto_const_nhds.sub hs.tendsto_atTop_zero
    have hlim3 : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum (fun k : ℕ => Random3Sat.survival n k - Random3Sat.survival n (k+1))) Filter.atTop (nhds ((Random3Sat.survival n 0) - 0)) := by
      simpa [hpartial] using hlim2
    have hval := tendsto_nhds_unique hlim hlim3
    rw [ProofSteps.survival_zero n] at hval
    simpa using hval

lemma ProofSteps.survival_second_moment (n : ℕ) (hn : 3 ≤ n) :
    Random3Sat.expHitSq n =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ 2) * (Random3Sat.survival n k - Random3Sat.survival n (k + 1))
 := by
  have htel : ∀ (s : ℕ → ℝ) (N : ℕ),
      (Finset.range N).sum (fun k : ℕ => (((k : ℝ) + 1) ^ 2) * (s k - s (k + 1)))
        = (Finset.range N).sum (fun m : ℕ => (2 * (m : ℝ) + 1) * s m) - (N : ℝ) ^ 2 * s N := by
    intro s N
    induction N with
    | zero =>
        simp only [Finset.sum_range_zero, Nat.cast_zero, pow_two, zero_mul, sub_zero]
    | succ N ih =>
        simp only [Finset.sum_range_succ]
        rw [ih]
        push_cast
        ring
  let s : ℕ → ℝ := fun m => Random3Sat.survival n m
  let c : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * s m
  let b : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ 2) * (s k - s (k + 1))
  change Random3Sat.expHitSq n = ∑' k : ℕ, b k
  have hr : ‖(7 / 8 : ℝ)‖ < 1 := by norm_num
  have h0 : Summable (fun k : ℕ => (7 / 8 : ℝ) ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 (r := (7 / 8 : ℝ)) hr)
  have h1 : Summable (fun k : ℕ => (k : ℝ) * (7 / 8 : ℝ) ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (7 / 8 : ℝ)) hr)
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (7 / 8 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := (7 / 8 : ℝ)) hr
  have hcomb : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2) * (7 / 8 : ℝ) ^ k) := by
    have h := (h2.add (h1.mul_left 2)).add h0
    convert h using 1
    ext k
    ring
  have hsE : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2) * s k) := by
    have hf : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ k)) := by
      have h := hcomb.mul_left ((2 : ℝ) ^ n)
      convert h using 1
      ext k
      ring
    refine Summable.of_nonneg_of_le (f := fun k : ℕ => (((k : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ k)) ?_ ?_ hf
    · intro k
      exact mul_nonneg (sq_nonneg _) (ProofSteps.survival_bounds n k hn).1
    · intro k
      exact mul_le_mul_of_nonneg_left (ProofSteps.survival_tail n hn k) (sq_nonneg _)
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le (f := fun k : ℕ => (((k : ℝ) + 1) ^ 2) * s k) ?_ ?_ hsE
    · intro k
      have hm : s (k + 1) ≤ s k := by
        simpa [s] using ProofSteps.survival_mono n hn k
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm)
    · intro k
      have hle : s k - s (k + 1) ≤ s k := by
        have hsk : 0 ≤ s (k + 1) := by
          simpa [s] using (ProofSteps.survival_bounds n (k + 1) hn).1
        linarith
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hlimN : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * s N) Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (7 / 8 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      h2.tendsto_atTop_zero
    have hconst : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ N)) Filter.atTop (nhds 0) := by
      have h := hgeom.const_mul ((2 : ℝ) ^ n)
      simpa only [mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul] using h
    refine squeeze_zero ?_ ?_ hconst
    · intro N
      exact mul_nonneg (sq_nonneg _) ((ProofSteps.survival_bounds n N hn).1)
    · intro N
      exact mul_le_mul_of_nonneg_left (ProofSteps.survival_tail n hn N) (sq_nonneg _)
  have hc_sum : Summable c := by
    simpa [c, s] using ProofSteps.weighted_survival_summable n hn
  have hc_has : HasSum c (Random3Sat.expHitSq n) := by
    simpa [Random3Sat.expHitSq, c, s] using hc_sum.hasSum
  have hc_tend : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum c) Filter.atTop (nhds (Random3Sat.expHitSq n)) :=
    hc_has.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum c - (N : ℝ) ^ 2 * s N) Filter.atTop (nhds (Random3Sat.expHitSq n)) := by
    have h := hc_tend.sub hlimN
    simpa using h
  have hfun : (fun N : ℕ => (Finset.range N).sum b) = (fun N : ℕ => (Finset.range N).sum c - (N : ℝ) ^ 2 * s N) := by
    funext N
    exact htel s N
  have hb_tend : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum b) Filter.atTop (nhds (Random3Sat.expHitSq n)) := by
    rw [hfun]
    exact hsub
  have hb_has : HasSum b (∑' k : ℕ, b k) := hb_sum.hasSum
  have hb_tend2 : Filter.Tendsto (fun N : ℕ => (Finset.range N).sum b) Filter.atTop (nhds (∑' k : ℕ, b k)) :=
    hb_has.tendsto_sum_nat
  exact (tendsto_nhds_unique hb_tend2 hb_tend).symm

lemma ProofSteps.variance_tsum_identity (a : ℕ → ℝ) (ha : Summable a) (ha1 : (∑' k : ℕ, a k) = 1) (hc : Summable (fun k : ℕ => ((k : ℝ) + 1) * a k)) (hb : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * a k)) : (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) - (∑' k : ℕ, ((k : ℝ) + 1) * a k) ^ 2 = ∑' k : ℕ, a k * ((k : ℝ) + 1 - (∑' j : ℕ, ((j : ℝ) + 1) * a j)) ^ 2
 := by
  have hb_sum : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * a k) (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) := hb.hasSum
  have hc_sum : HasSum (fun k : ℕ => ((k : ℝ) + 1) * a k) (∑' k : ℕ, ((k : ℝ) + 1) * a k) := hc.hasSum
  have ha_sum : HasSum a (∑' k : ℕ, a k) := ha.hasSum
  set S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * a k with hS
  have hcomb : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * a k + (-(2 * S)) * (((k : ℝ) + 1) * a k) + S ^ 2 * a k)
      ((∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) + (-(2 * S)) * S + S ^ 2 * (∑' k : ℕ, a k)) := by
    have h1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * a k + (-(2 * S)) * (((k : ℝ) + 1) * a k))
        ((∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) + (-(2 * S)) * S) :=
      hb_sum.add (hc_sum.mul_left (-(2 * S)))
    exact h1.add (ha_sum.mul_left (S ^ 2))
  have hval : (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) + (-(2 * S)) * S + S ^ 2 * (∑' k : ℕ, a k)
      = (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) - S ^ 2 := by
    rw [ha1]
    ring
  have hfun : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * a k + (-(2 * S)) * (((k : ℝ) + 1) * a k) + S ^ 2 * a k)
      = fun k : ℕ => a k * ((k : ℝ) + 1 - S) ^ 2 := by
    funext k
    ring
  have hd : HasSum (fun k : ℕ => a k * ((k : ℝ) + 1 - S) ^ 2)
      ((∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * a k) - S ^ 2) := by
    simpa only [hfun, hval] using hcomb
  exact hd.tsum_eq.symm

lemma ProofSteps.diff_first_moment_summable (n : ℕ) (hn : 3 ≤ n) : Summable (fun k : ℕ => ((k : ℝ) + 1) * (Random3Sat.survival n k - Random3Sat.survival n (k + 1)))
 := by
  have hdiff_nonneg : ∀ k : ℕ, 0 ≤ Random3Sat.survival n k - Random3Sat.survival n (k + 1) := by
    intro k
    have h := ProofSteps.survival_mono n hn k
    linarith
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => (2 * (k : ℝ) + 1) * Random3Sat.survival n k) ?_ ?_ (ProofSteps.weighted_survival_summable n hn)
  · intro k
    exact mul_nonneg (by positivity) (hdiff_nonneg k)
  · intro k
    have hsk : 0 ≤ Random3Sat.survival n k := (ProofSteps.survival_bounds n k hn).1
    have hle : Random3Sat.survival n k - Random3Sat.survival n (k + 1) ≤ Random3Sat.survival n k := by
      have h2 := (ProofSteps.survival_bounds n (k + 1) hn).1
      linarith
    calc ((k : ℝ) + 1) * (Random3Sat.survival n k - Random3Sat.survival n (k + 1))
        ≤ ((k : ℝ) + 1) * Random3Sat.survival n k := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (2 * (k : ℝ) + 1) * Random3Sat.survival n k := by
          apply mul_le_mul_of_nonneg_right _ hsk
          push_cast
          linarith

lemma ProofSteps.diff_second_moment_summable (n : ℕ) (hn : 3 ≤ n) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (Random3Sat.survival n k - Random3Sat.survival n (k + 1)))
 := by
  have hdiff_nonneg : ∀ k : ℕ, 0 ≤ Random3Sat.survival n k - Random3Sat.survival n (k + 1) := by
    intro k
    have h := ProofSteps.survival_mono n hn k
    linarith
  have hp0 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (7 / 8 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := (7 / 8 : ℝ)) (by norm_num)
  have hp1' : Summable (fun k : ℕ => 2 * ((k : ℝ) ^ 1 * (7 / 8 : ℝ) ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (7 / 8 : ℝ)) (by norm_num)).mul_left 2
  have hp1 : Summable (fun k : ℕ => 2 * ((k : ℝ) * (7 / 8 : ℝ) ^ k)) := by
    simpa only [pow_one] using hp1'
  have hp2 : Summable (fun k : ℕ => (7 / 8 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (x := (7 / 8 : ℝ)) (by norm_num)
  have hgeo : Summable (fun k : ℕ =>
      (2 : ℝ) ^ n * ((k : ℝ) ^ 2 * (7 / 8 : ℝ) ^ k
        + (2 * ((k : ℝ) * (7 / 8 : ℝ) ^ k) + (7 / 8 : ℝ) ^ k))) :=
    (hp0.add (hp1.add hp2)).mul_left ((2 : ℝ) ^ n)
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => (2 : ℝ) ^ n * ((k : ℝ) ^ 2 * (7 / 8 : ℝ) ^ k
        + (2 * ((k : ℝ) * (7 / 8 : ℝ) ^ k) + (7 / 8 : ℝ) ^ k))) ?_ ?_ hgeo
  · intro k
    exact mul_nonneg (by positivity) (hdiff_nonneg k)
  · intro k
    have hle : Random3Sat.survival n k - Random3Sat.survival n (k + 1)
        ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ k := by
      have ht := ProofSteps.survival_tail n hn k
      have h2 := (ProofSteps.survival_bounds n (k + 1) hn).1
      linarith
    calc ((k : ℝ) + 1) ^ 2 * (Random3Sat.survival n k - Random3Sat.survival n (k + 1))
        ≤ ((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 : ℝ) ^ n * ((k : ℝ) ^ 2 * (7 / 8 : ℝ) ^ k
          + (2 * ((k : ℝ) * (7 / 8 : ℝ) ^ k) + (7 / 8 : ℝ) ^ k)) := by ring

lemma ProofSteps.var_nonneg (n : ℕ) (hn : 3 ≤ n) : 0 ≤ Random3Sat.varHit n
 := by
  unfold Random3Sat.varHit Random3Sat.expHit
  have haS := (ProofSteps.survival_mass n hn).1
  have ha1 := (ProofSteps.survival_mass n hn).2
  have hdiff_nonneg : ∀ k : ℕ, 0 ≤ Random3Sat.survival n k - Random3Sat.survival n (k + 1) := by
    intro k
    have h := ProofSteps.survival_mono n hn k
    linarith
  have hcS := ProofSteps.diff_first_moment_summable n hn
  have hbS := ProofSteps.diff_second_moment_summable n hn
  have hid := ProofSteps.variance_tsum_identity
    (fun k : ℕ => Random3Sat.survival n k - Random3Sat.survival n (k + 1)) haS ha1 hcS hbS
  rw [ProofSteps.survival_second_moment n hn, ProofSteps.survival_incidence n hn]
  rw [hid]
  exact tsum_nonneg (fun k => mul_nonneg (hdiff_nonneg k) (sq_nonneg _))

lemma ProofSteps.geom_moment_seven_eighths :
    (∑' m : ℕ, (2 * (m : ℝ) + 1) * (7 / 8 : ℝ) ^ m) = 120
 := by
  have hr : ‖(7 / 8 : ℝ)‖ < 1 := by norm_num
  have h1 : HasSum (fun m : ℕ => (m : ℝ) * (7 / 8 : ℝ) ^ m)
      ((7 / 8 : ℝ) / ((1 : ℝ) - 7 / 8) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (r := (7 / 8 : ℝ)) hr
  have h2 : HasSum (fun m : ℕ => (7 / 8 : ℝ) ^ m) (((1 : ℝ) - 7 / 8)⁻¹) :=
    hasSum_geometric_of_norm_lt_one (ξ := (7 / 8 : ℝ)) hr
  have hcomb : HasSum
      (fun m : ℕ => 2 * ((m : ℝ) * (7 / 8 : ℝ) ^ m) + (7 / 8 : ℝ) ^ m)
      (2 * ((7 / 8 : ℝ) / ((1 : ℝ) - 7 / 8) ^ 2) + (((1 : ℝ) - 7 / 8)⁻¹)) :=
    (h1.mul_left 2).add h2
  have hfun : (fun m : ℕ => 2 * ((m : ℝ) * (7 / 8 : ℝ) ^ m) + (7 / 8 : ℝ) ^ m)
      = fun m : ℕ => (2 * (m : ℝ) + 1) * (7 / 8 : ℝ) ^ m := by
    funext m
    ring
  rw [← hfun]
  rw [hcomb.tsum_eq]
  norm_num

lemma ProofSteps.cap_removal_error_bound (n : ℕ) (hn : 6 ≤ n) : Summable (fun j : ℕ => (2*(j:ℝ)+1) * Random3Sat.survival n (10*n + j)) ∧ (∑' j : ℕ, (2*(j:ℝ)+1) * Random3Sat.survival n (10*n + j)) ≤ 120 * (2*(7/8:ℝ)^10)^n
 := by
  skip
  have hr : ‖(7/8:ℝ)‖ < 1 := by norm_num
  have hcoemul : Summable (fun j : ℕ => (j:ℝ) * (7/8:ℝ)^j) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k := 1) hr)
  have hgeo : Summable (fun j : ℕ => (7/8:ℝ)^j) :=
    summable_geometric_of_norm_lt_one (R := ℝ) hr
  have hsumg : Summable (fun j : ℕ => ((2:ℝ)*(j:ℝ)+1)*(7/8:ℝ)^j) := by
    refine Summable.congr (Summable.add (Summable.mul_left (2:ℝ) hcoemul) hgeo) (fun j => ?_)
    ring
  have hterm : ∀ j : ℕ, ((2:ℝ)*(j:ℝ)+1) * Random3Sat.survival n (10*n+j) ≤ ((2:ℝ)^n * (7/8:ℝ)^(10*n)) * (((2:ℝ)*(j:ℝ)+1)*(7/8:ℝ)^j) := by
    intro j
    calc ((2:ℝ)*(j:ℝ)+1) * Random3Sat.survival n (10*n+j)
        ≤ ((2:ℝ)*(j:ℝ)+1) * ((2:ℝ)^n * (7/8:ℝ)^(10*n+j)) :=
          mul_le_mul_of_nonneg_left (ProofSteps.survival_tail n (by omega) (10*n+j)) (by positivity)
      _ = ((2:ℝ)^n * (7/8:ℝ)^(10*n)) * (((2:ℝ)*(j:ℝ)+1)*(7/8:ℝ)^j) := by rw [pow_add]; ring
  have hRsum : Summable (fun j : ℕ => ((2:ℝ)^n * (7/8:ℝ)^(10*n)) * (((2:ℝ)*(j:ℝ)+1)*(7/8:ℝ)^j)) :=
    Summable.mul_left ((2:ℝ)^n * (7/8:ℝ)^(10*n)) hsumg
  have hLsum : Summable (fun j : ℕ => ((2:ℝ)*(j:ℝ)+1) * Random3Sat.survival n (10*n+j)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) ((ProofSteps.survival_bounds n (10*n+j) (by omega)).1)) hterm hRsum
  have hmain := Summable.tsum_le_tsum hterm hLsum hRsum
  have hval : (∑' j : ℕ, ((2:ℝ)^n * (7/8:ℝ)^(10*n)) * (((2:ℝ)*(j:ℝ)+1)*(7/8:ℝ)^j)) = 120 * (2*(7/8:ℝ)^10)^n := by
    rw [tsum_mul_left, ProofSteps.geom_moment_seven_eighths]
    have hpow : (2:ℝ)^n * (7/8:ℝ)^(10*n) = (2*(7/8:ℝ)^10)^n := by
      rw [pow_mul, ← mul_pow]
    rw [hpow]
    ring
  rw [hval] at hmain
  exact ⟨hLsum, hmain⟩

lemma ProofSteps.small_n_second_moment (n : ℕ) (hn : 3 ≤ n) (hn6 : n < 6) : Random3Sat.expHitSq n ≤ 10240 * (n : ℝ)
 := by
  unfold Random3Sat.expHitSq
  have hsum := ProofSteps.weighted_survival_summable n hn
  have hgeom : Summable (fun m : ℕ => ((2:ℝ)*(m:ℝ)+1)*(7/8:ℝ)^m) := by
    have h1 : Summable (fun m : ℕ => 2 * ((m:ℝ)*(7/8:ℝ)^m)) := by
      simpa only [pow_one] using
        ((summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (7/8:ℝ)) (by norm_num)).mul_left 2)
    have h2 : Summable (fun m : ℕ => (7/8:ℝ)^m) :=
      summable_geometric_of_norm_lt_one (x := (7/8:ℝ)) (by norm_num)
    have h3 := h1.add h2
    convert h3 using 1
    funext m
    ring
  have hg : Summable (fun m : ℕ => (2:ℝ)^n * (((2:ℝ)*(m:ℝ)+1)*(7/8:ℝ)^m)) :=
    hgeom.mul_left ((2:ℝ)^n)
  have hle : ∀ m : ℕ, ((2:ℝ)*(m:ℝ)+1) * Random3Sat.survival n m ≤
      (2:ℝ)^n * (((2:ℝ)*(m:ℝ)+1)*(7/8:ℝ)^m) := by
    intro m
    have hs := ProofSteps.survival_tail n hn m
    have hc : (0:ℝ) ≤ (2:ℝ)*(m:ℝ)+1 := by positivity
    calc ((2:ℝ)*(m:ℝ)+1) * Random3Sat.survival n m
        ≤ ((2:ℝ)*(m:ℝ)+1) * ((2:ℝ)^n * (7/8:ℝ)^m) := mul_le_mul_of_nonneg_left hs hc
      _ = (2:ℝ)^n * (((2:ℝ)*(m:ℝ)+1)*(7/8:ℝ)^m) := by ring
  have hmain := Summable.tsum_le_tsum hle hsum hg
  have hgval : (∑' m : ℕ, (2:ℝ)^n * (((2:ℝ)*(m:ℝ)+1)*(7/8:ℝ)^m)) = (2:ℝ)^n * 120 := by
    rw [tsum_mul_left, ProofSteps.geom_moment_seven_eighths]
  rw [hgval] at hmain
  have hn5 : n ≤ 5 := by omega
  have hpow : (2:ℝ)^n ≤ 32 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn5
    norm_num at h
    exact h
  have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith

lemma ProofSteps.occupation_reward_eq_blockKill (u d : ℕ) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.occupationReward u 2 d S =
      if S.Nonempty then (OAI.RandomKSAT.blockKill u 2 S d) ^ (3 / 2 : ℝ) else 0
 := by
  unfold OAI.RandomKSAT.occupationReward OAI.RandomKSAT.occupationGamma OAI.RandomKSAT.lifetimeBeta
  norm_num

lemma ProofSteps.killRatio_b2_estimate (u : ℕ) (hu : 3 ≤ u) :
    ((Nat.choose 2 2 : ℝ) / (4 * (u.choose 2 : ℝ))) ^ (3 / 2 : ℝ) ≤
      (3 : ℝ) * ((Nat.choose 2 3 : ℝ) / (8 * (u.choose 3 : ℝ))) + ((u : ℝ) ^ (3 : ℕ))⁻¹
 := by
  have hc2 : (u.choose 2 : ℝ) = (u:ℝ)*((u:ℝ)-1)/2 := by
    rw [Nat.cast_choose_two]
  norm_num
  rw [hc2]
  have huR : (3:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
  have hu0 : (0:ℝ) < (u:ℝ) := by linarith
  have hu1 : (0:ℝ) < (u:ℝ) - 1 := by linarith
  have hqeq : ((↑u * (↑u - (1:ℝ)) / (2:ℝ))⁻¹ * (1 / 4 : ℝ)) = 1 / (2 * (u:ℝ) * ((u:ℝ)-1)) := by
    field_simp
    ring
  rw [hqeq]
  have hqpos : (0:ℝ) < 1 / (2 * (u:ℝ) * ((u:ℝ)-1)) := by positivity
  have hqle : 1 / (2 * (u:ℝ) * ((u:ℝ)-1)) ≤ (1/(u:ℝ))^2 := by
    field_simp
    nlinarith [huR]
  have hsqrtq : Real.sqrt (1 / (2 * (u:ℝ) * ((u:ℝ)-1))) ≤ 1/(u:ℝ) := by
    have hnonneg : (0:ℝ) ≤ 1/(u:ℝ) := by positivity
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hqle
  have hpowq : (1 / (2 * (u:ℝ) * ((u:ℝ)-1)))^(3/2:ℝ) =
      (1 / (2 * (u:ℝ) * ((u:ℝ)-1))) * Real.sqrt (1 / (2 * (u:ℝ) * ((u:ℝ)-1))) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hqpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpowq]
  calc
    _ ≤ (1/(u:ℝ))^2 * (1/(u:ℝ)) := mul_le_mul hqle hsqrtq (Real.sqrt_nonneg _) (by positivity)
    _ = ((u:ℝ)^3)⁻¹ := by ring

lemma ProofSteps.killRatio_two_rpow_le (u b : ℕ) (hbu : b ≤ u) (hu : 3 ≤ u) :
    (OAI.RandomKSAT.killRatio u b 2) ^ (3 / 2 : ℝ) ≤
      3 * OAI.RandomKSAT.killRatio u b 3 + 1 / (u : ℝ) ^ 3
 := by
  unfold OAI.RandomKSAT.killRatio
  norm_num
  have hb1 := Nat.choose_mul_succ_eq b 1
  have hb2 := Nat.choose_mul_succ_eq b 2
  have hu1 := Nat.choose_mul_succ_eq u 1
  have hu2 := Nat.choose_mul_succ_eq u 2
  have t2 := Nat.choose_two_right b
  have tu2 := Nat.choose_two_right u
  have r3 := Nat.choose_succ_right_eq b 2
  have ru3 := Nat.choose_succ_right_eq u 2
  have r1 := Nat.choose_succ_right_eq b 1
  have ru1 := Nat.choose_succ_right_eq u 1
  have hb1v : b.choose 1 = b := by norm_num
  have hu1v : u.choose 1 = u := by norm_num
  rw [hb1v] at r1
  rw [hu1v] at ru1
  norm_num at r1 ru1
  have hsmall : b ≤ 1 →
      ((b.choose 2 : ℝ) / (4 * (u.choose 2 : ℝ))) ^ (3 / 2 : ℝ) ≤
        3 * ((b.choose 3 : ℝ) / (8 * (u.choose 3 : ℝ))) + ((u : ℝ) ^ 3)⁻¹ := by
    intro hb
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl
    · simp
    · simp
      have hch : Nat.choose 1 3 = 0 := by decide
      rw [hch]
      simp only [Nat.cast_zero, zero_div, mul_zero, zero_add]
      positivity
  have hbf : (2:ℕ) ≤ b → (b.choose 2 : ℝ) = (b:ℝ)*((b:ℝ)-1)/2 := by
    intro hb2
    have hcast : ((b.choose 2 * 2 : ℕ) : ℝ) = ((b * (b - 1) : ℕ) : ℝ) := by exact_mod_cast r1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b)] at hcast
    norm_num at hcast
    linarith
  have huf : (2:ℕ) ≤ u → (u.choose 2 : ℝ) = (u:ℝ)*((u:ℝ)-1)/2 := by
    intro hu2
    have hcast : ((u.choose 2 * 2 : ℕ) : ℝ) = ((u * (u - 1) : ℕ) : ℝ) := by exact_mod_cast ru1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u)] at hcast
    norm_num at hcast
    linarith
  have hb3f : (2:ℕ) ≤ b → (b.choose 3 : ℝ) = (b:ℝ)*((b:ℝ)-1)*((b:ℝ)-2)/6 := by
    intro hb2
    have h3 := r3
    norm_num at h3
    have hcast : ((b.choose 3 * 3 : ℕ) : ℝ) = ((b.choose 2 * (b - 2) : ℕ) : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ b)] at hcast
    rw [hbf hb2] at hcast
    norm_num at hcast
    linarith
  have hu3f : (2:ℕ) ≤ u → (u.choose 3 : ℝ) = (u:ℝ)*((u:ℝ)-1)*((u:ℝ)-2)/6 := by
    intro hu2
    have h3 := ru3
    norm_num at h3
    have hcast : ((u.choose 3 * 3 : ℕ) : ℝ) = ((u.choose 2 * (u - 2) : ℕ) : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ u)] at hcast
    rw [huf hu2] at hcast
    norm_num at hcast
    linarith
  have hqform : (2:ℕ) ≤ b → (2:ℕ) ≤ u →
      (b.choose 2 : ℝ)/(4*(u.choose 2:ℝ)) = (b:ℝ)*((b:ℝ)-1)/(4*((u:ℝ)*((u:ℝ)-1))) := by
    intro hb2 hu2
    have hb1n : (b:ℝ) - 1 ≠ 0 := by
      have h2 : (2:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb2
      intro hcon
      linarith
    have hupos : (0:ℝ) < (u:ℝ) := by
      have h2 : (0:ℕ) < u := by omega
      exact_mod_cast h2
    have hu1n : (u:ℝ) - 1 ≠ 0 := by
      have h2 : (2:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu2
      intro hcon
      linarith
    rw [hbf hb2, huf hu2]
    field_simp
    try ring
  have hh3form : (3:ℕ) ≤ b → (2:ℕ) ≤ u →
      (b.choose 3 : ℝ)/(8*(u.choose 3:ℝ)) =
        (b:ℝ)*((b:ℝ)-1)*((b:ℝ)-2)/(8*((u:ℝ)*((u:ℝ)-1)*((u:ℝ)-2))) := by
    intro hb3 hu2
    have hb1n : (b:ℝ) - 1 ≠ 0 := by
      have h2 : (3:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb3
      intro hcon
      linarith
    have hb2n : (b:ℝ) - 2 ≠ 0 := by
      have h2 : (3:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb3
      intro hcon
      linarith
    have hupos : (0:ℝ) < (u:ℝ) := by
      have h2 : (0:ℕ) < u := by omega
      exact_mod_cast h2
    have hu1n : (u:ℝ) - 1 ≠ 0 := by
      have h2 : (2:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu2
      intro hcon
      linarith
    have hu2n : (u:ℝ) - 2 ≠ 0 := by
      have h2 : (3:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
      intro hcon
      linarith
    have hb2le : (2:ℕ) ≤ b := by omega
    rw [hb3f hb2le, hu3f hu2]
    field_simp
    try ring
  have hqpos : (2:ℕ) ≤ b → (2:ℕ) ≤ u → (0:ℝ) < (b.choose 2 : ℝ)/(4*(u.choose 2:ℝ)) := by
    intro hb2 hu2
    have hbpos : (0:ℝ) < (b:ℝ) := by
      have h : (0:ℕ) < b := by omega
      exact_mod_cast h
    have hbgt : (1:ℝ) < (b:ℝ) := by
      have h : (2:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb2
      linarith
    have hupos : (0:ℝ) < (u:ℝ) := by
      have h : (0:ℕ) < u := by omega
      exact_mod_cast h
    have hugt : (1:ℝ) < (u:ℝ) := by
      have h : (2:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu2
      linarith
    rw [hqform hb2 hu2]
    apply div_pos
    · exact mul_pos hbpos (by linarith)
    · exact mul_pos (by norm_num) (mul_pos hupos (by linarith))
  have hpow : (2:ℕ) ≤ b → (2:ℕ) ≤ u →
      ((b.choose 2 : ℝ)/(4*(u.choose 2:ℝ)))^(3/2:ℝ)
        = ((b.choose 2 : ℝ)/(4*(u.choose 2:ℝ))) * Real.sqrt ((b.choose 2 : ℝ)/(4*(u.choose 2:ℝ))) := by
    intro hb2 hu2
    have hq := hqpos hb2 hu2
    have h32 : (3/2:ℝ) = 1 + 1/2 := by norm_num
    rw [h32, Real.rpow_add hq, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hqle : (2:ℕ) ≤ b → (2:ℕ) ≤ u →
      (b.choose 2 : ℝ)/(4*(u.choose 2:ℝ)) ≤ ((b:ℝ)/(2*(u:ℝ)))^2 := by
    intro hb2 hu2
    have hbpos : (0:ℝ) < (b:ℝ) := by
      have h : (0:ℕ) < b := by omega
      exact_mod_cast h
    have hupos : (0:ℝ) < (u:ℝ) := by
      have h : (0:ℕ) < u := by omega
      exact_mod_cast h
    have hu1pos : (0:ℝ) < (u:ℝ) - 1 := by
      have h : (2:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu2
      linarith
    have hbuR : (b:ℝ) ≤ (u:ℝ) := by exact_mod_cast hbu
    rw [hqform hb2 hu2]
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hbpos.le hupos.le) (sub_nonneg.mpr hbuR)]
  have hsqrt : (2:ℕ) ≤ b → (2:ℕ) ≤ u →
      Real.sqrt ((b.choose 2 : ℝ)/(4*(u.choose 2:ℝ))) ≤ (b:ℝ)/(2*(u:ℝ)) := by
    intro hb2 hu2
    have hbpos : (0:ℝ) < (b:ℝ) := by
      have h : (0:ℕ) < b := by omega
      exact_mod_cast h
    have hupos : (0:ℝ) < (u:ℝ) := by
      have h : (0:ℕ) < u := by omega
      exact_mod_cast h
    have hbnu : (0:ℝ) ≤ (b:ℝ)/(2*(u:ℝ)) := by
      apply div_nonneg hbpos.le
      linarith
    rw [← Real.sqrt_sq hbnu]
    exact Real.sqrt_le_sqrt (hqle hb2 hu2)
  have hcross3 : (3:ℕ) ≤ b → (2:ℕ) ≤ u →
      (b:ℝ)^2*((b:ℝ)-1)/(8*(u:ℝ)^2*((u:ℝ)-1)) ≤
        3*((b:ℝ)*((b:ℝ)-1)*((b:ℝ)-2)/(8*((u:ℝ)*((u:ℝ)-1)*((u:ℝ)-2)))) := by
    intro hb3 hu2
    have hbR : (3:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb3
    have hb1 : (0:ℝ) ≤ (b:ℝ) - 1 := by linarith
    have hbuR : (b:ℝ) ≤ (u:ℝ) := by exact_mod_cast hbu
    have hu3R : (3:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
    have hu0 : (0:ℝ) < (u:ℝ) := by linarith
    have hu1 : (0:ℝ) < (u:ℝ) - 1 := by linarith
    have hu2p : (0:ℝ) < (u:ℝ) - 2 := by linarith
    have hB : (0:ℝ) < 8*(u:ℝ)^2*((u:ℝ)-1) := by positivity
    have hkey : 3*((b:ℝ)*((b:ℝ)-1)*((b:ℝ)-2)/(8*((u:ℝ)*((u:ℝ)-1)*((u:ℝ)-2))))*(8*(u:ℝ)^2*((u:ℝ)-1))
        = 3*(b:ℝ)*((b:ℝ)-1)*((b:ℝ)-2)*(u:ℝ)/((u:ℝ)-2) := by
      field_simp
      try ring
    rw [div_le_iff₀ hB, hkey, le_div_iff₀ hu2p]
    have hsum : (0:ℝ) ≤ (u:ℝ)*((b:ℝ)-3) + (b:ℝ) := by
      have hprod : (0:ℝ) ≤ (u:ℝ)*((b:ℝ)-3) := mul_nonneg hu0.le (by linarith)
      linarith
    have hfac : (0:ℝ) ≤ (b:ℝ)*((b:ℝ)-1)*((u:ℝ)*(b:ℝ) - 3*(u:ℝ) + (b:ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) hb1) (by linarith)
    nlinarith [hfac]
  skip
  by_cases hbsmall : b ≤ 1
  · exact hsmall hbsmall
  have hbge2 : 2 ≤ b := by omega
  by_cases hbeq : b = 2
  · subst b
    exact ProofSteps.killRatio_b2_estimate u hu
  have hbge3 : 3 ≤ b := by omega
  have huge2 : 2 ≤ u := by omega
  rw [hpow hbge2 huge2]
  have hmul := mul_le_mul_of_nonneg_left (hsqrt hbge2 huge2) (hqpos hbge2 huge2).le
  have hproduct : (b.choose 2 : ℝ) / (4 * (u.choose 2 : ℝ)) * ((b:ℝ)/(2*(u:ℝ))) =
      (b:ℝ)^2*((b:ℝ)-1)/(8*(u:ℝ)^2*((u:ℝ)-1)) := by
    rw [hqform hbge2 huge2]
    field_simp
    ring
  rw [hproduct] at hmul
  have hcomp := hmul.trans (hcross3 hbge3 huge2)
  rw [← hh3form hbge3 huge2] at hcomp
  exact hcomp.trans (le_add_of_nonneg_right (by positivity))

lemma ProofSteps.delay_eq_sum_indicator (n L : ℕ) (i : Fin L)
    (cs : Fin L → OAI.RandomKSAT.Clause n 3) :
    OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs =
      ∑ m : Fin L,
        @ite ℝ
          ((∃ a : OAI.RandomKSAT.Assignment n,
              ∀ j : Fin L, j.val < m.val → j ≠ i → OAI.RandomKSAT.Satisfies (cs j) a)
            ∧ ¬ OAI.RandomKSAT.finiteSAT cs m.val)
          (Classical.propDecidable _) (1 : ℝ) 0
 := by
  unfold OAI.RandomKSAT.omittedTime OAI.RandomKSAT.finiteTime
  unfold OAI.RandomKSAT.finiteSAT
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  by_cases hQ : ∃ a : OAI.RandomKSAT.Assignment n, ∀ j : Fin L, j.val < m.val → OAI.RandomKSAT.Satisfies (cs j) a
  · have hP : ∃ a : OAI.RandomKSAT.Assignment n, ∀ j : Fin L, j.val < m.val → j ≠ i → OAI.RandomKSAT.Satisfies (cs j) a :=
      Exists.elim hQ (fun a ha => ⟨a, fun j hj _ => ha j hj⟩)
    rw [if_pos hP, if_pos hQ, if_neg (fun h => h.2 hQ)]
    norm_num
  · by_cases hP : ∃ a : OAI.RandomKSAT.Assignment n, ∀ j : Fin L, j.val < m.val → j ≠ i → OAI.RandomKSAT.Satisfies (cs j) a
    · rw [if_pos hP, if_neg hQ, if_pos ⟨hP, hQ⟩]
      norm_num
    · rw [if_neg hP, if_neg hQ, if_neg (fun h => hP h.1)]
      norm_num

lemma ProofSteps.delay_sq_le_cap_sq (n : ℕ) (hn : 6 ≤ n) (i : Fin (OAI.RandomKSAT.cap n 10)) (cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3) : (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ) ≤ (OAI.RandomKSAT.cap n 10 : ℝ) ^ (2 : ℕ)
 := by
  classical
  have hdelay := ProofSteps.delay_eq_sum_indicator n (OAI.RandomKSAT.cap n 10) i cs
  have hnn : 0 ≤ OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs := by
    rw [hdelay]
    exact Finset.sum_nonneg (fun m _ => by split_ifs <;> norm_num)
  have hle : OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs ≤ (OAI.RandomKSAT.cap n 10 : ℝ) := by
    rw [hdelay]
    rw [show (OAI.RandomKSAT.cap n 10 : ℝ) = ∑ _m : Fin (OAI.RandomKSAT.cap n 10), (1:ℝ) by simp]
    apply Finset.sum_le_sum
    intro m _
    split_ifs <;> norm_num
  exact pow_le_pow_left₀ hnn hle 2

lemma ProofSteps.Pd_bounds :
    ∀ (u d : ℕ), 3 ≤ u → 1 ≤ d → ∀ S : Finset (OAI.RandomKSAT.Assignment u),
      0 ≤ (Finset.sum (Finset.range d) (fun j => OAI.RandomKSAT.blockKill u 2 S j)) ∧
      (Finset.sum (Finset.range d) (fun j => OAI.RandomKSAT.blockKill u 2 S j)) ≤ (d : ℝ)
 := by
  intro u d hu hd S
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    exact ENNReal.toReal_nonneg
  · calc (Finset.sum (Finset.range d) (fun j => OAI.RandomKSAT.blockKill u 2 S j))
        ≤ Finset.sum (Finset.range d) (fun j => (1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact OAI.RandomKSAT.blockKill_le_one (show 2 ≤ u by omega) S j
      _ = (d : ℝ) := by simp

lemma ProofSteps.blockKill_zero :
    ∀ (u s : ℕ), s ≤ u → ∀ S : Finset (OAI.RandomKSAT.Assignment u),
      OAI.RandomKSAT.blockKill u s S 0 = if S.Nonempty then 0 else 1
 := by
  intro u s hs S
  rw [OAI.RandomKSAT.blockKill_iterate hs S 0]
  by_cases h : S.Nonempty <;> simp [OAI.RandomKSAT.alive, h]

lemma ProofSteps.blockKill_succ_ge :
    ∀ (u s : ℕ), s ≤ u → ∀ (S : Finset (OAI.RandomKSAT.Assignment u)) (j : ℕ),
      OAI.RandomKSAT.blockKill u s S j ≤ OAI.RandomKSAT.blockKill u s S (j + 1)
 := by
  intro u s hs S j
  exact OAI.RandomKSAT.blockKill_mono_length hs S (Nat.le_succ j)

lemma ProofSteps.blockKill_power_sum :
    ∀ (u d : ℕ), 2 ≤ u → 1 ≤ d → ∀ S : Finset (OAI.RandomKSAT.Assignment u), S.Nonempty →
      OAI.RandomKSAT.blockKill u 2 S d ^ (3 / 2 : ℝ) ≤
        (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
          ∑ j ∈ Finset.range d,
            (OAI.RandomKSAT.blockKill u 2 S (j + 1) - OAI.RandomKSAT.blockKill u 2 S j) ^ (3 / 2 : ℝ)
 := by
  intro u d hu hd S hS
  have hstep : ∀ j : ℕ, OAI.RandomKSAT.blockKill u 2 S j ≤ OAI.RandomKSAT.blockKill u 2 S (j + 1) :=
    fun j => ProofSteps.blockKill_succ_ge u 2 hu S j
  have hΔ : ∀ j ∈ Finset.range d, (0:ℝ) ≤ OAI.RandomKSAT.blockKill u 2 S (j + 1) - OAI.RandomKSAT.blockKill u 2 S j :=
    fun j _ => sub_nonneg.mpr (hstep j)
  have hsum : ∑ j ∈ Finset.range d, (OAI.RandomKSAT.blockKill u 2 S (j + 1) - OAI.RandomKSAT.blockKill u 2 S j) = OAI.RandomKSAT.blockKill u 2 S d := by
    rw [Finset.sum_range_sub]
    have h0 : OAI.RandomKSAT.blockKill u 2 S 0 = 0 := by
      rw [ProofSteps.blockKill_zero u 2 hu S, if_pos hS]
    rw [h0, sub_zero]
  have hkey := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.range d)
      (f := fun j => OAI.RandomKSAT.blockKill u 2 S (j + 1) - OAI.RandomKSAT.blockKill u 2 S j) (p := (3 / 2 : ℝ)) (by norm_num)
  have hs1 : (∑ i ∈ Finset.range d, |OAI.RandomKSAT.blockKill u 2 S (i + 1) - OAI.RandomKSAT.blockKill u 2 S i|)
      = ∑ i ∈ Finset.range d, (OAI.RandomKSAT.blockKill u 2 S (i + 1) - OAI.RandomKSAT.blockKill u 2 S i) :=
    Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hΔ i hi))
  have hs2 : (∑ i ∈ Finset.range d, |OAI.RandomKSAT.blockKill u 2 S (i + 1) - OAI.RandomKSAT.blockKill u 2 S i| ^ (3 / 2 : ℝ))
      = ∑ i ∈ Finset.range d, (OAI.RandomKSAT.blockKill u 2 S (i + 1) - OAI.RandomKSAT.blockKill u 2 S i) ^ (3 / 2 : ℝ) :=
    Finset.sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hΔ i hi)])
  rw [hs1, hs2, hsum] at hkey
  rw [Finset.card_range] at hkey
  exact hkey

lemma ProofSteps.duration_pivot_rpow (L K d p : ℝ) (hK : 0 ≤ K) (hd : 0 ≤ d) (hp : 0 < p) :
    min L (K * d ^ (3 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ)) * p ^ 3 ≤
      K * d ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ)
 := by
  have hp3 : (0 : ℝ) ≤ p ^ 3 := by positivity
  have h1 : min L (K * d ^ (3 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ)) * p ^ 3
      ≤ (K * d ^ (3 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ)) * p ^ 3 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hp3
  refine h1.trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast p 3, ← Real.rpow_add hp]
  congr 1
  norm_num

lemma ProofSteps.sum_duration_pivot_le {ι : Type*} (s : Finset ι)
    (L K d : ℝ) (p : ι → ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hp : ∀ m ∈ s, 0 ≤ p m)
    (hocc : ∑ m ∈ s, (p m) ^ (3 / 2 : ℝ) ≤ K * d ^ (3 / 2 : ℝ)) :
    ∑ m ∈ s, min L (K * d ^ (3 / 2 : ℝ) * (p m) ^ (-(3 / 2) : ℝ)) * (p m) ^ 3
      ≤ K * d ^ (3 / 2 : ℝ) * (K * d ^ (3 / 2 : ℝ))
 := by
  have hKd : 0 ≤ K * d ^ (3 / 2 : ℝ) :=
    mul_nonneg hK (Real.rpow_nonneg hd _)
  have hterm : ∀ m ∈ s,
      min L (K * d ^ (3 / 2 : ℝ) * p m ^ (-(3 / 2) : ℝ)) * (p m) ^ 3
        ≤ K * d ^ (3 / 2 : ℝ) * (p m) ^ (3 / 2 : ℝ) := by
    intro m hm
    rcases eq_or_lt_of_le (hp m hm) with h0 | hpos
    · rw [← h0]
      have hz : (0 : ℝ) ^ (-(3 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have hz32 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have hmin : min L (K * d ^ (3 / 2 : ℝ) * (0 : ℝ) ^ (-(3 / 2) : ℝ)) = 0 := by
        rw [hz, mul_zero]
        exact min_eq_right hL
      rw [hmin]
      simp [hz32]
    · exact ProofSteps.duration_pivot_rpow L K d (p m) hK hd hpos
  calc ∑ m ∈ s, min L (K * d ^ (3 / 2 : ℝ) * p m ^ (-(3 / 2) : ℝ)) * (p m) ^ 3
      ≤ ∑ m ∈ s, K * d ^ (3 / 2 : ℝ) * (p m) ^ (3 / 2 : ℝ) := Finset.sum_le_sum hterm
    _ = K * d ^ (3 / 2 : ℝ) * ∑ m ∈ s, (p m) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ K * d ^ (3 / 2 : ℝ) * (K * d ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hocc hKd

lemma ProofSteps.blockKill_increment_zero_rpow_le (u : ℕ) (hu : 3 ≤ u)
    (S : Finset (OAI.RandomKSAT.Assignment u)) (hS : S.Nonempty) :
    (OAI.RandomKSAT.blockKill u 2 S 1 - OAI.RandomKSAT.blockKill u 2 S 0) ^ (3 / 2 : ℝ) ≤
      3 * OAI.RandomKSAT.blockKill u 3 S 1 + 1 / (u : ℝ) ^ 3
 := by
  have h2u : 2 ≤ u := by omega
  have h0 : OAI.RandomKSAT.blockKill u 2 S 0 = 0 := by
    rw [ProofSteps.blockKill_zero u 2 h2u S]
    simp [hS]
  have h1 : OAI.RandomKSAT.blockKill u 2 S 1 =
      OAI.RandomKSAT.killRatio u (OAI.RandomKSAT.frozen S).card 2 :=
    OAI.RandomKSAT.blockKill_one (u := u) (s := 2) (S := S) h2u hS
  have h3 : OAI.RandomKSAT.blockKill u 3 S 1 =
      OAI.RandomKSAT.killRatio u (OAI.RandomKSAT.frozen S).card 3 :=
    OAI.RandomKSAT.blockKill_one (u := u) (s := 3) (S := S) hu hS
  have hbu : (OAI.RandomKSAT.frozen S).card ≤ u := by
    simpa using Finset.card_le_univ (OAI.RandomKSAT.frozen S)
  rw [h0, h1, h3, sub_zero]
  exact ProofSteps.killRatio_two_rpow_le u (OAI.RandomKSAT.frozen S).card hbu hu

lemma ProofSteps.residual_filter_commute {u s j : ℕ} (S : Finset (OAI.RandomKSAT.Assignment u)) (a : Fin j → OAI.RandomKSAT.Clause u s) (b : OAI.RandomKSAT.Clause u s) [DecidablePred (OAI.RandomKSAT.Satisfies b)] : OAI.RandomKSAT.residual (S.filter (OAI.RandomKSAT.Satisfies b)) a = (OAI.RandomKSAT.residual S a).filter (OAI.RandomKSAT.Satisfies b)
 := by
  classical
   ext x
   simp [OAI.RandomKSAT.residual]
   constructor
   · rintro ⟨⟨hs,hb⟩,ha⟩
     exact ⟨⟨hs,ha⟩,hb⟩
   · rintro ⟨⟨hs,ha⟩,hb⟩
     exact ⟨⟨hs,hb⟩,ha⟩

lemma ProofSteps.favg_rpow_three_halves_jensen {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : (OAI.RandomKSAT.favg f) ^ (3 / 2 : ℝ) ≤ OAI.RandomKSAT.favg (fun a => f a ^ (3 / 2 : ℝ))
 := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (3 / 2 : ℝ)) := convexOn_rpow (by norm_num)
  unfold OAI.RandomKSAT.favg
  have hj := hconv.map_centerMass_le (t := Finset.univ) (w := fun _ : α => (1 : ℝ)) (p := f)
  have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : α => (Fintype.card α : ℝ)⁻¹) f
    (fun _ _ => by positivity) (by simp [hc]) (fun x _ => hf x) hp
  simpa only [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv, mul_comm] using h

lemma ProofSteps.blockKill_zero_baseline (u : ℕ) (T : Finset (OAI.RandomKSAT.Assignment u)) (hu : 2 ≤ u) : OAI.RandomKSAT.blockKill u 2 T 0 = if T.Nonempty then (0 : ℝ) else 1
 := by
  rw [OAI.RandomKSAT.blockKill_favg (k := 2) (t := 0) hu T]
  by_cases hT : T.Nonempty <;> simp [hT, OAI.RandomKSAT.favg, OAI.RandomKSAT.residual]

lemma ProofSteps.blockKill_increment_jensen_bridge (u j : ℕ) (hu : 2 ≤ u) (S : Finset (OAI.RandomKSAT.Assignment u)) :
  (OAI.RandomKSAT.favg (fun cs : Fin j → OAI.RandomKSAT.Clause u 2 =>
    OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 1 -
      OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 0)) ^ (3 / 2 : ℝ) ≤
    OAI.RandomKSAT.favg (fun cs : Fin j → OAI.RandomKSAT.Clause u 2 =>
      (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 1 -
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 0) ^ (3 / 2 : ℝ))
 := by
  classical
  haveI : Nonempty (Fin j → OAI.RandomKSAT.Clause u 2) :=
    ⟨fun _ => Classical.choice (OAI.RandomKSAT.clause_nonempty u 2 hu)⟩
  have hf : ∀ cs : Fin j → OAI.RandomKSAT.Clause u 2,
      0 ≤ OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 1 -
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S cs) 0 := by
    intro cs
    exact sub_nonneg.mpr
      (ProofSteps.blockKill_succ_ge (u := u) (s := 2)
        (S := OAI.RandomKSAT.residual S cs) (j := 0) hu)
  exact ProofSteps.favg_rpow_three_halves_jensen _ hf

lemma ProofSteps.blockKill_one_clause_average (u k : ℕ) (hk : k ≤ u) (T : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.blockKill u k T 1 = OAI.RandomKSAT.favg (fun b : OAI.RandomKSAT.Clause u k => if ¬ (@Finset.filter _ (OAI.RandomKSAT.Satisfies b) (fun z => Classical.propDecidable (OAI.RandomKSAT.Satisfies b z)) T).Nonempty then (1 : ℝ) else 0)
 := by
  classical
  rw [OAI.RandomKSAT.blockKill_favg (k := k) (t := 1) hk T]
  unfold OAI.RandomKSAT.favg
  let e : (Fin 1 → OAI.RandomKSAT.Clause u k) ≃ OAI.RandomKSAT.Clause u k :=
    Equiv.piUnique (fun _ : Fin 1 => OAI.RandomKSAT.Clause u k)
  have hcard : (Fintype.card (Fin 1 → OAI.RandomKSAT.Clause u k) : ℝ) =
      (Fintype.card (OAI.RandomKSAT.Clause u k) : ℝ) := by
    exact_mod_cast Fintype.card_congr e
  rw [hcard]
  congr 1
  apply Fintype.sum_equiv e
  intro cs
  have hcs : cs = fun _ : Fin 1 => cs 0 := by
    funext index
    fin_cases index <;> rfl
  have hres (b : OAI.RandomKSAT.Clause u k) :
      OAI.RandomKSAT.residual T (fun _ : Fin 1 => b) = T.filter (OAI.RandomKSAT.Satisfies b) := by
    ext assignment
    simp [OAI.RandomKSAT.residual]
  rw [hcs, hres]
  simp [e]

lemma ProofSteps.blockKill_increment_rpow_le :
    ∀ (u j : ℕ), 3 ≤ u → ∀ S : Finset (OAI.RandomKSAT.Assignment u), S.Nonempty →
      (OAI.RandomKSAT.blockKill u 2 S (j + 1) - OAI.RandomKSAT.blockKill u 2 S j) ^ (3 / 2 : ℝ) ≤
        3 * (OAI.RandomKSAT.clauseStep u 3 (fun T => OAI.RandomKSAT.blockKill u 2 T j) S -
          OAI.RandomKSAT.blockKill u 2 S j) + 1 / (u : ℝ) ^ 3
 := by
  intro u j hu S hS
  have h2 := OAI.RandomKSAT.blockKill_favg (k := 2) (t := j) (by omega) S
  have h3 := OAI.RandomKSAT.blockKill_favg (k := 3) (t := j) (by omega) S
  have hz := @ProofSteps.blockKill_increment_zero_rpow_le
  let e : ((Fin j → OAI.RandomKSAT.Clause u 2) × OAI.RandomKSAT.Clause u 2) ≃ (Fin (j + 1) → OAI.RandomKSAT.Clause u 2) := (Equiv.prodComm (Fin j → OAI.RandomKSAT.Clause u 2) (OAI.RandomKSAT.Clause u 2)).trans (Fin.consEquiv (fun _ : Fin (j + 1) => OAI.RandomKSAT.Clause u 2))
  rw [OAI.RandomKSAT.blockKill_favg (k := 2) (t := j + 1) (by omega) S, h2]
  rw [← OAI.RandomKSAT.favg_equiv e (fun cs : Fin (j + 1) → OAI.RandomKSAT.Clause u 2 => if ¬(OAI.RandomKSAT.residual S cs).Nonempty then (1 : ℝ) else 0)]
  rw [OAI.RandomKSAT.favg_prod]
  simp [e, OAI.RandomKSAT.residual_cons]
  simp [Fin.consEquiv, OAI.RandomKSAT.residual_cons]
  classical
  have hr (a : Fin j → OAI.RandomKSAT.Clause u 2) (b : OAI.RandomKSAT.Clause u 2) : OAI.RandomKSAT.residual (S.filter (OAI.RandomKSAT.Satisfies b)) a = (OAI.RandomKSAT.residual S a).filter (OAI.RandomKSAT.Satisfies b) := by
    ext x
    simp [OAI.RandomKSAT.residual, Finset.mem_filter, and_assoc, and_left_comm, and_comm]
  simp_rw [hr]
  letI : Nonempty (OAI.RandomKSAT.Clause u 2) := OAI.RandomKSAT.clause_nonempty u 2 (by omega)
  letI : Nonempty (Fin j → OAI.RandomKSAT.Clause u 2) := inferInstance
  have hres0 (cs : Fin 0 → OAI.RandomKSAT.Clause u 2) : OAI.RandomKSAT.residual S cs = S := by
    ext x
    simp [OAI.RandomKSAT.residual]
  have hkill0 (T : Finset (OAI.RandomKSAT.Assignment u)) : OAI.RandomKSAT.blockKill u 2 T 0 = if T.Nonempty then (0 : ℝ) else 1 := by
    rw [OAI.RandomKSAT.blockKill_favg (k := 2) (t := 0) (by omega) T]
    by_cases hT : T.Nonempty <;> simp [hT, OAI.RandomKSAT.favg, OAI.RandomKSAT.residual]
  have hpoint (a : Fin j → OAI.RandomKSAT.Clause u 2) (ha : (OAI.RandomKSAT.residual S a).Nonempty) : (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 - OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ) ≤ 3 * OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 + 1 / (u : ℝ)^3 := by
    exact hz u hu (OAI.RandomKSAT.residual S a) ha
  have hpos : 0 ≤ OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 => if (OAI.RandomKSAT.residual S a).Nonempty then (1 : ℝ) else (0 : ℝ)) := by
    have hm : OAI.RandomKSAT.favg (fun _ : Fin j → OAI.RandomKSAT.Clause u 2 => (0 : ℝ)) ≤ OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 => if (OAI.RandomKSAT.residual S a).Nonempty then (1 : ℝ) else (0 : ℝ)) := by
      apply OAI.RandomKSAT.favg_mono
      intro a
      split_ifs <;> positivity
    rw [OAI.RandomKSAT.favg_const] at hm
    exact hm
  have hpred (a : Fin j → OAI.RandomKSAT.Clause u 2) (b : OAI.RandomKSAT.Clause u 2) :
      (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a) = ∅) ↔
        ¬ (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a)).Nonempty := by
    simp
  letI : Nonempty (OAI.RandomKSAT.Clause u 3) := OAI.RandomKSAT.clause_nonempty u 3 (by omega)
  have hn3 (T : Finset (OAI.RandomKSAT.Assignment u)) : 0 ≤ OAI.RandomKSAT.blockKill u 3 T 1 := by
    rw [OAI.RandomKSAT.blockKill_favg (k := 3) (t := 1) (by omega)]
    have hm : OAI.RandomKSAT.favg (fun _ : Fin 1 → OAI.RandomKSAT.Clause u 3 => (0 : ℝ)) ≤
        OAI.RandomKSAT.favg (fun cs : Fin 1 → OAI.RandomKSAT.Clause u 3 =>
          if ¬(OAI.RandomKSAT.residual T cs).Nonempty then (1 : ℝ) else 0) := by
      apply OAI.RandomKSAT.favg_mono
      intro cs
      split_ifs <;> positivity
    rw [OAI.RandomKSAT.favg_const] at hm
    exact hm
  have hpoint_nonempty (a : Fin j → OAI.RandomKSAT.Clause u 2)
      (ha : (OAI.RandomKSAT.residual S a).Nonempty) :
      (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 -
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ) ≤
        3 * OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 +
          (((u : ℝ) ^ (3 : ℕ)))⁻¹ := by
    simpa [one_div] using hpoint a ha
  have hkill_empty (T : Finset (OAI.RandomKSAT.Assignment u)) (hT : T = ∅) :
      OAI.RandomKSAT.blockKill u 2 T 1 = 1 := by
    rw [OAI.RandomKSAT.blockKill_favg (k := 2) (t := 1) (by omega)]
    have hval (cs : Fin 1 → OAI.RandomKSAT.Clause u 2) :
        (if ¬ (OAI.RandomKSAT.residual T cs).Nonempty then (1 : ℝ) else 0) = 1 := by
      have hr : OAI.RandomKSAT.residual T cs = ∅ := by
        simp [hT, OAI.RandomKSAT.residual]
      simp [hr]
    simp_rw [hval, OAI.RandomKSAT.favg_const]
  have hpoint_empty (a : Fin j → OAI.RandomKSAT.Clause u 2)
      (ha : ¬ (OAI.RandomKSAT.residual S a).Nonempty) :
      (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 -
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ) ≤
        3 * OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 +
          (((u : ℝ) ^ (3 : ℕ)))⁻¹ := by
    have he : OAI.RandomKSAT.residual S a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    rw [hkill_empty (OAI.RandomKSAT.residual S a) he, hkill0, if_neg ha]
    norm_num
    have hn := hn3 (OAI.RandomKSAT.residual S a)
    positivity
  have hres1 (T : Finset (OAI.RandomKSAT.Assignment u)) (b : OAI.RandomKSAT.Clause u 2) :
      OAI.RandomKSAT.residual T (fun _ : Fin 1 => b) = T.filter (OAI.RandomKSAT.Satisfies b) := by
    ext x
    simp [OAI.RandomKSAT.residual]
  classical
  have h1 (a : Fin j → OAI.RandomKSAT.Clause u 2) (b : OAI.RandomKSAT.Clause u 2) :
      (if (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a)) = ∅ then (1 : ℝ) else 0) =
        (if ¬ (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a)).Nonempty then (1 : ℝ) else 0) := by
    by_cases hempty : (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a)) = ∅
    · simp [hempty]
    · have hnonempty : (Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S a)).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      simp [hempty, hnonempty]
  simp_rw [h1]
  unfold OAI.RandomKSAT.clauseStep
  dsimp only []
  have hmean :
      OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 =>
        (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 -
          OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ)) ≤
      OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 =>
        3 * OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 +
          (((u : ℝ) ^ (3 : ℕ)))⁻¹) := by
    apply OAI.RandomKSAT.favg_mono
    intro a
    by_cases ha : (OAI.RandomKSAT.residual S a).Nonempty
    · exact hpoint_nonempty a ha
    · exact hpoint_empty a ha
  have hJ := ProofSteps.favg_rpow_three_halves_jensen
    (fun a : Fin j → OAI.RandomKSAT.Clause u 2 =>
      OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 -
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0)
    (by
      intro a
      by_cases ha : (OAI.RandomKSAT.residual S a).Nonempty
      · rw [hkill0]
        have hn : 0 ≤ OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 := by
          rw [OAI.RandomKSAT.blockKill_favg (k := 2) (t := 1) (by omega)]
          have hm : OAI.RandomKSAT.favg (fun _ : Fin 1 → OAI.RandomKSAT.Clause u 2 => (0 : ℝ)) ≤
              OAI.RandomKSAT.favg (fun cs : Fin 1 → OAI.RandomKSAT.Clause u 2 =>
                if ¬ (OAI.RandomKSAT.residual (OAI.RandomKSAT.residual S a) cs).Nonempty then (1 : ℝ) else 0) := by
            apply OAI.RandomKSAT.favg_mono
            intro cs
            split_ifs <;> positivity
          rw [OAI.RandomKSAT.favg_const] at hm
          exact hm
        simp [ha]
        linarith
      · have he : OAI.RandomKSAT.residual S a = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp ha
        rw [hkill0, if_neg ha, hkill_empty _ he]
        norm_num)
  trace_state
  have hJmean :
      (OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 =>
        OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 -
          OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0)) ^ (3 / 2 : ℝ) ≤
        OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 =>
          3 * OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 +
            (((u : ℝ) ^ (3 : ℕ)))⁻¹) := le_trans hJ hmean
  simp only [OAI.RandomKSAT.favg, Finset.sum_div]
  rw [OAI.RandomKSAT.favg] at hJmean
  rw [OAI.RandomKSAT.favg] at hJmean
  have hr3 (a : Fin j → OAI.RandomKSAT.Clause u 2) (b : OAI.RandomKSAT.Clause u 3) : OAI.RandomKSAT.residual (S.filter (OAI.RandomKSAT.Satisfies b)) a = (OAI.RandomKSAT.residual S a).filter (OAI.RandomKSAT.Satisfies b) := by
    ext x
    simp [OAI.RandomKSAT.residual, Finset.mem_filter, and_assoc, and_left_comm, and_comm]
  have hkill_empty3 (T : Finset (OAI.RandomKSAT.Assignment u)) (hT : T = ∅) : OAI.RandomKSAT.blockKill u 3 T 1 = 1 := by
    rw [OAI.RandomKSAT.blockKill_favg (k := 3) (t := 1) (by omega)]
    have hval (cs : Fin 1 → OAI.RandomKSAT.Clause u 3) : (if ¬ (OAI.RandomKSAT.residual T cs).Nonempty then (1 : ℝ) else 0) = 1 := by
      have hr : OAI.RandomKSAT.residual T cs = ∅ := by simp [hT, OAI.RandomKSAT.residual]
      simp [hr]
    simp_rw [hval, OAI.RandomKSAT.favg_const]
  have hpoint_corrected (a : Fin j → OAI.RandomKSAT.Clause u 2) : (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 - OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ) ≤ 3 * (OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 - (if (OAI.RandomKSAT.residual S a).Nonempty then (0 : ℝ) else 1)) + (((u : ℝ) ^ (3 : ℕ)))⁻¹ := by
    by_cases ha : (OAI.RandomKSAT.residual S a).Nonempty
    · simpa [ha] using hpoint_nonempty a ha
    · have he : OAI.RandomKSAT.residual S a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
      rw [hkill_empty (OAI.RandomKSAT.residual S a) he, hkill0, if_neg ha, hkill_empty3 (OAI.RandomKSAT.residual S a) he]
      norm_num
  have hmean_corrected : OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 => (OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 1 - OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S a) 0) ^ (3 / 2 : ℝ)) ≤ OAI.RandomKSAT.favg (fun a : Fin j → OAI.RandomKSAT.Clause u 2 => 3 * (OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 - (if (OAI.RandomKSAT.residual S a).Nonempty then (0 : ℝ) else 1)) + (((u : ℝ) ^ (3 : ℕ)))⁻¹) := by
    apply OAI.RandomKSAT.favg_mono
    intro a
    exact hpoint_corrected a
  have hJmean_corrected := le_trans hJ hmean_corrected
  simp only [OAI.RandomKSAT.favg, Finset.sum_div] at hJmean_corrected
  skip
  rw [Finset.sum_comm]
  refine le_trans ?_ (le_trans hJmean_corrected ?_)
  skip
  trace_state
  apply le_of_eq; congr 1
  rw [Finset.sum_comm]
  simp_rw [hkill0]
  have hb (x : Fin j → OAI.RandomKSAT.Clause u 2) : OAI.RandomKSAT.blockKill u 2 (OAI.RandomKSAT.residual S x) 1 = OAI.RandomKSAT.favg (fun cs : Fin 1 → OAI.RandomKSAT.Clause u 2 => if ¬(OAI.RandomKSAT.residual (OAI.RandomKSAT.residual S x) cs).Nonempty then (1 : ℝ) else 0) := by
    exact OAI.RandomKSAT.blockKill_favg (k := 2) (t := 1) (by omega) _
  simp_rw [hb]
  simp only [OAI.RandomKSAT.favg, Finset.sum_div]
  let e1 : (Fin 1 → OAI.RandomKSAT.Clause u 2) ≃ OAI.RandomKSAT.Clause u 2 :=
    Equiv.piUnique (fun _ : Fin 1 => OAI.RandomKSAT.Clause u 2)
  have hcard : (Fintype.card (Fin 1 → OAI.RandomKSAT.Clause u 2) : ℝ) =
      (Fintype.card (OAI.RandomKSAT.Clause u 2) : ℝ) := by
    exact_mod_cast Fintype.card_congr e1
  have hsingle (x : Fin j → OAI.RandomKSAT.Clause u 2) :
      (∑ cs : Fin 1 → OAI.RandomKSAT.Clause u 2,
        if ¬(OAI.RandomKSAT.residual (OAI.RandomKSAT.residual S x) cs).Nonempty then (1 : ℝ) else 0) /
          (Fintype.card (Fin 1 → OAI.RandomKSAT.Clause u 2) : ℝ) =
      (∑ b : OAI.RandomKSAT.Clause u 2,
        if ¬(Finset.filter (OAI.RandomKSAT.Satisfies b) (OAI.RandomKSAT.residual S x)).Nonempty then (1 : ℝ) else 0) /
          (Fintype.card (OAI.RandomKSAT.Clause u 2) : ℝ) := by
    rw [hcard]
    congr 1
    apply Fintype.sum_equiv e1
    intro cs
    have hcs : cs = fun _ : Fin 1 => cs 0 := by
      funext i
      fin_cases i <;> rfl
    rw [hcs, hres1]
    simp [e1]
  all_goals trace_state
  rw [Finset.sum_comm]
  trace_state
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div]
  simp_rw [hsingle]
  simp only [Finset.sum_sub_distrib, Finset.sum_div, sub_div, Finset.nonempty_iff_ne_empty, ite_not]
  have htwo (T : Finset (OAI.RandomKSAT.Assignment u)) :
      OAI.RandomKSAT.blockKill u 2 T j =
        OAI.RandomKSAT.favg (fun cs : Fin j → OAI.RandomKSAT.Clause u 2 =>
          if ¬(OAI.RandomKSAT.residual T cs).Nonempty then (1 : ℝ) else 0) :=
    OAI.RandomKSAT.blockKill_favg (u := u) (k := 2) (t := j) (by omega) T
  have hswap :
      (∑ a : Fin j → OAI.RandomKSAT.Clause u 2,
        OAI.RandomKSAT.blockKill u 3 (OAI.RandomKSAT.residual S a) 1 /
          (Fintype.card (Fin j → OAI.RandomKSAT.Clause u 2) : ℝ)) =
      ∑ b : OAI.RandomKSAT.Clause u 3,
        OAI.RandomKSAT.blockKill u 2 (S.filter (OAI.RandomKSAT.Satisfies b)) j /
          (Fintype.card (OAI.RandomKSAT.Clause u 3) : ℝ) := by
    simp_rw [ProofSteps.blockKill_one_clause_average u 3 hu]
    simp_rw [htwo]
    simp_rw [hr3]
    simp only [OAI.RandomKSAT.favg, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro clause hclause
    apply Finset.sum_congr rfl
    intro family hfamily
    ring
  apply le_of_eq
  rw [← hswap]
  simp only [Finset.nonempty_iff_ne_empty, ite_not, mul_sub, add_div, sub_div,
    mul_div_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card (Fin j → OAI.RandomKSAT.Clause u 2) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ hcard_ne]

lemma ProofSteps.Pd_drift_nonempty (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (S : Finset (OAI.RandomKSAT.Assignment u)) (hS : S.Nonempty) :
    OAI.RandomKSAT.blockKill u 2 S d ^ (3 / 2 : ℝ) ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * (OAI.RandomKSAT.clauseStep u 3
          (fun T => Finset.sum (Finset.range d) (fun j => OAI.RandomKSAT.blockKill u 2 T j)) S -
          Finset.sum (Finset.range d) (fun j => OAI.RandomKSAT.blockKill u 2 S j)) +
          (d : ℝ) / (u : ℝ) ^ 3)
 := by
  have hpower := ProofSteps.blockKill_power_sum u d (by omega) hd S hS
  have hincrement (j : ℕ) := ProofSteps.blockKill_increment_rpow_le u j hu S hS
  have hsum := Finset.sum_le_sum (s := Finset.range d) (fun j hj => hincrement j)
  have hcomm : OAI.RandomKSAT.clauseStep u 3
      (fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j) S =
      ∑ j ∈ Finset.range d,
        OAI.RandomKSAT.clauseStep u 3 (fun T => OAI.RandomKSAT.blockKill u 2 T j) S := by
    unfold OAI.RandomKSAT.clauseStep OAI.RandomKSAT.favg
    simp only [← Finset.sum_div]
    rw [Finset.sum_comm]
  refine hpower.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  rw [hcomm]
  convert hsum using 1 <;>
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> ring

lemma ProofSteps.occupation_reward_drift (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.occupationReward u 2 d S ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * (OAI.RandomKSAT.clauseStep u 3
          (fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j) S -
          ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) +
          (d : ℝ) / (u : ℝ) ^ 3)
 := by
  classical
  rw [ProofSteps.occupation_reward_eq_blockKill]
  by_cases hS : S.Nonempty
  case pos =>
    simpa only [if_pos hS] using ProofSteps.Pd_drift_nonempty u d hu hd S hS
  rw [if_neg hS]
  have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  subst S
  letI : Nonempty (OAI.RandomKSAT.Clause u 3) := OAI.RandomKSAT.clause_nonempty u 3 hu
  simp only [OAI.RandomKSAT.clauseStep, Finset.filter_empty, OAI.RandomKSAT.favg_const,
    sub_self, mul_zero, zero_add]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    (div_nonneg (Nat.cast_nonneg d) (pow_nonneg (Nat.cast_nonneg u) 3))

lemma ProofSteps.occupation_reward_expected_drift (u d m : ℕ)
    (hu : 3 ≤ u) (hd : 1 ≤ d) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    (OAI.RandomKSAT.clauseStep u 3)^[m] (OAI.RandomKSAT.occupationReward u 2 d) S ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * ((OAI.RandomKSAT.clauseStep u 3)^[m + 1]
          (fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j) S -
          (OAI.RandomKSAT.clauseStep u 3)^[m]
          (fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j) S) +
          (d : ℝ) / (u : ℝ) ^ 3)
 := by
  classical
  letI : Nonempty (OAI.RandomKSAT.Clause u 3) := OAI.RandomKSAT.clause_nonempty u 3 hu
  rw [Function.iterate_succ_apply]
  simp only [OAI.RandomKSAT.clauseStep_iterate_avg]
  have hmean := OAI.RandomKSAT.favg_mono
    (fun cs : Fin m → OAI.RandomKSAT.Clause u 3 =>
      ProofSteps.occupation_reward_drift u d hu hd (OAI.RandomKSAT.residual S cs))
  simpa only [OAI.RandomKSAT.favg_mul, OAI.RandomKSAT.favg_add,
    OAI.RandomKSAT.favg_sub, OAI.RandomKSAT.favg_const] using hmean

lemma ProofSteps.occupation_reward_sum_bound (u d M : ℕ)
    (hu : 3 ≤ u) (hd : 1 ≤ d) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    (∑ m ∈ Finset.range M,
      (OAI.RandomKSAT.clauseStep u 3)^[m] (OAI.RandomKSAT.occupationReward u 2 d) S) ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * (d : ℝ) + (M : ℝ) * (d : ℝ) / (u : ℝ) ^ 3)
 := by
  classical
  let potential : Finset (OAI.RandomKSAT.Assignment u) → ℝ :=
    fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j
  let expectedPotential (m : ℕ) : ℝ :=
    (OAI.RandomKSAT.clauseStep u 3)^[m] potential S
  have hsum := Finset.sum_le_sum (s := Finset.range M)
    (fun m hm => ProofSteps.occupation_reward_expected_drift u d m hu hd S)
  change (∑ m ∈ Finset.range M,
    (OAI.RandomKSAT.clauseStep u 3)^[m] (OAI.RandomKSAT.occupationReward u 2 d) S) ≤
    ∑ m ∈ Finset.range M, (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
      (3 * (expectedPotential (m + 1) - expectedPotential m) + (d : ℝ) / (u : ℝ) ^ 3) at hsum
  have htel : (∑ m ∈ Finset.range M,
      (expectedPotential (m + 1) - expectedPotential m)) =
      expectedPotential M - expectedPotential 0 :=
    Finset.sum_range_sub expectedPotential M
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, htel] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hpotential : potential ≤ fun _ => (d : ℝ) := by
    intro T
    exact (ProofSteps.Pd_bounds u d hu hd T).2
  have hiter : ∀ m, (OAI.RandomKSAT.clauseStep u 3)^[m] potential ≤ fun _ => (d : ℝ) := by
    intro m
    induction m with
    | zero =>
        simpa [potential] using hpotential
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        calc
          OAI.RandomKSAT.clauseStep u 3 ((OAI.RandomKSAT.clauseStep u 3)^[m] potential) ≤
              OAI.RandomKSAT.clauseStep u 3 (fun _ => (d : ℝ)) :=
            (OAI.RandomKSAT.clauseStep_mono u 3) ih
          _ = fun _ => (d : ℝ) := OAI.RandomKSAT.clauseStep_const hu d
  have hzero : 0 ≤ expectedPotential 0 := by
    simpa [expectedPotential, potential] using (ProofSteps.Pd_bounds u d hu hd S).1
  have hterminal : expectedPotential M ≤ (d : ℝ) := by
    change ((OAI.RandomKSAT.clauseStep u 3)^[M] potential) S ≤ (d : ℝ)
    exact hiter M S
  have hinner : 3 * (expectedPotential M - expectedPotential 0) + (M : ℝ) * ((d : ℝ) / (u : ℝ) ^ 3) ≤
      3 * (d : ℝ) + (M : ℝ) * (d : ℝ) / (u : ℝ) ^ 3 := by
    calc
      3 * (expectedPotential M - expectedPotential 0) + (M : ℝ) * ((d : ℝ) / (u : ℝ) ^ 3) ≤
          3 * (d : ℝ) + (M : ℝ) * ((d : ℝ) / (u : ℝ) ^ 3) := by nlinarith [hterminal, hzero]
      _ = 3 * (d : ℝ) + (M : ℝ) * (d : ℝ) / (u : ℝ) ^ 3 := by ring
  have hcoeff : 0 ≤ (d : ℝ) ^ (3 / 2 - 1 : ℝ) := by positivity
  exact hsum.trans (mul_le_mul_of_nonneg_left hinner hcoeff)

lemma ProofSteps.favg_le_of_pointwise {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (C : ℝ) (hf : ∀ x, f x ≤ C) : OAI.RandomKSAT.favg f ≤ C
 := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold OAI.RandomKSAT.favg
  rw [div_le_iff₀ hcard]
  calc
    ∑ a, f a ≤ ∑ _a : α, C := Finset.sum_le_sum fun a _ => hf a
    _ = C * (Fintype.card α : ℝ) := by simp [Finset.sum_const, mul_comm]

lemma ProofSteps.deletion_difference_sq_le_reward_sq (x y z : ℝ) (hxy : 0 ≤ x - y) (hyz : x - y ≤ z) : (x - y)^2 ≤ z^2
 := by
  nlinarith

lemma ProofSteps.deletion_difference_sq_le_dataRewards_sq
    {n u M : ℕ} (e : Fin 3 ⊕ Fin u ≃ Fin n)
    (i : Fin (M + 1)) (c : OAI.RandomKSAT.Clause n 3)
    (a : OAI.RandomKSAT.Assignment 3)
    (hc : ∀ x, ¬ OAI.RandomKSAT.Satisfies c (OAI.RandomKSAT.joinedAssignment e x) ↔ x.1 = a)
    (ps : Fin M → OAI.RandomKSAT.RootData u 3) :
    (OAI.RandomKSAT.omittedTime i (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (ps j).1 (ps j).2)) -
      OAI.RandomKSAT.finiteTime (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (ps j).1 (ps j).2))) ^ 2 ≤
    (OAI.RandomKSAT.dataRewards (OAI.RandomKSAT.forcedReward a) Finset.univ ps) ^ 2
 := by
  have hreward := OAI.RandomKSAT.deletion_difference_le_rewards e i c a hc ps
  apply ProofSteps.deletion_difference_sq_le_reward_sq _ _ _ ?_ hreward
  classical
  rw [ProofSteps.delay_eq_sum_indicator n (M + 1) i]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

lemma ProofSteps.deletion_square_one_collision_refresh
    {n u M d : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d)
    (e : Fin 3 ⊕ Fin u ≃ Fin n) (i : Fin (M + 1))
    (c : OAI.RandomKSAT.Clause n 3) (a : OAI.RandomKSAT.Assignment 3)
    (hc : ∀ x, ¬ OAI.RandomKSAT.Satisfies c (OAI.RandomKSAT.joinedAssignment e x) ↔ x.1 = a)
    (env : ℕ → OAI.RandomKSAT.RootData u 3)
    (hV : (OAI.RandomKSAT.collisionSet (fun j : Fin M => env j)).card ≤ 1)
    (hcount : (OAI.RandomKSAT.incidentSet (fun j : Fin M => env j)).card ≤ d) :
    OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 =>
      (OAI.RandomKSAT.omittedTime i (i.insertNth c (fun j =>
        OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (env j) (z j)).1
          (OAI.RandomKSAT.refreshData a (env j) (z j)).2)) -
       OAI.RandomKSAT.finiteTime (i.insertNth c (fun j =>
        OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (env j) (z j)).1
          (OAI.RandomKSAT.refreshData a (env j) (z j)).2))) ^ 2) ≤
    2 * (M : ℝ) * OAI.RandomKSAT.deletionQ 3 d
 := by
  have hreward := OAI.RandomKSAT.rootRewards_square_one_collision
    (r := 2) (M := M)
    (Z := ((OAI.RandomKSAT.incidentSet (fun j : Fin M => env j)).card : ℝ))
    (by norm_num) hu hd a env hV (Nat.cast_nonneg _)
    (by exact_mod_cast hcount) le_rfl
  refine le_trans (OAI.RandomKSAT.favg_mono (fun z => ?_)) hreward
  exact ProofSteps.deletion_difference_sq_le_dataRewards_sq e i c a hc
    (fun j => OAI.RandomKSAT.refreshData a (env j) (z j))

lemma ProofSteps.occupation_reward_sum_linear_horizon (u d M : ℕ)
    (hu : 3 ≤ u) (hd : 1 ≤ d) (hM : M ≤ 20 * u)
    (S : Finset (OAI.RandomKSAT.Assignment u)) :
    (∑ m ∈ Finset.range M,
      (OAI.RandomKSAT.clauseStep u 3)^[m] (OAI.RandomKSAT.occupationReward u 2 d) S) ≤
    23 * (d : ℝ) ^ (3 / 2 : ℝ)
 := by
  have hsum := ProofSteps.occupation_reward_sum_bound u d M hu hd S
  refine hsum.trans ?_
  have huReal : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMReal : (M : ℝ) ≤ 20 * (u : ℝ) := by exact_mod_cast hM
  have huSq : (1 : ℝ) ≤ (u : ℝ)^2 := by nlinarith
  have huCube : (u : ℝ) ≤ (u : ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (u : ℝ) by positivity) (sub_nonneg.mpr huSq)]
  have hMCube : (M : ℝ) ≤ 20 * (u : ℝ)^3 := by linarith
  have hquot : (M : ℝ) * (d : ℝ) / (u : ℝ)^3 ≤ 20 * (d : ℝ) := by
    apply (div_le_iff₀ (show 0 < (u : ℝ)^3 by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hMCube (Nat.cast_nonneg d)]
  have hpower : (d : ℝ)^((3 / 2 : ℝ) - 1) * (d : ℝ) = (d : ℝ)^(3 / 2 : ℝ) := by
    calc
      (d : ℝ)^((3 / 2 : ℝ) - 1) * (d : ℝ) =
          (d : ℝ)^((3 / 2 : ℝ) - 1) * (d : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ)^(((3 / 2 : ℝ) - 1) + 1) :=
        (Real.rpow_add (show 0 < (d : ℝ) by positivity) _ _).symm
      _ = (d : ℝ)^(3 / 2 : ℝ) := by norm_num
  calc
    (d : ℝ)^((3 / 2 : ℝ) - 1) * (3 * (d : ℝ) + (M : ℝ) * (d : ℝ) / (u : ℝ)^3)
        ≤ (d : ℝ)^((3 / 2 : ℝ) - 1) * (23 * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = 23 * (d : ℝ)^(3 / 2 : ℝ) := by nlinarith [hpower]

lemma ProofSteps.lifetime_pivotal_le_occupation (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d) (Z : ℝ) (hZ : 0 ≤ Z) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    (OAI.RandomKSAT.lifetime u 3 S + Z) * (OAI.RandomKSAT.alive u S * (OAI.RandomKSAT.blockKill u 2 S d)^3) ≤
      (OAI.RandomKSAT.lifetimeC 3 * (d : ℝ)^(3 / 2 : ℝ) + Z) * OAI.RandomKSAT.occupationReward u 2 d S
 := by
  have hprod := ProofSteps.occupation_reward_sharp u d hu hd S
  unfold OAI.RandomKSAT.occupationReward at hprod ⊢
  classical
  have hgamma : OAI.RandomKSAT.occupationGamma (2 + 1) = (3 / 2 : ℝ) := by
    norm_num [OAI.RandomKSAT.occupationGamma, OAI.RandomKSAT.lifetimeBeta]
  rw [hgamma] at hprod ⊢
  by_cases hS : S.Nonempty
  · simp only [hS, if_true, OAI.RandomKSAT.alive, one_mul] at hprod ⊢
    have hp0 := OAI.RandomKSAT.blockKill_nonneg u 2 S d
    have hp1 := OAI.RandomKSAT.blockKill_le_one (show 2 ≤ u by omega) S d
    have hw0 : 0 ≤ (OAI.RandomKSAT.blockKill u 2 S d) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hp0 _
    have hw1 : (OAI.RandomKSAT.blockKill u 2 S d) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hp0 hp1 (by norm_num)
    have hsquare : ((OAI.RandomKSAT.blockKill u 2 S d) ^ (3 / 2 : ℝ))^2 =
        (OAI.RandomKSAT.blockKill u 2 S d)^3 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp0]
      norm_num
    have hweighted := mul_le_mul_of_nonneg_right hprod hw0
    have hsmall := mul_nonneg hw0 (sub_nonneg.mpr hw1)
    have hZsmall := mul_nonneg hZ hsmall
    rw [← hsquare]
    nlinarith only [hweighted, hZsmall]
  · simp [OAI.RandomKSAT.alive, hS]

lemma ProofSteps.Pd_antitone (u d : ℕ) (hu : 2 ≤ u) (S T : Finset (OAI.RandomKSAT.Assignment u)) (hTS : T ⊆ S) :
    (∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) ≤
      ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j
 := by
  apply Finset.sum_le_sum
  intro j hj
  rw [OAI.RandomKSAT.blockKill_favg hu, OAI.RandomKSAT.blockKill_favg hu]
  apply OAI.RandomKSAT.favg_mono
  intro cs
  classical
  have hres : OAI.RandomKSAT.residual T cs ⊆ OAI.RandomKSAT.residual S cs := by
    intro assignment hmem
    simp only [OAI.RandomKSAT.residual, Finset.mem_filter] at hmem ⊢
    exact ⟨hTS hmem.1, hmem.2⟩
  by_cases hS : (OAI.RandomKSAT.residual S cs).Nonempty
  · simp only [hS, not_true_eq_false, ite_false]
    split_ifs <;> norm_num
  · have hT : ¬(OAI.RandomKSAT.residual T cs).Nonempty := by
      rintro ⟨assignment, hmem⟩
      exact hS ⟨assignment, hres hmem⟩
    simp [hS, hT]

lemma ProofSteps.scheduled_occupation_drift (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary]
    (mask : ℕ → Finset (OAI.RandomKSAT.Assignment u)) (i : ℕ)
    (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.occupationReward u 2 d S ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * (OAI.RandomKSAT.scheduledStep u 3 ordinary mask i
          (fun T => ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j) S -
          ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) +
          (d : ℝ) / (u : ℝ) ^ 3) + (if ordinary i then 0 else 1)
 := by
  have hmask :
      (∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) ≤
        ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 (S ∩ mask i) j :=
    ProofSteps.Pd_antitone u d (by omega) S (S ∩ mask i) Finset.inter_subset_left
  by_cases hi : ordinary i
  · simpa only [OAI.RandomKSAT.scheduledStep, if_pos hi, add_zero] using
      ProofSteps.occupation_reward_drift u d hu hd S
  · simp only [OAI.RandomKSAT.scheduledStep, if_neg hi]
    have herror : 0 ≤ (d : ℝ) / (u : ℝ) ^ 3 :=
      div_nonneg (Nat.cast_nonneg d) (pow_nonneg (Nat.cast_nonneg u) 3)
    have hbracket : 0 ≤
        3 * ((∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 (S ∩ mask i) j) -
          ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) +
          (d : ℝ) / (u : ℝ) ^ 3 :=
      add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmask)) herror
    have hterm := mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg d) (3 / 2 - 1 : ℝ)) hbracket
    have hreward := OAI.RandomKSAT.occupationReward_le_one (by omega : 2 ≤ 2) hu d S
    linarith only [hterm, hreward]

lemma ProofSteps.scheduled_occupation_sum_bound (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary]
    (mask : ℕ → Finset (OAI.RandomKSAT.Assignment u)) (L : ℕ)
    (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.markovSum (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
      (OAI.RandomKSAT.occupationReward u 2 d) L S ≤
      (d : ℝ) ^ (3 / 2 - 1 : ℝ) *
        (3 * ((d : ℝ) - ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 S j) +
          (L : ℝ) * ((d : ℝ) / (u : ℝ) ^ 3)) +
        ∑ i ∈ Finset.range L, (if ordinary i then (0 : ℝ) else 1)
 := by
  have hstep := ProofSteps.scheduled_occupation_drift u d hu hd ordinary mask 0 S
  clear hstep
  letI : Nonempty (OAI.RandomKSAT.Clause u 3) := OAI.RandomKSAT.clause_nonempty u 3 hu
  let potential := fun T : Finset (OAI.RandomKSAT.Assignment u) =>
    ∑ j ∈ Finset.range d, OAI.RandomKSAT.blockKill u 2 T j
  let weight : ℝ := (d : ℝ) ^ (3 / 2 - 1 : ℝ)
  let error : ℝ := (d : ℝ) / (u : ℝ) ^ 3
  change OAI.RandomKSAT.markovSum (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
    (OAI.RandomKSAT.occupationReward u 2 d) L S ≤
      weight * (3 * ((d : ℝ) - potential S) + (L : ℝ) * error) +
        ∑ i ∈ Finset.range L, (if ordinary i then (0 : ℝ) else 1)
  induction L generalizing ordinary mask S
  case zero =>
    simp only [OAI.RandomKSAT.markovSum, Nat.cast_zero, zero_mul, add_zero,
      Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (ProofSteps.Pd_bounds u d hu hd S).2))
  rename_i horizon ih decOrd
  simp only [OAI.RandomKSAT.markovSum]
  have htail := OAI.RandomKSAT.scheduledStep_mono u 3 ordinary mask 0
    (fun T => ih (fun i => ordinary (i + 1)) (fun i => mask (i + 1)) T) S
  have havg :
      OAI.RandomKSAT.scheduledStep u 3 ordinary mask 0
        (fun T => weight * (3 * ((d : ℝ) - potential T) + (horizon : ℝ) * error) +
          ∑ i ∈ Finset.range horizon, (if ordinary (i + 1) then (0 : ℝ) else 1)) S =
        weight * (3 * ((d : ℝ) -
          OAI.RandomKSAT.scheduledStep u 3 ordinary mask 0 potential S) +
          (horizon : ℝ) * error) +
          ∑ i ∈ Finset.range horizon, (if ordinary (i + 1) then (0 : ℝ) else 1) := by
    by_cases hi : ordinary 0
    · simp only [OAI.RandomKSAT.scheduledStep, if_pos hi, OAI.RandomKSAT.clauseStep,
        OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_mul, OAI.RandomKSAT.favg_sub,
        OAI.RandomKSAT.favg_const]
    · simp only [OAI.RandomKSAT.scheduledStep, if_neg hi]
  rw [havg] at htail
  have hstep := ProofSteps.scheduled_occupation_drift u d hu hd ordinary mask 0 S
  change OAI.RandomKSAT.occupationReward u 2 d S ≤
    weight * (3 * (OAI.RandomKSAT.scheduledStep u 3 ordinary mask 0 potential S -
      potential S) + error) + (if ordinary 0 then (0 : ℝ) else 1) at hstep
  change OAI.RandomKSAT.scheduledStep u 3 ordinary mask 0
    (OAI.RandomKSAT.markovSum
      (fun i => OAI.RandomKSAT.scheduledStep u 3 ordinary mask (i + 1))
      (OAI.RandomKSAT.occupationReward u 2 d) horizon) S ≤ _ at htail
  rw [Finset.sum_range_succ']
  push_cast
  nlinarith only [htail, hstep]

lemma ProofSteps.scheduled_occupation_linear_horizon (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary]
    (mask : ℕ → Finset (OAI.RandomKSAT.Assignment u)) (L : ℕ) (hL : L ≤ 20 * u)
    (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.markovSum (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
      (OAI.RandomKSAT.occupationReward u 2 d) L S ≤
      23 * (d : ℝ) ^ (3 / 2 : ℝ) +
        ∑ i ∈ Finset.range L, (if ordinary i then (0 : ℝ) else 1)
 := by
  have hbase := ProofSteps.scheduled_occupation_sum_bound u d hu hd ordinary mask L S
  have hpotential := (ProofSteps.Pd_bounds u d hu hd S).1
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have huPos : (0 : ℝ) < (u : ℝ) := by linarith
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcube : (u : ℝ) ≤ (u : ℝ)^3 := by
    calc
      (u : ℝ) = (u : ℝ) * 1 := by ring
      _ ≤ (u : ℝ) * (u : ℝ)^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ huR) (Nat.cast_nonneg u)
      _ = (u : ℝ)^3 := by ring
  have hLreal : (L : ℝ) ≤ 20 * (u : ℝ) := by exact_mod_cast hL
  have herror : (L : ℝ) * ((d : ℝ) / (u : ℝ)^3) ≤ 20 * (d : ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos huPos 3)).2
    have hscaled := mul_le_mul_of_nonneg_right
      (hLreal.trans (mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 20)))
      (Nat.cast_nonneg d)
    nlinarith only [hscaled]
  have hpower : (d : ℝ)^(3 / 2 - 1 : ℝ) * (d : ℝ) = (d : ℝ)^(3 / 2 : ℝ) := by
    calc
      _ = (d : ℝ)^(3 / 2 - 1 : ℝ) * (d : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ)^((3 / 2 - 1 : ℝ) + 1) := (Real.rpow_add hdPos _ _).symm
      _ = _ := by norm_num
  apply hbase.trans
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ (d : ℝ)^(3 / 2 - 1 : ℝ) * (23 * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hpotential, herror])
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = 23 * ((d : ℝ)^(3 / 2 - 1 : ℝ) * (d : ℝ)) := by ring
    _ = _ := by rw [hpower]

lemma ProofSteps.favg_pi_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (g : ι → α → ℝ) :
    OAI.RandomKSAT.favg (fun w : ι → α => ∏ i, g i (w i)) =
      ∏ i, OAI.RandomKSAT.favg (g i)
 := by
  have hsum : (∑ w : ι → α, ∏ i, g i (w i)) = ∏ i, ∑ a, g i a := (Fintype.prod_sum g).symm
  unfold OAI.RandomKSAT.favg
  rw [hsum, Fintype.card_fun]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

lemma ProofSteps.scheduled_test_weight_bound (u d : ℕ) (hu : 3 ≤ u) (hd : 1 ≤ d)
    (ordinary : ℕ → Prop) [DecidablePred ordinary]
    (mask : ℕ → Finset (OAI.RandomKSAT.Assignment u)) (L : ℕ) (hL : L ≤ 20 * u)
    (Z : ℝ) (hZ : 0 ≤ Z) (S : Finset (OAI.RandomKSAT.Assignment u)) :
    OAI.RandomKSAT.markovSum (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
        (fun T => (OAI.RandomKSAT.lifetime u 3 T + Z) * (OAI.RandomKSAT.alive u T * OAI.RandomKSAT.blockKill u 2 T d ^ 3)) L S
      ≤ (OAI.RandomKSAT.lifetimeC 3 * (d : ℝ) ^ (3 / 2 : ℝ) + Z)
          * (23 * (d : ℝ) ^ (3 / 2 : ℝ) + ∑ i ∈ Finset.range L, ite (ordinary i) 0 1)
 := by
  refine le_trans ((OAI.RandomKSAT.markovSum_mono (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
      (fun i => OAI.RandomKSAT.scheduledStep_mono u 3 ordinary mask i)
      (fun T => ProofSteps.lifetime_pivotal_le_occupation u d hu hd Z hZ T) L) S) ?_
  have hC_nonneg : (0:ℝ) ≤ OAI.RandomKSAT.lifetimeC 3 * (d:ℝ)^(3/2:ℝ) + Z := by
    have h1 : (0:ℝ) ≤ OAI.RandomKSAT.lifetimeC 3 := by
      have hpos := OAI.RandomKSAT.lifetimeC_pos (r := 2) (by norm_num)
      simpa using hpos.le
    have h2 : (0:ℝ) ≤ (d:ℝ)^(3/2:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    linarith [mul_nonneg h1 h2, hZ]
  rw [congrFun (OAI.RandomKSAT.markovSum_mul (OAI.RandomKSAT.scheduledStep u 3 ordinary mask)
      (fun i => OAI.RandomKSAT.scheduledStep_mul u 3 ordinary mask i) _ _ L) S]
  exact mul_le_mul_of_nonneg_left (ProofSteps.scheduled_occupation_linear_horizon u d hu hd ordinary mask L hL S) hC_nonneg

lemma ProofSteps.no_collision_refreshed_square {u M d : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d) (hM : M ≤ 20 * u)
    (a : OAI.RandomKSAT.Assignment 3) (env : ℕ → OAI.RandomKSAT.RootData u 3)
    (hV : (OAI.RandomKSAT.collisionSet (fun i : Fin M => env i)).card = 0)
    (hcountd : (OAI.RandomKSAT.incidentSet (fun i : Fin M => env i)).card ≤ d)
    (Z : ℝ) (hZ : 0 ≤ Z)
    (hcount : ((OAI.RandomKSAT.incidentSet (fun i : Fin M => env i)).card : ℝ) ≤ Z) :
    OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 => (OAI.RandomKSAT.dataRewards (OAI.RandomKSAT.forcedReward a) Finset.univ (fun i : Fin M => OAI.RandomKSAT.refreshData a (env i) (z i))) ^ 2)
      ≤ 2 * ((OAI.RandomKSAT.lifetimeC 3 * (d : ℝ) ^ (3 / 2 : ℝ) + Z) *
        (23 * (d : ℝ) ^ (3 / 2 : ℝ) + ∑ j ∈ Finset.range M, if OAI.RandomKSAT.rootSize (env j).1 = 0 then (0 : ℝ) else 1))
 := by
  classical
  have htest := OAI.RandomKSAT.rootRewards_square_test_bound (M := M) (d := d) hu a env Finset.univ
    (fun j _ => OAI.RandomKSAT.available_of_no_collision a (fun i : Fin M => env i) hV j)
    (fun m j => (OAI.RandomKSAT.testIndices_card_le a (fun i : Fin M => env i) m j).trans hcountd) hZ hcount
  simp only [Finset.card_univ, Fintype.card_fin] at htest
  exact htest.trans (mul_le_mul_of_nonneg_left (ProofSteps.scheduled_test_weight_bound u d hu hd
    (fun j => OAI.RandomKSAT.rootSize (env j).1 = 0)
    (fun j => OAI.RandomKSAT.dataMask (env j) a) M hM Z hZ Finset.univ) (by norm_num))

lemma ProofSteps.scheduled_nonordinary_count {u k M : ℕ} (env : ℕ → OAI.RandomKSAT.RootData u k) :
    (∑ j ∈ Finset.range M, if OAI.RandomKSAT.rootSize (env j).1 = 0 then (0 : ℝ) else 1) =
      ((OAI.RandomKSAT.incidentSet (fun i : Fin M => env i)).card : ℝ)
 := by
  classical
  unfold OAI.RandomKSAT.incidentSet
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Finset.sum_ite, Finset.sum_const, eq_comm]

lemma ProofSteps.no_collision_cubic {u M d : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d) (hM : M ≤ 20 * u)
    (a : OAI.RandomKSAT.Assignment 3) (env : ℕ → OAI.RandomKSAT.RootData u 3)
    (hV : (OAI.RandomKSAT.collisionSet (fun i : Fin M => env i)).card = 0)
    (hcountd : (OAI.RandomKSAT.incidentSet (fun i : Fin M => env i)).card ≤ d) :
    OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 => (OAI.RandomKSAT.dataRewards (OAI.RandomKSAT.forcedReward a) Finset.univ (fun i : Fin M => OAI.RandomKSAT.refreshData a (env i) (z i))) ^ 2)
      ≤ 48 * (OAI.RandomKSAT.lifetimeC 3 + 1) * (d : ℝ) ^ (3 : ℕ)
 := by
  classical
  have hb := ProofSteps.no_collision_refreshed_square hu hd hM a env hV hcountd (d : ℝ) (by positivity) (by exact_mod_cast hcountd)
  rw [ProofSteps.scheduled_nonordinary_count] at hb
  have hcount : ((OAI.RandomKSAT.incidentSet (fun i : Fin M => env i)).card : ℝ) ≤ d := by exact_mod_cast hcountd
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 ≤ OAI.RandomKSAT.lifetimeC 3 := (OAI.RandomKSAT.lifetimeC_pos (r := 2) (by omega)).le
  refine hb.trans ?_
  have hdp : (d : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hdreal (by norm_num)
  have hp0 : 0 ≤ (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hsquare : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (d : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ d)]
    norm_num
  calc
    _ ≤ 2 * (((OAI.RandomKSAT.lifetimeC 3 + 1) * (d : ℝ) ^ (3 / 2 : ℝ)) * (24 * (d : ℝ) ^ (3 / 2 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul
      · nlinarith only [hdp]
      · linarith only [hcount, hdp]
      · positivity
      · positivity
    _ = 48 * (OAI.RandomKSAT.lifetimeC 3 + 1) * (d : ℝ) ^ (3 : ℕ) := by
      rw [← hsquare]
      ring

lemma ProofSteps.deletion_square_no_collision_refresh
    {n u M d : ℕ} (hu : 3 ≤ u) (hd : 1 ≤ d) (hM : M ≤ 20 * u)
    (e : Fin 3 ⊕ Fin u ≃ Fin n) (i : Fin (M + 1))
    (c : OAI.RandomKSAT.Clause n 3) (a : OAI.RandomKSAT.Assignment 3)
    (hc : ∀ x, ¬ OAI.RandomKSAT.Satisfies c (OAI.RandomKSAT.joinedAssignment e x) ↔ x.1 = a)
    (env : ℕ → OAI.RandomKSAT.RootData u 3)
    (hV : (OAI.RandomKSAT.collisionSet (fun j : Fin M => env j)).card = 0)
    (hcount : (OAI.RandomKSAT.incidentSet (fun j : Fin M => env j)).card ≤ d) :
    OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 =>
      (OAI.RandomKSAT.omittedTime i (i.insertNth c (fun j =>
        OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (env j) (z j)).1
          (OAI.RandomKSAT.refreshData a (env j) (z j)).2)) -
       OAI.RandomKSAT.finiteTime (i.insertNth c (fun j =>
        OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (env j) (z j)).1
          (OAI.RandomKSAT.refreshData a (env j) (z j)).2))) ^ 2) ≤
    48 * (OAI.RandomKSAT.lifetimeC 3 + 1) * (d : ℝ) ^ (3 : ℕ)
 := by
  classical
  refine le_trans ?_ (ProofSteps.no_collision_cubic hu hd hM a env hV hcount)
  apply OAI.RandomKSAT.favg_mono
  intro z
  exact ProofSteps.deletion_difference_sq_le_dataRewards_sq e i c a hc (fun j => OAI.RandomKSAT.refreshData a (env j) (z j))

lemma ProofSteps.refresh_stream_stationary {u k : ℕ} (hku : k ≤ u) (a : OAI.RandomKSAT.Assignment k) (M : ℕ) (f : (Fin M → OAI.RandomKSAT.RootData u k) → ℝ) : OAI.RandomKSAT.favg (fun p : Fin M → OAI.RandomKSAT.RootData u k => OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u k => f (fun j => OAI.RandomKSAT.refreshData a (p j) (z j)))) = OAI.RandomKSAT.favg f
 := by
  classical
  induction M
  case zero =>
    simp [OAI.RandomKSAT.favg]
    exact congrArg f (Subsingleton.elim _ _)
  rename_i M ih
  rw [OAI.RandomKSAT.favg_cons]
  conv_lhs =>
    arg 1
    ext p
    arg 1
    ext b
    rw [OAI.RandomKSAT.favg_cons]
  have hcons (b : OAI.RandomKSAT.RootData u k) (p : Fin M → OAI.RandomKSAT.RootData u k) (c : OAI.RandomKSAT.RefreshNoise u k) (t : Fin M → OAI.RandomKSAT.RefreshNoise u k) :
      (fun j : Fin (M+1) => OAI.RandomKSAT.refreshData a (Fin.cons (α := fun _ => OAI.RandomKSAT.RootData u k) b p j) (Fin.cons (α := fun _ => OAI.RandomKSAT.RefreshNoise u k) c t j)) =
      Fin.cons (α := fun _ => OAI.RandomKSAT.RootData u k) (OAI.RandomKSAT.refreshData a b c) (fun j => OAI.RandomKSAT.refreshData a (p j) (t j)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  simp only [hcons]
  conv_lhs =>
    arg 1
    ext p
    rw [OAI.RandomKSAT.favg_comm]
    arg 1
    ext t
    rw [OAI.RandomKSAT.favg_refreshData hku a (fun b => f (Fin.cons b (fun j => OAI.RandomKSAT.refreshData a (p j) (t j))))]
  rw [ih (fun t => OAI.RandomKSAT.favg (fun b => f (Fin.cons b t)))]
  exact (OAI.RandomKSAT.favg_cons f).symm

lemma ProofSteps.merge_stream_average {n u k M : ℕ} (e : Fin k ⊕ Fin u ≃ Fin n) (f : (Fin M → OAI.RandomKSAT.Clause n k) → ℝ) : OAI.RandomKSAT.favg (fun p : Fin M → OAI.RandomKSAT.RootData u k => f (fun j => OAI.RandomKSAT.mergeClause e (p j).1 (p j).2)) = OAI.RandomKSAT.favg f
 := by
  classical
  exact OAI.RandomKSAT.favg_equiv (Equiv.piCongrRight (fun _ : Fin M => OAI.RandomKSAT.splitClauseEquiv e)) f

lemma ProofSteps.favg_insert_coordinate {α : Type} [Fintype α] {M : ℕ} (i : Fin (M+1)) (f : (Fin (M+1) → α) → ℝ) : OAI.RandomKSAT.favg f = OAI.RandomKSAT.favg (fun c : α => OAI.RandomKSAT.favg (fun w : Fin M → α => f (i.insertNth c w)))
 := by
  classical
  rw [← OAI.RandomKSAT.favg_equiv (Fin.insertNthEquiv (fun _ : Fin (M+1) => α) i) f]
  exact OAI.RandomKSAT.favg_prod _

lemma ProofSteps.clause_stream_refresh_average {n u k M : ℕ} (hku : k ≤ u) (e : Fin k ⊕ Fin u ≃ Fin n) (a : OAI.RandomKSAT.Assignment k) (f : (Fin M → OAI.RandomKSAT.Clause n k) → ℝ) :
 OAI.RandomKSAT.favg f = OAI.RandomKSAT.favg (fun p : Fin M → OAI.RandomKSAT.RootData u k => OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u k => f (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (p j) (z j)).1 (OAI.RandomKSAT.refreshData a (p j) (z j)).2)))
 := by
  classical
  rw [ProofSteps.refresh_stream_stationary hku a M (fun p => f (fun j => OAI.RandomKSAT.mergeClause e (p j).1 (p j).2))]
  exact (ProofSteps.merge_stream_average e f).symm

lemma ProofSteps.finite_no_collision_delay_bound {n u M : ℕ} (hu : 3 ≤ u) (hM : M ≤ 20*u) (e : Fin 3 ⊕ Fin u ≃ Fin n) (i : Fin (M+1)) (c : OAI.RandomKSAT.Clause n 3) (a : OAI.RandomKSAT.Assignment 3) (hc : ∀ x, ¬ OAI.RandomKSAT.Satisfies c (OAI.RandomKSAT.joinedAssignment e x) ↔ x.1 = a) (ps : Fin M → OAI.RandomKSAT.RootData u 3) (hV : (OAI.RandomKSAT.collisionSet ps).card = 0) :
 OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 => (OAI.RandomKSAT.omittedTime i (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (ps j) (z j)).1 (OAI.RandomKSAT.refreshData a (ps j) (z j)).2)) - OAI.RandomKSAT.finiteTime (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (ps j) (z j)).1 (OAI.RandomKSAT.refreshData a (ps j) (z j)).2))) ^ 2) ≤ 48 * (OAI.RandomKSAT.lifetimeC 3 + 1) * (max 1 (OAI.RandomKSAT.incidentSet ps).card : ℕ)^ (3 : ℕ)
 := by
  classical
  let env : ℕ → OAI.RandomKSAT.RootData u 3 := fun j => if h : j < M then ps ⟨j,h⟩ else (OAI.RandomKSAT.splitClauseEquiv e).symm c
  have henv : (fun j : Fin M => env j) = ps := by
    funext j
    simp [env, j.isLt]
  have hb := ProofSteps.deletion_square_no_collision_refresh hu (le_max_left 1 (OAI.RandomKSAT.incidentSet ps).card) hM e i c a hc env
  clear_value env
  subst ps
  exact hb hV (le_max_right _ _)

lemma ProofSteps.finite_one_collision_delay_bound {n u M : ℕ} (hu : 3 ≤ u) (e : Fin 3 ⊕ Fin u ≃ Fin n) (i : Fin (M+1)) (c : OAI.RandomKSAT.Clause n 3) (a : OAI.RandomKSAT.Assignment 3) (hc : ∀ x, ¬ OAI.RandomKSAT.Satisfies c (OAI.RandomKSAT.joinedAssignment e x) ↔ x.1 = a) (ps : Fin M → OAI.RandomKSAT.RootData u 3) (hV : (OAI.RandomKSAT.collisionSet ps).card ≤ 1) :
 OAI.RandomKSAT.favg (fun z : Fin M → OAI.RandomKSAT.RefreshNoise u 3 => (OAI.RandomKSAT.omittedTime i (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (ps j) (z j)).1 (OAI.RandomKSAT.refreshData a (ps j) (z j)).2)) - OAI.RandomKSAT.finiteTime (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (ps j) (z j)).1 (OAI.RandomKSAT.refreshData a (ps j) (z j)).2))) ^ 2) ≤ 2 * (M : ℝ) * OAI.RandomKSAT.deletionQ 3 (max 1 (OAI.RandomKSAT.incidentSet ps).card)
 := by
  classical
  let env : ℕ → OAI.RandomKSAT.RootData u 3 := fun j => if h : j < M then ps ⟨j,h⟩ else (OAI.RandomKSAT.splitClauseEquiv e).symm c
  have henv : (fun j : Fin M => env j) = ps := by
    funext j
    simp [env, j.isLt]
  have hb := ProofSteps.deletion_square_one_collision_refresh hu (le_max_left 1 (OAI.RandomKSAT.incidentSet ps).card) e i c a hc env
  clear_value env
  subst ps
  exact hb hV (le_max_right _ _)

lemma ProofSteps.finite_delay_square_bound {n L : ℕ} (i : Fin L) (cs : Fin L → OAI.RandomKSAT.Clause n 3) : (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs)^2 ≤ (L : ℝ)^2
 := by
  classical
  rw [ProofSteps.delay_eq_sum_indicator]
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun m _ => by positivity))
  calc
    _ ≤ ∑ m : Fin L, (1 : ℝ) := Finset.sum_le_sum (fun m _ => by split_ifs <;> norm_num)
    _ = (L : ℝ) := by simp

lemma ProofSteps.incident_mean_bound {n u M : ℕ} (hn : 6 ≤ n) (hM : M ≤ 10 * n) (e : Fin 3 ⊕ Fin u ≃ Fin n) : (M : ℝ) * OAI.RandomKSAT.hitProbability (OAI.RandomKSAT.rootIncident (u := u) (k := 3)) ≤ 90
 := by
  have hp := OAI.RandomKSAT.rootIncident_scaled (show 3 ≤ n by omega) e
  norm_num at hp
  have hp0 := OAI.RandomKSAT.hitProbability_nonneg (OAI.RandomKSAT.rootIncident (u := u) (k := 3))
  have hMr : (M : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast hM
  nlinarith [mul_le_mul_of_nonneg_right hMr hp0]

lemma ProofSteps.incident_cube_exp_bound {u k M : ℕ} (ps : Fin M → OAI.RandomKSAT.RootData u k) : (max 1 (OAI.RandomKSAT.incidentSet ps).card : ℝ)^3 ≤ 6 * Real.exp 1 * Real.exp ((OAI.RandomKSAT.incidentSet ps).card : ℝ)
 := by
  have h := OAI.RandomKSAT.one_add_cube_le_exp (Nat.cast_nonneg (OAI.RandomKSAT.incidentSet ps).card)
  apply le_trans ?_ h
  apply pow_le_pow_left₀ (by positivity)
  apply max_le
  · have hc := Nat.cast_nonneg (α := ℝ) (OAI.RandomKSAT.incidentSet ps).card
    linarith
  · linarith

lemma ProofSteps.exp_sum_product_average {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (M : ℕ) : OAI.RandomKSAT.favg (fun w : Fin M → α => Real.exp (∑ j, f (w j))) = (OAI.RandomKSAT.favg (fun x => Real.exp (f x)))^M
 := by
  classical
  induction M
  · simp [OAI.RandomKSAT.favg_const]
  rename_i M ih
  rw [OAI.RandomKSAT.favg_cons]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.exp_add]
  have hfactor : (OAI.RandomKSAT.favg fun t : Fin M → α => OAI.RandomKSAT.favg fun a : α => Real.exp (f a) * Real.exp (∑ x, f (t x))) = (OAI.RandomKSAT.favg fun a => Real.exp (f a)) * (OAI.RandomKSAT.favg fun t : Fin M → α => Real.exp (∑ x, f (t x))) := by
    simp only [OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hfactor, ih, pow_succ]
  ring

lemma ProofSteps.word_count_exp_bound {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) (M : ℕ) (A : ℝ) (hA : (M : ℝ) * OAI.RandomKSAT.hitProbability p ≤ A) : OAI.RandomKSAT.favg (fun w : Fin M → α => Real.exp (OAI.RandomKSAT.wordCount p w)) ≤ Real.exp ((Real.exp 1 - 1) * A)
 := by
  classical
  unfold OAI.RandomKSAT.wordCount
  rw [ProofSteps.exp_sum_product_average (fun x : α => if p x then (1 : ℝ) else 0) M]
  have hid : (fun x : α => Real.exp (if p x then (1 : ℝ) else 0)) = (fun x => 1 + (Real.exp 1 - 1) * (if p x then 1 else 0)) := by
    funext x
    by_cases hx : p x <;> simp [hx]
  rw [hid, OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_const]
  have hscale : (OAI.RandomKSAT.favg fun x : α => (Real.exp 1 - 1) * (if p x then 1 else 0)) = (Real.exp 1 - 1) * OAI.RandomKSAT.hitProbability p := by
    simp only [OAI.RandomKSAT.hitProbability, OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hscale]
  have he : 0 ≤ Real.exp 1 - 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hp := OAI.RandomKSAT.hitProbability_nonneg p
  have hb : 1 + (Real.exp 1 - 1) * OAI.RandomKSAT.hitProbability p ≤ Real.exp ((Real.exp 1 - 1) * OAI.RandomKSAT.hitProbability p) := by
    linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * OAI.RandomKSAT.hitProbability p)]
  apply le_trans (pow_le_pow_left₀ (by positivity) hb M)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hA he]

lemma ProofSteps.incident_cube_average {u k M : ℕ} [Nonempty (OAI.RandomKSAT.RootData u k)] (A : ℝ) (hA : (M : ℝ) * OAI.RandomKSAT.hitProbability (OAI.RandomKSAT.rootIncident (u := u) (k := k)) ≤ A) : OAI.RandomKSAT.favg (fun ps : Fin M → OAI.RandomKSAT.RootData u k => ((max 1 (OAI.RandomKSAT.incidentSet ps).card : ℕ) : ℝ)^3) ≤ 6 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * A)
 := by
  have hexp := ProofSteps.word_count_exp_bound (OAI.RandomKSAT.rootIncident (u := u) (k := k)) M A hA
  simp only [OAI.RandomKSAT.wordCount_incident] at hexp
  have hpoint := OAI.RandomKSAT.favg_mono (fun ps : Fin M → OAI.RandomKSAT.RootData u k => ProofSteps.incident_cube_exp_bound ps)
  simp only [Nat.cast_max, Nat.cast_one] 
  apply le_trans hpoint
  have hscale : (OAI.RandomKSAT.favg fun ps : Fin M → OAI.RandomKSAT.RootData u k => 6 * Real.exp 1 * Real.exp ((OAI.RandomKSAT.incidentSet ps).card : ℝ)) = 6 * Real.exp 1 * OAI.RandomKSAT.favg (fun ps : Fin M → OAI.RandomKSAT.RootData u k => Real.exp ((OAI.RandomKSAT.incidentSet ps).card : ℝ)) := by
    simp only [OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

lemma ProofSteps.collision_horizon_bound {n u L : ℕ} (hn : 6 ≤ n) (hL : L ≤ 10 * n) (e : Fin 3 ⊕ Fin u ≃ Fin n) : (L : ℝ)^2 * OAI.RandomKSAT.hitProbability (OAI.RandomKSAT.rootCollision (u := u) (k := 3)) ≤ 16200
 := by
  have hp := OAI.RandomKSAT.rootCollision_scaled (show 2 ≤ n by omega) (show 1 ≤ 3 by omega) (show 3 ≤ n by omega) e
  norm_num at hp
  have hp0 := OAI.RandomKSAT.hitProbability_nonneg (OAI.RandomKSAT.rootCollision (u := u) (k := 3))
  have hLr : (L : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast hL
  have hsq : (L : ℝ)^2 ≤ 100 * (n : ℝ)^2 := by
    nlinarith [sq_nonneg ((10 : ℝ) * n - L), mul_nonneg (show (0 : ℝ) ≤ L by positivity) (sub_nonneg.mpr hLr)]
  nlinarith [mul_le_mul_of_nonneg_right hsq hp0]

lemma ProofSteps.word_count_mean {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) (M : ℕ) : OAI.RandomKSAT.favg (fun w : Fin M → α => OAI.RandomKSAT.wordCount p w) = (M : ℝ) * OAI.RandomKSAT.hitProbability p
 := by
  classical
  induction M with
  | zero => simp [OAI.RandomKSAT.wordCount, OAI.RandomKSAT.favg_const]
  | succ M ih =>
    rw [OAI.RandomKSAT.favg_cons]
    simp only [OAI.RandomKSAT.wordCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [show (fun t : Fin M → α => OAI.RandomKSAT.favg (fun a : α => (if p a then (1 : ℝ) else 0) + ∑ x, if p (t x) then 1 else 0)) = (fun t => OAI.RandomKSAT.hitProbability p + OAI.RandomKSAT.wordCount p t) by
      funext t
      rw [OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_const]
      rfl]
    rw [OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_const, ih]
    push_cast
    ring

lemma ProofSteps.word_count_factorial_second {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) (M : ℕ) : OAI.RandomKSAT.favg (fun w : Fin M → α => OAI.RandomKSAT.wordCount p w * (OAI.RandomKSAT.wordCount p w - 1)) = (M : ℝ) * ((M : ℝ) - 1) * OAI.RandomKSAT.hitProbability p ^ 2
 := by
  classical
  induction M
  · simp [OAI.RandomKSAT.wordCount, OAI.RandomKSAT.favg_const]
  rename_i M ih
  rw [OAI.RandomKSAT.favg_cons]
  have hhead (t : Fin M → α) :
      (OAI.RandomKSAT.favg fun a : α => OAI.RandomKSAT.wordCount p (Fin.cons a t) * (OAI.RandomKSAT.wordCount p (Fin.cons a t) - 1)) =
      OAI.RandomKSAT.wordCount p t * (OAI.RandomKSAT.wordCount p t - 1) + 2 * OAI.RandomKSAT.hitProbability p * OAI.RandomKSAT.wordCount p t := by
    have hid : (fun a : α => OAI.RandomKSAT.wordCount p (Fin.cons a t) * (OAI.RandomKSAT.wordCount p (Fin.cons a t) - 1)) = (fun a => OAI.RandomKSAT.wordCount p t * (OAI.RandomKSAT.wordCount p t - 1) + (if p a then (1 : ℝ) else 0) * (2 * OAI.RandomKSAT.wordCount p t)) := by
      funext a
      simp only [OAI.RandomKSAT.wordCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases ha : p a <;> simp [ha] <;> ring
    rw [hid, OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_const]
    simp only [OAI.RandomKSAT.hitProbability, OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  simp_rw [hhead]
  rw [OAI.RandomKSAT.favg_add, ih]
  have hscale : (OAI.RandomKSAT.favg fun t : Fin M → α => 2 * OAI.RandomKSAT.hitProbability p * OAI.RandomKSAT.wordCount p t) = 2 * OAI.RandomKSAT.hitProbability p * OAI.RandomKSAT.favg (fun t : Fin M → α => OAI.RandomKSAT.wordCount p t) := by
    simp only [OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hscale, ProofSteps.word_count_mean]
  push_cast
  ring

lemma ProofSteps.multiple_collision_average {n u M : ℕ} [Nonempty (OAI.RandomKSAT.RootData u 3)] (hn : 6 ≤ n) (hM : M + 1 ≤ 10 * n) (e : Fin 3 ⊕ Fin u ≃ Fin n) : (M + 1 : ℝ)^2 * OAI.RandomKSAT.favg (fun ps : Fin M → OAI.RandomKSAT.RootData u 3 => if 2 ≤ (OAI.RandomKSAT.collisionSet ps).card then (1 : ℝ) else 0) ≤ (16200 : ℝ)^2
 := by
  classical
  have hf := ProofSteps.word_count_factorial_second (OAI.RandomKSAT.rootCollision (u := u) (k := 3)) M
  simp only [OAI.RandomKSAT.wordCount_collision] at hf
  have hc := ProofSteps.collision_horizon_bound hn hM e
  push_cast at hc
  have hp : ∀ ps : Fin M → OAI.RandomKSAT.RootData u 3,
      (if 2 ≤ (OAI.RandomKSAT.collisionSet ps).card then (1 : ℝ) else 0) ≤ ((OAI.RandomKSAT.collisionSet ps).card : ℝ) * (((OAI.RandomKSAT.collisionSet ps).card : ℝ) - 1) := by
    intro ps
    by_cases h : 2 ≤ (OAI.RandomKSAT.collisionSet ps).card
    · rw [if_pos h]
      have hr : (2 : ℝ) ≤ (OAI.RandomKSAT.collisionSet ps).card := by exact_mod_cast h
      nlinarith
    · rw [if_neg h]
      have hz : (OAI.RandomKSAT.collisionSet ps).card = 0 ∨ (OAI.RandomKSAT.collisionSet ps).card = 1 := by omega
      rcases hz with hz | hz <;> simp [hz]
  have havg := OAI.RandomKSAT.favg_mono hp
  rw [hf] at havg
  apply le_trans (mul_le_mul_of_nonneg_left havg (sq_nonneg _))
  have hm : (M : ℝ) * ((M : ℝ) - 1) ≤ ((M : ℝ) + 1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (sq_nonneg (OAI.RandomKSAT.hitProbability (OAI.RandomKSAT.rootCollision (u := u) (k := 3))))) (sq_nonneg ((M : ℝ) + 1))
  have hp0 := OAI.RandomKSAT.hitProbability_nonneg (OAI.RandomKSAT.rootCollision (u := u) (k := 3))
  have hs := pow_le_pow_left₀ (mul_nonneg (sq_nonneg ((M : ℝ) + 1)) hp0) hc 2
  nlinarith only [hprod, hs]

lemma ProofSteps.collision_exp_head {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hqp : ∀ x, q x → p x) : OAI.RandomKSAT.favg (fun x : α => (if q x then (1 : ℝ) else 0) * Real.exp (if p x then (1 : ℝ) else 0)) = Real.exp 1 * OAI.RandomKSAT.hitProbability q
 := by
  classical
  have hid : (fun x : α => (if q x then (1 : ℝ) else 0) * Real.exp (if p x then (1 : ℝ) else 0)) = (fun x => Real.exp 1 * (if q x then (1 : ℝ) else 0)) := by
    funext x
    by_cases hq : q x
    · simp [hq, hqp x hq]
    · simp [hq]
  rw [hid]
  simp only [OAI.RandomKSAT.favg, OAI.RandomKSAT.hitProbability, div_eq_mul_inv, ← Finset.mul_sum]
  ring

lemma ProofSteps.collision_exp_moment {α : Type} [Fintype α] [Nonempty α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hqp : ∀ x, q x → p x) (M : ℕ) : (OAI.RandomKSAT.favg (fun x : α => Real.exp (if p x then (1 : ℝ) else 0))) * OAI.RandomKSAT.favg (fun w : Fin M → α => OAI.RandomKSAT.wordCount q w * Real.exp (OAI.RandomKSAT.wordCount p w)) = (M : ℝ) * Real.exp 1 * OAI.RandomKSAT.hitProbability q * (OAI.RandomKSAT.favg (fun x : α => Real.exp (if p x then (1 : ℝ) else 0)))^M
 := by
  classical
  let B := OAI.RandomKSAT.favg (fun x : α => Real.exp (if p x then (1 : ℝ) else 0))
  change B * _ = (M : ℝ) * Real.exp 1 * OAI.RandomKSAT.hitProbability q * B^M
  have hhead := ProofSteps.collision_exp_head p q hqp
  induction M
  · simp [OAI.RandomKSAT.wordCount, OAI.RandomKSAT.favg_const]
  rename_i M ih
  rw [OAI.RandomKSAT.favg_cons]
  have hrec (t : Fin M → α) :
      (OAI.RandomKSAT.favg fun a : α => OAI.RandomKSAT.wordCount q (Fin.cons a t) * Real.exp (OAI.RandomKSAT.wordCount p (Fin.cons a t))) =
      (Real.exp 1 * OAI.RandomKSAT.hitProbability q) * Real.exp (OAI.RandomKSAT.wordCount p t) + B * (OAI.RandomKSAT.wordCount q t * Real.exp (OAI.RandomKSAT.wordCount p t)) := by
    have hid : (fun a : α => OAI.RandomKSAT.wordCount q (Fin.cons a t) * Real.exp (OAI.RandomKSAT.wordCount p (Fin.cons a t))) = (fun a => ((if q a then (1 : ℝ) else 0) * Real.exp (if p a then (1 : ℝ) else 0)) * Real.exp (OAI.RandomKSAT.wordCount p t) + Real.exp (if p a then (1 : ℝ) else 0) * (OAI.RandomKSAT.wordCount q t * Real.exp (OAI.RandomKSAT.wordCount p t))) := by
      funext a
      simp only [OAI.RandomKSAT.wordCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.exp_add]
      ring
    rw [hid, OAI.RandomKSAT.favg_add]
    rw [← hhead]
    dsimp [B]
    simp only [OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  simp_rw [hrec]
  rw [OAI.RandomKSAT.favg_add]
  have hs (r : ℝ) (f : (Fin M → α) → ℝ) : (OAI.RandomKSAT.favg fun t => r * f t) = r * OAI.RandomKSAT.favg f := by
    simp only [OAI.RandomKSAT.favg, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hs, hs]
  have hexp : OAI.RandomKSAT.favg (fun t : Fin M → α => Real.exp (OAI.RandomKSAT.wordCount p t)) = B^M := by
    rw [← ProofSteps.exp_sum_product_average (fun x : α => if p x then (1 : ℝ) else 0) M]
    congr 1
    funext t
    congr 1
    unfold OAI.RandomKSAT.wordCount
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : p (t j) <;> simp [h]
  rw [hexp, ih, pow_succ]
  push_cast
  ring

lemma ProofSteps.collision_exp_bound {α : Type} [Fintype α] [Nonempty α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hqp : ∀ x, q x → p x) (M : ℕ) (A : ℝ) (hA : (M : ℝ) * OAI.RandomKSAT.hitProbability p ≤ A) : OAI.RandomKSAT.favg (fun w : Fin M → α => OAI.RandomKSAT.wordCount q w * Real.exp (OAI.RandomKSAT.wordCount p w)) ≤ (M : ℝ) * Real.exp 1 * OAI.RandomKSAT.hitProbability q * Real.exp ((Real.exp 1 - 1) * A)
 := by
  classical
  let B := OAI.RandomKSAT.favg (fun x : α => Real.exp (if p x then (1 : ℝ) else 0))
  have hm := ProofSteps.collision_exp_moment p q hqp M
  have he := ProofSteps.word_count_exp_bound p M A hA
  have hB : 1 ≤ B := by
    calc
      (1 : ℝ) = OAI.RandomKSAT.favg (fun _ : α => (1 : ℝ)) := (OAI.RandomKSAT.favg_const 1).symm
      _ ≤ B := OAI.RandomKSAT.favg_mono (fun x => by
        apply Real.one_le_exp_iff.mpr
        split_ifs <;> norm_num)
  have hexp : OAI.RandomKSAT.favg (fun t : Fin M → α => Real.exp (OAI.RandomKSAT.wordCount p t)) = B^M := by
    rw [← ProofSteps.exp_sum_product_average (fun x : α => if p x then (1 : ℝ) else 0) M]
    congr 1
    funext t
    congr 1
    unfold OAI.RandomKSAT.wordCount
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : p (t j) <;> simp [h]
  rw [hexp] at he
  have hX : 0 ≤ OAI.RandomKSAT.favg (fun w : Fin M → α => OAI.RandomKSAT.wordCount q w * Real.exp (OAI.RandomKSAT.wordCount p w)) := by
    apply OAI.RandomKSAT.favg_nonneg
    intro w
    apply mul_nonneg _ (Real.exp_pos _).le
    unfold OAI.RandomKSAT.wordCount
    exact Finset.sum_nonneg (fun j hj => by positivity)
  have hK : 0 ≤ (M : ℝ) * Real.exp 1 * OAI.RandomKSAT.hitProbability q := mul_nonneg (by positivity) (OAI.RandomKSAT.hitProbability_nonneg q)
  have hmul := mul_le_mul_of_nonneg_left he hK
  change B * _ = _ * B^M at hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) hX]

lemma ProofSteps.collision_weighted_average {n u M : ℕ} [Nonempty (OAI.RandomKSAT.RootData u 3)] (hn : 6 ≤ n) (hM : M + 1 ≤ 10 * n) (e : Fin 3 ⊕ Fin u ≃ Fin n) : (M + 1 : ℝ) * OAI.RandomKSAT.favg (fun ps : Fin M → OAI.RandomKSAT.RootData u 3 => ((OAI.RandomKSAT.collisionSet ps).card : ℝ) * Real.exp ((OAI.RandomKSAT.incidentSet ps).card)) ≤ 16200 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90)
 := by
  classical
  have hqp : ∀ x : OAI.RandomKSAT.RootData u 3, OAI.RandomKSAT.rootCollision x → OAI.RandomKSAT.rootIncident x := by
    intro x hx
    unfold OAI.RandomKSAT.rootCollision at hx
    unfold OAI.RandomKSAT.rootIncident
    omega
  have hmean := ProofSteps.incident_mean_bound hn (show M ≤ 10 * n by omega) e
  have hb := ProofSteps.collision_exp_bound OAI.RandomKSAT.rootIncident OAI.RandomKSAT.rootCollision hqp M 90 hmean
  simp only [OAI.RandomKSAT.wordCount_incident, OAI.RandomKSAT.wordCount_collision] at hb
  have hc := ProofSteps.collision_horizon_bound hn hM e
  have hp := OAI.RandomKSAT.hitProbability_nonneg (OAI.RandomKSAT.rootCollision (u := u) (k := 3))
  have hscale : ((M : ℝ) + 1) * M * OAI.RandomKSAT.hitProbability (OAI.RandomKSAT.rootCollision (u := u) (k := 3)) ≤ 16200 := by
    push_cast at hc
    nlinarith
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (M : ℝ) + 1 by positivity)
  have hc' := mul_le_mul_of_nonneg_right hscale (show 0 ≤ Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90) by positivity)
  nlinarith

lemma ProofSteps.deletionQ_exp_bound (Z : ℕ) : OAI.RandomKSAT.deletionQ 3 (max 1 Z) ≤ 6 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * Real.exp Z
 := by
  unfold OAI.RandomKSAT.deletionQ
  have hd : (1 : ℝ) ≤ (max 1 Z : ℕ) := by exact_mod_cast le_max_left 1 Z
  have hp : ((max 1 Z : ℕ) : ℝ) ^ OAI.RandomKSAT.lifetimeBeta 3 ≤ ((max 1 Z : ℕ) : ℝ) ^ (3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hd
    norm_num [OAI.RandomKSAT.lifetimeBeta]
  have hp' : ((max 1 Z : ℕ) : ℝ) ^ OAI.RandomKSAT.lifetimeBeta 3 ≤ ((max 1 Z : ℕ) : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact hp
  have hz : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hm : ((max 1 Z : ℕ) : ℝ) ≤ 1 + (Z : ℝ) := by
    rw [Nat.cast_max]
    simp only [Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hcube : ((max 1 Z : ℕ) : ℝ) ^ (3 : ℕ) ≤ 6 * Real.exp 1 * Real.exp Z :=
    (pow_le_pow_left₀ (by positivity) hm 3).trans (OAI.RandomKSAT.one_add_cube_le_exp hz)
  have hpow : (0 : ℝ) ≤ ((max 1 Z : ℕ) : ℝ) ^ OAI.RandomKSAT.lifetimeBeta 3 := Real.rpow_nonneg (by positivity) _
  have hfirst := mul_le_mul_of_nonneg_right (le_abs_self (OAI.RandomKSAT.lifetimeC 3 + 1)) hpow
  have hsecond := mul_le_mul_of_nonneg_left (hp'.trans hcube) (abs_nonneg (OAI.RandomKSAT.lifetimeC 3 + 1))
  nlinarith

lemma ProofSteps.delay_collision_cases (D : ℝ) (M Z V : ℕ) (hzero : V = 0 → D ≤ 48 * (OAI.RandomKSAT.lifetimeC 3 + 1) * ((max 1 Z : ℕ) : ℝ)^3) (hone : V ≤ 1 → D ≤ 2 * (M : ℝ) * OAI.RandomKSAT.deletionQ 3 (max 1 Z)) (hdet : D ≤ ((M : ℝ) + 1)^2) : D ≤ 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * ((max 1 Z : ℕ) : ℝ)^3 + 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * ((M : ℝ) + 1) * ((V : ℝ) * Real.exp Z) + ((M : ℝ) + 1)^2 * (if 2 ≤ V then (1 : ℝ) else 0)
 := by
  have hq := ProofSteps.deletionQ_exp_bound Z
  have hC := abs_nonneg (OAI.RandomKSAT.lifetimeC 3 + 1)
  have hCa := le_abs_self (OAI.RandomKSAT.lifetimeC 3 + 1)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hV : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have heZ : 0 < Real.exp (Z : ℝ) := Real.exp_pos _
  by_cases hv0 : V = 0
  · have hz := hzero hv0
    simp only [hv0, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.reduceLeDiff, ↓reduceIte]
    have hc := mul_le_mul_of_nonneg_right hCa (show (0 : ℝ) ≤ ((max 1 Z : ℕ) : ℝ)^3 by positivity)
    nlinarith
  by_cases hv1 : V ≤ 1
  · have hv : V = 1 := by omega
    have ho := hone hv1
    have hmul := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity)
    have hbase : 0 ≤ 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * ((max 1 Z : ℕ) : ℝ)^3 := by positivity
    have hextra : 0 ≤ |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * Real.exp (Z : ℝ) := by positivity
    simp only [hv, Nat.cast_one, one_mul, Nat.reduceLeDiff, ↓reduceIte, mul_zero, add_zero]
    nlinarith
  have hv2 : 2 ≤ V := by omega
  rw [if_pos hv2, mul_one]
  have hb : 0 ≤ 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * ((max 1 Z : ℕ) : ℝ)^3 := by positivity
  have hc : 0 ≤ 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * ((M : ℝ) + 1) * ((V : ℝ) * Real.exp Z) := by positivity
  linarith

lemma ProofSteps.collision_majorant_average {n u M : ℕ} [Nonempty (OAI.RandomKSAT.RootData u 3)] (hn : 6 ≤ n) (hM : M + 1 ≤ 10 * n) (e : Fin 3 ⊕ Fin u ≃ Fin n) : OAI.RandomKSAT.favg (fun ps : Fin M → OAI.RandomKSAT.RootData u 3 => 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * ((max 1 (OAI.RandomKSAT.incidentSet ps).card : ℕ) : ℝ)^3 + 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * ((M : ℝ) + 1) * (((OAI.RandomKSAT.collisionSet ps).card : ℝ) * Real.exp (OAI.RandomKSAT.incidentSet ps).card) + ((M : ℝ) + 1)^2 * (if 2 ≤ (OAI.RandomKSAT.collisionSet ps).card then (1 : ℝ) else 0)) ≤ 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * (6 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90)) + 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * (16200 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90)) + (16200 : ℝ)^2
 := by
  classical
  have hmean := ProofSteps.incident_mean_bound hn (show M ≤ 10 * n by omega) e
  have hcube := ProofSteps.incident_cube_average 90 hmean
  have hweighted := ProofSteps.collision_weighted_average hn hM e
  have hmultiple := ProofSteps.multiple_collision_average hn hM e
  rw [OAI.RandomKSAT.favg_add, OAI.RandomKSAT.favg_add]
  have hscale (a : ℝ) (f : (Fin M → OAI.RandomKSAT.RootData u 3) → ℝ) : OAI.RandomKSAT.favg (fun ps => a * f ps) = a * OAI.RandomKSAT.favg f := by
    unfold OAI.RandomKSAT.favg
    rw [← Finset.mul_sum]
    ring
  rw [hscale, hscale, hscale]
  have hc := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 48 * |OAI.RandomKSAT.lifetimeC 3 + 1| by positivity)
  have hw := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 by positivity)
  nlinarith

lemma ProofSteps.delay_uniform_bound :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ i : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))),
 (let indicator : Prop → ℝ := fun P => @ite ℝ P (Classical.propDecidable P) 1 0
  let sat : ((s : {s : Finset (Fin n) // s.card = 3}) × (s.val → Bool)) → (Fin n → Bool) → Prop := fun c a => ∃ v, a v.val = c.2 v
  (∑ cs : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))) → ((s : {s : Finset (Fin n) // s.card = 3}) × (s.val → Bool)),
    ((∑ m : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))), indicator (∃ a, ∀ j : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))), j.val < m.val → j ≠ i → sat (cs j) a)) -
     (∑ m : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))), indicator (∃ a, ∀ j : Fin (Nat.floor ((10 : ℝ) * (n : ℝ))), j.val < m.val → sat (cs j) a))) ^ (2 : ℕ)) /
   (Fintype.card (Fin (Nat.floor ((10 : ℝ) * (n : ℝ))) → ((s : {s : Finset (Fin n) // s.card = 3}) × (s.val → Bool))) : ℝ)) ≤ C
 := by
  classical
  refine ⟨(48 * |OAI.RandomKSAT.lifetimeC 3 + 1| * (6 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90)) + 12 * |OAI.RandomKSAT.lifetimeC 3 + 1| * Real.exp 1 * (16200 * Real.exp 1 * Real.exp ((Real.exp 1 - 1) * 90)) + (16200 : ℝ)^2), by positivity, ?_⟩
  intro n hn i
  trans OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 => (OAI.RandomKSAT.omittedTime i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ))
  apply le_of_eq
  simp only [OAI.RandomKSAT.favg, OAI.RandomKSAT.omittedTime, OAI.RandomKSAT.finiteTime, OAI.RandomKSAT.finiteSAT, OAI.RandomKSAT.Satisfies]
  simp only [OAI.RandomKSAT.cap, OAI.RandomKSAT.Clause]
  congr 1
  apply Finset.sum_congr rfl
  intro cs hcs
  congr 2 <;> apply Finset.sum_congr rfl <;> intro m hm <;> congr 1
  change Fin (OAI.RandomKSAT.cap n 10) at i
  change OAI.RandomKSAT.favg (fun cs : Fin (OAI.RandomKSAT.cap n 10) → OAI.RandomKSAT.Clause n 3 => (@OAI.RandomKSAT.omittedTime n 3 (OAI.RandomKSAT.cap n 10) i cs - OAI.RandomKSAT.finiteTime cs) ^ (2 : ℕ)) ≤ _
  have hn3 : 3 ≤ n := by omega
  have hbridge := @ProofSteps.deletion_square_no_collision_refresh
  have hcap : OAI.RandomKSAT.cap n 10 = 10 * n := by
    unfold OAI.RandomKSAT.cap
    norm_cast
    exact Nat.floor_natCast _
  have hcap_pos : 0 < OAI.RandomKSAT.cap n 10 := by
    rw [hcap]
    omega
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcap_pos)
  revert i
  rw [hM]
  intro i
  rw [ProofSteps.favg_insert_coordinate i]
  letI := OAI.RandomKSAT.clause_nonempty n 3 hn3
  apply ProofSteps.favg_le_of_pointwise
  intro c
  obtain ⟨e, a, hc⟩ := OAI.RandomKSAT.clause_root_presentation c
  have hu : 3 ≤ n - 3 := by omega
  have hMu : M ≤ 20 * (n - 3) := by omega
  rw [ProofSteps.clause_stream_refresh_average hu e a]
  have hzero := ProofSteps.finite_no_collision_delay_bound hu hMu e i c a hc
  have hone := ProofSteps.finite_one_collision_delay_bound hu e i c a hc
  have hdet := @ProofSteps.finite_delay_square_bound
  have hinc := OAI.RandomKSAT.rootIncident_scaled hn3 e
  have hmean := ProofSteps.incident_mean_bound hn (show M ≤ 10*n by omega) e
  have hcube := @ProofSteps.incident_cube_exp_bound
  letI : Nonempty (OAI.RandomKSAT.RootData (n - 3) 3) := ⟨(OAI.RandomKSAT.splitClauseEquiv e).symm c⟩
  have hexp := ProofSteps.word_count_exp_bound (OAI.RandomKSAT.rootIncident (u := n - 3) (k := 3)) M 90 hmean
  have hthird := ProofSteps.incident_cube_average 90 hmean
  have hcoll := ProofSteps.collision_horizon_bound hn (show M + 1 ≤ 10*n by omega) e
  have hweighted := ProofSteps.collision_weighted_average hn (show M + 1 ≤ 10*n by omega) e
  have hmultiple := ProofSteps.multiple_collision_average hn (show M + 1 ≤ 10*n by omega) e
  refine le_trans (OAI.RandomKSAT.favg_mono ?_) (ProofSteps.collision_majorant_average hn (show M + 1 ≤ 10 * n by omega) e)
  intro ps
  apply ProofSteps.delay_collision_cases _ M (OAI.RandomKSAT.incidentSet ps).card (OAI.RandomKSAT.collisionSet ps).card (hzero ps) (hone ps)
  letI := OAI.RandomKSAT.clause_nonempty (n - 3) 3 hu
  letI := OAI.RandomKSAT.clause_nonempty (n - 3) (3 - 1) (by omega)
  apply ProofSteps.favg_le_of_pointwise
  intro z
  simpa only [Nat.cast_succ] using hdet i (i.insertNth c (fun j => OAI.RandomKSAT.mergeClause e (OAI.RandomKSAT.refreshData a (ps j) (z j)).1 (OAI.RandomKSAT.refreshData a (ps j) (z j)).2))

lemma ProofSteps.capped_variance_linear : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 6 ≤ n →
 (let Clause := (s : {s : Finset (Fin n) // s.card = 3}) × (s.val → Bool)
  letI : MeasurableSpace Clause := ⊤
  ProbabilityTheory.variance
   (fun ω : ℕ → Clause => ((min (sInf ((fun m : ℕ => (m : ℕ∞)) '' {m | ¬ ∃ a : Fin n → Bool, ∀ j : ℕ, j < m → ∃ v, a v.val = (ω j).2 v})) (Nat.floor ((10 : ℝ) * (n : ℝ)) : ℕ∞)).toNat : ℝ))
   (MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set Clause)))) ≤ D * (n : ℝ)
 := by
  change ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 6 ≤ n → ProbabilityTheory.variance (OAI.RandomKSAT.T 10) (OAI.RandomKSAT.streamLaw n 3) ≤ D * (n : ℝ)
  obtain ⟨C, hC, hper⟩ := ProofSteps.delay_uniform_bound
  apply ProofSteps.capped_variance_from_uniform C hC
  intro n hn i
  specialize hper n hn i
  simp only [OAI.RandomKSAT.favg, OAI.RandomKSAT.omittedTime, OAI.RandomKSAT.finiteTime, OAI.RandomKSAT.finiteSAT, OAI.RandomKSAT.Satisfies, OAI.RandomKSAT.cap, OAI.RandomKSAT.Clause]
  convert hper using 1
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro cs hcs
  congr 2 <;> apply Finset.sum_congr rfl <;> intro m hm <;> congr 1

lemma ProofSteps.small_n_variance_bound (n : ℕ) (hn : 3 ≤ n) (hn6 : n < 6) : Random3Sat.varHit n ≤ 10240 * (n : ℝ)
 := by
  have hsecond := ProofSteps.small_n_second_moment n hn hn6
  unfold Random3Sat.varHit
  exact (sub_le_self _ (sq_nonneg (Random3Sat.expHit n))).trans hsecond

lemma ProofSteps.cap_ten_above_threshold : OAI.RandomKSAT.U 3 ≤ 10
 := by
  unfold OAI.RandomKSAT.U
  norm_num
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
  have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  apply (div_le_iff₀ (by linarith : 0 < -Real.log (7 / 8 : ℝ))).2
  linarith

lemma ProofSteps.uncapped_stream_variance_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ProbabilityTheory.variance (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n 3 → ℝ) (OAI.RandomKSAT.streamLaw n 3) ≤ C * (n : ℝ)
 := by
  obtain ⟨D, hD, hcap⟩ := ProofSteps.capped_variance_linear
  refine ⟨2 * D + 2 * |OAI.RandomKSAT.bridgeC 3|, by positivity, ?_⟩
  intro n hn
  have hremove := OAI.RandomKSAT.H_variance_le_cap (n := n) (k := 3) (by omega) (by omega) ProofSteps.cap_ten_above_threshold
  have hc : ProbabilityTheory.variance (OAI.RandomKSAT.T 10 : OAI.RandomKSAT.Stream n 3 → ℝ) (OAI.RandomKSAT.streamLaw n 3) ≤ D * (n : ℝ) := hcap n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hb := le_abs_self (OAI.RandomKSAT.bridgeC 3)
  have hmul := mul_le_mul_of_nonneg_left hn1 (abs_nonneg (OAI.RandomKSAT.bridgeC 3))
  nlinarith

lemma ProofSteps.encoded_clause_support (n : ℕ) (c : OAI.RandomKSAT.Clause n 3) : Random3Sat.Clause.support (fun v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none) = c.1.val
 := by
  classical
  ext v
  by_cases hv : v ∈ c.1.val
  · simp [Random3Sat.Clause.support, hv]
  · simp [Random3Sat.Clause.support, hv]

lemma ProofSteps.clause_representation_sat (n : ℕ) (c : OAI.RandomKSAT.Clause n 3) (a : Fin n → Bool) : Random3Sat.Clause.Sat (fun v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none) a ↔ OAI.RandomKSAT.Satisfies c a
 := by
  classical
  unfold Random3Sat.Clause.Sat OAI.RandomKSAT.Satisfies
  constructor
  · rintro ⟨v, hv⟩
    by_cases h : v ∈ c.1.val
    · exact ⟨⟨v, h⟩, (Option.some.inj (by simpa [h] using hv)).symm⟩
    · simp [h] at hv
  · rintro ⟨v, hv⟩
    refine ⟨v.val, ?_⟩
    simpa [v.property] using congrArg some hv.symm

lemma ProofSteps.clause_encoding_surjective (n : ℕ) (f : Random3Sat.Clause n) (hf : f ∈ Random3Sat.properClauses n) : ∃ c : OAI.RandomKSAT.Clause n 3, (fun v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none) = f
 := by
  classical
  have hs : f.support.card = 3 := by simpa [Random3Sat.properClauses] using hf
  refine ⟨⟨⟨f.support, hs⟩, fun v => (f v.val).getD false⟩, ?_⟩
  funext v
  by_cases hv : v ∈ f.support
  · simp only [hv, dite_true]
    have hn : f v ≠ none := by simpa [Random3Sat.Clause.support] using hv
    cases he : f v with
    | none => exact False.elim (hn he)
    | some b => rfl
  · have hn : f v = none := by simpa [Random3Sat.Clause.support] using hv
    simp [hv, hn]

lemma ProofSteps.clause_encoding_injective (n : ℕ) : Function.Injective (fun c : OAI.RandomKSAT.Clause n 3 => (fun v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none))
 := by
  classical
  intro c d h
  have hs : c.1.val = d.1.val := (ProofSteps.encoded_clause_support n c).symm.trans ((congrArg (fun f : Random3Sat.Clause n => f.support) h).trans (ProofSteps.encoded_clause_support n d))
  have hs' : c.1 = d.1 := Subtype.ext hs
  rcases c with ⟨s, f⟩
  rcases d with ⟨t, g⟩
  dsimp at hs'
  cases hs'
  congr 1
  funext v
  have hv := congrFun h v.val
  simpa [v.property] using hv

lemma ProofSteps.clause_representation_equiv (n : ℕ) : ∃ e : OAI.RandomKSAT.Clause n 3 ≃ {f : Random3Sat.Clause n // f ∈ Random3Sat.properClauses n}, ∀ c, (e c).val = (fun v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none)
 := by
  classical
  let enc : OAI.RandomKSAT.Clause n 3 → Random3Sat.Clause n := fun c v => if h : v ∈ c.1.val then some (c.2 ⟨v, h⟩) else none
  have hmem (c : OAI.RandomKSAT.Clause n 3) : enc c ∈ Random3Sat.properClauses n := by
    simp only [Random3Sat.properClauses, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (congrArg Finset.card (ProofSteps.encoded_clause_support n c)).trans c.1.property
  let f : OAI.RandomKSAT.Clause n 3 → {f : Random3Sat.Clause n // f ∈ Random3Sat.properClauses n} := fun c => ⟨enc c, hmem c⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      exact ProofSteps.clause_encoding_injective n (congrArg Subtype.val h)
    · intro d
      obtain ⟨c, hc⟩ := ProofSteps.clause_encoding_surjective n d.val d.property
      exact ⟨c, Subtype.ext hc⟩
  exact ⟨Equiv.ofBijective f hf, fun c => rfl⟩

lemma ProofSteps.clause_tuple_representation_equiv (n m : ℕ) (e : OAI.RandomKSAT.Clause n 3 ≃ {f : Random3Sat.Clause n // f ∈ Random3Sat.properClauses n}) : ∃ E : (Fin m → OAI.RandomKSAT.Clause n 3) ≃ {w : Fin m → Random3Sat.Clause n // w ∈ Random3Sat.clauseTuples n m}, ∀ w i, (E w).val i = (e (w i)).val
 := by
  classical
  have hmem (w : Fin m → OAI.RandomKSAT.Clause n 3) : (fun i => (e (w i)).val) ∈ Random3Sat.clauseTuples n m := by
    simp only [Random3Sat.clauseTuples, Fintype.mem_piFinset]
    exact fun i => (e (w i)).property
  let f : (Fin m → OAI.RandomKSAT.Clause n 3) → {w : Fin m → Random3Sat.Clause n // w ∈ Random3Sat.clauseTuples n m} := fun w => ⟨fun i => (e (w i)).val, hmem w⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w z h
      funext i
      apply e.injective
      apply Subtype.ext
      exact congrFun (congrArg Subtype.val h) i
    · intro w
      have hw (i : Fin m) : w.val i ∈ Random3Sat.properClauses n := by
        exact (Fintype.mem_piFinset.mp w.property) i
      refine ⟨fun i => e.symm ⟨w.val i, hw i⟩, ?_⟩
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply ⟨w.val i, hw i⟩)
  exact ⟨Equiv.ofBijective f hf, fun w i => rfl⟩

lemma ProofSteps.clause_tuple_representation_sat (n m : ℕ) (w : Fin m → OAI.RandomKSAT.Clause n 3) : Random3Sat.Satisfiable (fun i v => if h : v ∈ (w i).1.val then some ((w i).2 ⟨v, h⟩) else none) ↔ OAI.RandomKSAT.finiteSAT w m
 := by
  classical
  unfold Random3Sat.Satisfiable OAI.RandomKSAT.finiteSAT
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun i _ => (ProofSteps.clause_representation_sat n (w i) a).mp (ha i)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun i => (ProofSteps.clause_representation_sat n (w i) a).mpr (ha i i.isLt)⟩

lemma ProofSteps.satisfiable_tuple_count_bridge (n m : ℕ) : ((Random3Sat.clauseTuples n m).filter Random3Sat.Satisfiable).card = Nat.card {w : Fin m → OAI.RandomKSAT.Clause n 3 // OAI.RandomKSAT.finiteSAT w m}
 := by
  classical
  obtain ⟨e, he⟩ := ProofSteps.clause_representation_equiv n
  obtain ⟨E, hE⟩ := ProofSteps.clause_tuple_representation_equiv n m e
  have hsat (w : Fin m → OAI.RandomKSAT.Clause n 3) : OAI.RandomKSAT.finiteSAT w m ↔ Random3Sat.Satisfiable (E w).val := by
    have hw : (E w).val = (fun i v => if h : v ∈ (w i).1.val then some ((w i).2 ⟨v, h⟩) else none) := funext (fun i => (hE w i).trans (he (w i)))
    rw [hw]
    exact (ProofSteps.clause_tuple_representation_sat n m w).symm
  let es := E.subtypeEquiv (p := fun w => OAI.RandomKSAT.finiteSAT w m) (q := fun w => Random3Sat.Satisfiable w.val) hsat
  let ef : {b : {w : Fin m → Random3Sat.Clause n // w ∈ Random3Sat.clauseTuples n m} // Random3Sat.Satisfiable b.val} ≃ {w : Fin m → Random3Sat.Clause n // w ∈ (Random3Sat.clauseTuples n m).filter Random3Sat.Satisfiable} :=
    { toFun := fun b => ⟨b.val.val, Finset.mem_filter.mpr ⟨b.val.property, b.property⟩⟩
      invFun := fun w => ⟨⟨w.val, (Finset.mem_filter.mp w.property).1⟩, (Finset.mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Nat.card_congr (es.trans ef)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc.symm

lemma ProofSteps.survival_finite_average (n m : ℕ) : Random3Sat.survival n m = OAI.RandomKSAT.favg (fun w : Fin m → OAI.RandomKSAT.Clause n 3 => @ite ℝ (OAI.RandomKSAT.finiteSAT w m) (Classical.propDecidable _) 1 0)
 := by
  classical
  obtain ⟨e, he⟩ := ProofSteps.clause_representation_equiv n
  have hc : Fintype.card (OAI.RandomKSAT.Clause n 3) = (Random3Sat.properClauses n).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  unfold Random3Sat.survival OAI.RandomKSAT.favg
  rw [ProofSteps.satisfiable_tuple_count_bridge]
  simp only [Fintype.card_fun, Fintype.card_fin, hc, Nat.cast_pow]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma ProofSteps.survival_stream_bridge (n m : ℕ) (hn : 3 ≤ n) : Random3Sat.survival n m = (OAI.RandomKSAT.streamLaw n 3 {ω | OAI.RandomKSAT.PrefixSAT ω m}).toReal
 := by
  classical
  rw [← OAI.RandomKSAT.finiteSAT_probability (M := m) hn (le_refl m)]
  exact ProofSteps.survival_finite_average n m

lemma ProofSteps.survival_firstFailure_bridge (n m : ℕ) (hn : 3 ≤ n) : Random3Sat.survival n m = (OAI.RandomKSAT.streamLaw n 3 {ω | (m : ℕ∞) < OAI.RandomKSAT.firstFailure ω}).toReal
 := by
  rw [ProofSteps.survival_stream_bridge n m hn]
  have he : {ω : OAI.RandomKSAT.Stream n 3 | OAI.RandomKSAT.PrefixSAT ω m} = {ω | (m : ℕ∞) < OAI.RandomKSAT.firstFailure ω} := by
    ext ω
    exact (OAI.RandomKSAT.lt_firstFailure_iff ω m).symm
  rw [he]

lemma ProofSteps.survival_H_bridge (n m : ℕ) (hn : 3 ≤ n) : Random3Sat.survival n m = (OAI.RandomKSAT.streamLaw n 3 {ω | (m : ℝ) < OAI.RandomKSAT.H ω}).toReal
 := by
  rw [ProofSteps.survival_firstFailure_bridge n m hn]
  congr 1
  apply MeasureTheory.measure_congr
  filter_upwards [OAI.RandomKSAT.firstFailure_finite_ae hn] with ω hω
  unfold OAI.RandomKSAT.H
  have he := ENat.coe_toNat (ne_of_lt hω)
  rw [← he]
  simp

lemma ProofSteps.H_tail_sum (n : ℕ) (ω : OAI.RandomKSAT.Stream n 3) : OAI.RandomKSAT.H ω = ∑' m : ℕ, @ite ℝ ((m : ℝ) < OAI.RandomKSAT.H ω) (Classical.propDecidable _) 1 0
 := by
  classical
  unfold OAI.RandomKSAT.H
  let q := (OAI.RandomKSAT.firstFailure ω).toNat
  change (q : ℝ) = ∑' m : ℕ, if (m : ℝ) < (q : ℝ) then (1 : ℝ) else 0
  rw [tsum_eq_sum (s := Finset.range q)]
  · trans ∑ b ∈ Finset.range q, (1 : ℝ)
    · simp
    · apply Finset.sum_congr rfl
      intro b hb
      simp only [Nat.cast_lt, if_pos (Finset.mem_range.mp hb)]
  · intro b hb
    have hb' : ¬ b < q := by simpa only [Finset.mem_range] using hb
    simp [Nat.cast_lt, hb']

lemma ProofSteps.integral_H_tail_indicator (n m : ℕ) (hn : 3 ≤ n) : (∫ ω : OAI.RandomKSAT.Stream n 3, @ite ℝ ((m : ℝ) < OAI.RandomKSAT.H ω) (Classical.propDecidable _) 1 0 ∂OAI.RandomKSAT.streamLaw n 3) = Random3Sat.survival n m
 := by
  classical
  rw [ProofSteps.survival_H_bridge n m hn]
  have hs : MeasurableSet {ω : OAI.RandomKSAT.Stream n 3 | (m : ℝ) < OAI.RandomKSAT.H ω} := measurableSet_lt measurable_const (OAI.RandomKSAT.measurable_H n 3)
  exact MeasureTheory.integral_indicator_one hs

lemma ProofSteps.integrable_H_tail_indicator (n m : ℕ) (hn : 3 ≤ n) : MeasureTheory.Integrable (fun ω : OAI.RandomKSAT.Stream n 3 => @ite ℝ ((m : ℝ) < OAI.RandomKSAT.H ω) (Classical.propDecidable _) 1 0) (OAI.RandomKSAT.streamLaw n 3)
 := by
  classical
  letI := OAI.RandomKSAT.streamLaw_probability n 3 hn
  have hs : MeasurableSet {ω : OAI.RandomKSAT.Stream n 3 | (m : ℝ) < OAI.RandomKSAT.H ω} := measurableSet_lt measurable_const (OAI.RandomKSAT.measurable_H n 3)
  exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hs

lemma ProofSteps.expHit_integral_bridge (n : ℕ) (hn : 3 ≤ n) : Random3Sat.expHit n = ∫ ω : OAI.RandomKSAT.Stream n 3, OAI.RandomKSAT.H ω ∂OAI.RandomKSAT.streamLaw n 3
 := by
  classical
  let F : ℕ → OAI.RandomKSAT.Stream n 3 → ℝ := fun m ω => if (m : ℝ) < OAI.RandomKSAT.H ω then 1 else 0
  have hi : ∀ m, MeasureTheory.Integrable (F m) (OAI.RandomKSAT.streamLaw n 3) := fun m => ProofSteps.integrable_H_tail_indicator n m hn
  have he : ∀ m, (∫ ω, ‖F m ω‖ ∂OAI.RandomKSAT.streamLaw n 3) = Random3Sat.survival n m := by
   intro m
   simpa only [F, apply_ite, norm_one, norm_zero] using ProofSteps.integral_H_tail_indicator n m hn
  have ht := MeasureTheory.integral_tsum_of_summable_integral_norm hi ((ProofSteps.survival_summable n hn).congr (fun m => (he m).symm))
  calc
   Random3Sat.expHit n = ∑' m, ∫ ω, F m ω ∂OAI.RandomKSAT.streamLaw n 3 := by
    unfold Random3Sat.expHit
    apply tsum_congr
    intro m
    exact (ProofSteps.integral_H_tail_indicator n m hn).symm
   _ = ∫ ω, ∑' m, F m ω ∂OAI.RandomKSAT.streamLaw n 3 := ht
   _ = ∫ ω, OAI.RandomKSAT.H ω ∂OAI.RandomKSAT.streamLaw n 3 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with ω
    exact (ProofSteps.H_tail_sum n ω).symm

lemma ProofSteps.H_sq_tail_sum (n : ℕ) (ω : OAI.RandomKSAT.Stream n 3) : (OAI.RandomKSAT.H ω)^2 = ∑' m : ℕ, (2 * (m : ℝ) + 1) * @ite ℝ ((m : ℝ) < OAI.RandomKSAT.H ω) (Classical.propDecidable _) 1 0
 := by
  classical
  unfold OAI.RandomKSAT.H
  let q := (OAI.RandomKSAT.firstFailure ω).toNat
  change (q : ℝ)^2 = ∑' m : ℕ, (2 * (m : ℝ) + 1) * (if (m : ℝ) < (q : ℝ) then 1 else 0)
  rw [tsum_eq_sum (s := Finset.range q)]
  · trans ∑ b ∈ Finset.range q, (2 * (b : ℝ) + 1)
    · have hs : ∀ r : ℕ, (r : ℝ)^2 = ∑ b ∈ Finset.range r, (2 * (b : ℝ) + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ← ih]
          push_cast
          ring
      exact hs q
    · apply Finset.sum_congr rfl
      intro b hb
      simp only [Nat.cast_lt, if_pos (Finset.mem_range.mp hb), mul_one]
  · intro b hb
    have hb' : ¬ b < q := by simpa only [Finset.mem_range] using hb
    simp [Nat.cast_lt, hb']

lemma ProofSteps.expHitSq_integral_bridge (n : ℕ) (hn : 3 ≤ n) : Random3Sat.expHitSq n = ∫ ω : OAI.RandomKSAT.Stream n 3, (OAI.RandomKSAT.H ω)^2 ∂OAI.RandomKSAT.streamLaw n 3
 := by
  classical
  let F : ℕ → OAI.RandomKSAT.Stream n 3 → ℝ := fun m ω => (2 * (m : ℝ) + 1) * (if (m : ℝ) < OAI.RandomKSAT.H ω then 1 else 0)
  have hi : ∀ m, MeasureTheory.Integrable (F m) (OAI.RandomKSAT.streamLaw n 3) := fun m => (ProofSteps.integrable_H_tail_indicator n m hn).const_mul _
  have he : ∀ m, (∫ ω, F m ω ∂OAI.RandomKSAT.streamLaw n 3) = (2 * (m : ℝ) + 1) * Random3Sat.survival n m := by
   intro m
   dsimp [F]
   rw [MeasureTheory.integral_const_mul, ProofSteps.integral_H_tail_indicator n m hn]
  have hnonneg : ∀ m ω, 0 ≤ F m ω := by
   intro m ω
   dsimp [F]
   split_ifs <;> positivity
  have hen : ∀ m, (∫ ω, ‖F m ω‖ ∂OAI.RandomKSAT.streamLaw n 3) = (2 * (m : ℝ) + 1) * Random3Sat.survival n m := by
   intro m
   simp_rw [Real.norm_of_nonneg (hnonneg m _)]
   exact he m
  have ht := MeasureTheory.integral_tsum_of_summable_integral_norm hi ((ProofSteps.weighted_survival_summable n hn).congr (fun m => (hen m).symm))
  calc
   Random3Sat.expHitSq n = ∑' m, ∫ ω, F m ω ∂OAI.RandomKSAT.streamLaw n 3 := by
    unfold Random3Sat.expHitSq
    apply tsum_congr
    intro m
    exact (he m).symm
   _ = ∫ ω, ∑' m, F m ω ∂OAI.RandomKSAT.streamLaw n 3 := ht
   _ = ∫ ω, (OAI.RandomKSAT.H ω)^2 ∂OAI.RandomKSAT.streamLaw n 3 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with ω
    exact (ProofSteps.H_sq_tail_sum n ω).symm

lemma ProofSteps.variance_representation_bridge (n : ℕ) (hn : 3 ≤ n) : Random3Sat.varHit n = ProbabilityTheory.variance (OAI.RandomKSAT.H : OAI.RandomKSAT.Stream n 3 → ℝ) (OAI.RandomKSAT.streamLaw n 3)
 := by
  letI := OAI.RandomKSAT.streamLaw_probability n 3 hn
  have hL2 := OAI.RandomKSAT.H_memLp_two (by norm_num : 1 ≤ 3) hn
  rw [ProbabilityTheory.variance_eq_sub hL2]
  unfold Random3Sat.varHit
  rw [ProofSteps.expHitSq_integral_bridge n hn, ProofSteps.expHit_integral_bridge n hn]
  rfl
