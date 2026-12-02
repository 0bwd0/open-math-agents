import OMAStatements.S_mo_344228
import Mathlib

namespace W245B

open MeasureTheory ProbabilityTheory Set

noncomputable def p (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j + 2)

noncomputable def v (j : ℕ) : Fin 2 → ℝ := ![(j:ℝ)^2, -(j:ℝ)^2]

noncomputable def μ : Measure (Fin 2 → ℝ) :=
  Measure.sum (fun j : ℕ => ENNReal.ofReal (p j) • (Measure.dirac (v j) + Measure.dirac (-v j)))

lemma p_nonneg (j : ℕ) : 0 ≤ p j := by unfold p; positivity

lemma sum_p : ∑' j, 2 * p j = 1 := by
  have : (fun j => 2 * p j) = fun j => (1/2:ℝ) * (1/2:ℝ)^j := by
    funext j; unfold p; rw [pow_add]; ring
  rw [this, tsum_mul_left, tsum_geometric_two]; norm_num

lemma summable_p : Summable (fun j => 2 * p j) := by
  have : (fun j => 2 * p j) = fun j => (1/2:ℝ) * (1/2:ℝ)^j := by
    funext j; unfold p; rw [pow_add]; ring
  rw [this]; exact (summable_geometric_two).mul_left _

instance : IsProbabilityMeasure μ := by
  constructor
  unfold μ
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  have : ∀ j, ENNReal.ofReal (p j) * (1 + 1) = ENNReal.ofReal (2 * p j) := by
    intro j
    rw [ENNReal.ofReal_mul (by norm_num), mul_comm]; norm_num
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := p_nonneg j; positivity) summable_p, sum_p]
  simp

lemma integ_term (j : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    Integrable f (ENNReal.ofReal (p j) • (Measure.dirac (v j) + Measure.dirac (-v j))) := by
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_add_measure).2 ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

lemma integral_term (j : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal (p j) • (Measure.dirac (v j) + Measure.dirac (-v j))) =
      p j * (f (v j) + f (-v j)) := by
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (p_nonneg j), smul_eq_mul]

lemma integrable_coord (c : Fin 2) : Integrable (fun x : Fin 2 → ℝ => x c) μ := by
  unfold μ
  refine integrable_sum_measure (fun j => integ_term j _) ?_
  simp_rw [integral_term]
  have hv : ∀ j, ‖v j c‖ + ‖(-v j) c‖ = 2 * (j:ℝ)^2 := by
    intro j
    fin_cases c <;> simp [v] <;> ring
  simp_rw [hv]
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1/2) (by norm_num)
  have : (fun j : ℕ => p j * (2 * (j:ℝ)^2)) = fun j : ℕ => (1/2:ℝ) * ((j:ℝ)^2 * (1/2:ℝ)^j) := by
    funext j; unfold p; rw [pow_add]; ring
  rw [this]; exact hs.mul_left _

lemma mean_coord (c : Fin 2) : ∫ x, x c ∂μ = 0 := by
  have h := integral_sum_measure (integrable_coord c)
  unfold μ at h ⊢
  rw [h]
  simp_rw [integral_term]
  have : ∀ j, p j * (v j c + (-v j) c) = 0 := by intro j; simp
  simp_rw [this]; simp

lemma D_meas : MeasurableSet {w : Fin 2 → ℝ | w 1 = -w 0} :=
  measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0).neg

lemma mu_Dc : μ {w : Fin 2 → ℝ | w 1 = -w 0}ᶜ = 0 := by
  unfold μ
  rw [Measure.sum_apply _ D_meas.compl]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ D_meas.compl, Measure.dirac_apply' _ D_meas.compl]
  simp [v]

lemma mu_single (j : ℕ) : ENNReal.ofReal (p j) ≤ μ {v j} := by
  refine le_trans ?_ (Measure.le_sum _ j {v j})
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  calc ENNReal.ofReal (p j) = ENNReal.ofReal (p j) * 1 := by simp
    _ ≤ _ := by gcongr; exact le_self_add

lemma mu_compl (j : ℕ) : μ {v j}ᶜ ≤ 1 - ENNReal.ofReal (p j) := by
  rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
  exact tsub_le_tsub_left (mu_single j) _

lemma position_succ {m : ℕ} (x : Fin m → Fin 2 → ℝ) (i : Fin m) (c : Fin 2) :
    OMA.S_mo_344228.position x (i.val + 1) c = OMA.S_mo_344228.position x i.val c + x i c := by
  unfold OMA.S_mo_344228.position
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : b.val ≠ i.val := fun h => hb (Fin.ext h)
    by_cases h1 : b.val < i.val
    · simp [h1, show b.val < i.val + 1 by omega]
    · simp [h1, show ¬ b.val < i.val + 1 by omega]
  · simp

lemma position_anti {m : ℕ} (x : Fin m → Fin 2 → ℝ) (hx : ∀ l, x l 1 = - x l 0) (s : ℕ) :
    OMA.S_mo_344228.position x s 1 = - OMA.S_mo_344228.position x s 0 := by
  unfold OMA.S_mo_344228.position
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => hx l

lemma position_zero {m : ℕ} (x : Fin m → Fin 2 → ℝ) (c : Fin 2) :
    OMA.S_mo_344228.position x 0 c = 0 := by
  unfold OMA.S_mo_344228.position; simp

lemma incl {m j : ℕ} (k : Fin 2 → ℝ) (hk : ∀ c, 0 < k c) (hj : k 0 + k 1 < (j:ℝ)^2) :
    OMA.S_mo_344228.stays (m := m) k ⊆
      (⋃ i : Fin m, (fun x : Fin m → Fin 2 → ℝ => x i) ⁻¹' {w : Fin 2 → ℝ | w 1 = -w 0}ᶜ) ∪
        Set.univ.pi (fun _ => ({v j}ᶜ : Set (Fin 2 → ℝ))) := by
  intro x hx
  by_cases hD : ∀ l, x l 1 = - x l 0
  · right
    intro i _ hi
    simp only [Set.mem_singleton_iff] at hi
    have h1 := hx (i.val + 1) (by omega) (by omega) 0
    rw [position_succ, hi] at h1
    have h2 : OMA.S_mo_344228.position x i.val 1 ≤ k 1 := by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [h, position_zero]; exact (hk 1).le
      · exact hx i.val h (by omega) 1
    rw [position_anti x hD] at h2
    simp [v] at h1
    linarith
  · left
    push Not at hD
    obtain ⟨l, hl⟩ := hD
    exact Set.mem_iUnion.2 ⟨l, hl⟩

lemma exp_bound (N K : ℕ) (hN : 0 < N) :
    (1 - 1 / (N:ℝ)) ^ (N * K) ≤ (1/2:ℝ) ^ K := by
  rw [pow_mul]
  apply pow_le_pow_left₀
  · have : 1 / (N:ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hN
    have : 0 ≤ 1 - 1 / (N:ℝ) := by linarith
    positivity
  · have h1 : 1 - 1 / (N:ℝ) ≤ Real.exp (-(1 / (N:ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (N:ℝ))); linarith
    have h0 : 0 ≤ 1 - 1 / (N:ℝ) := by
      have : 1 / (N:ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hN
      linarith
    calc (1 - 1 / (N:ℝ)) ^ N ≤ Real.exp (-(1 / (N:ℝ))) ^ N := pow_le_pow_left₀ h0 h1 N
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 1/2 := by
        have := Real.add_one_lt_exp (x := 1) (by norm_num)
        rw [Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith

lemma nat_bound (s : ℕ) (hs : 5 ≤ s) : 4 * (s + 2) < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

end W245B

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro H
  obtain ⟨C, hC, M, hM⟩ := H 2 (by norm_num) W245B.μ inferInstance
    (fun c => ⟨W245B.integrable_coord c, W245B.mean_coord c⟩)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, max (max M 5) (Nat.ceil (6 * C)) ≤ s := ⟨_, le_rfl⟩
  have hsM : M ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs5 : 5 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hsC : 6 * C ≤ s := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hs)
  set j := s + 2 with hj
  set m := 4 ^ j with hm
  have hm1 : 1 < m := Nat.one_lt_pow (by omega) (by norm_num)
  have hMm : M ≤ m := by
    have : s < 4 ^ j := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 4))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  obtain ⟨k, hk, hprob⟩ := hM m hm1 hMm
  have hlog : Real.log (m:ℝ) ≤ 3 * j := by
    rw [hm, Nat.cast_pow, Real.log_pow]
    have : Real.log ((4:ℕ):ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (x := ((4:ℕ):ℝ)) (by norm_num); norm_num at this ⊢; linarith
    have hj0 : (0:ℝ) ≤ j := by positivity
    nlinarith
  have hjk : k 0 + k 1 < (j:ℝ)^2 := by
    have h0 := (hk 0).2
    have h1 := (hk 1).2
    have hjs : (j:ℝ) = s + 2 := by rw [hj]; push_cast; ring
    have : C * Real.log m ≤ C * (3 * j) := mul_le_mul_of_nonneg_left hlog hC.le
    nlinarith
  -- measure bound
  have hpi : (Measure.pi (fun _ : Fin m => W245B.μ)) (OMA.S_mo_344228.stays k) ≤
      (1 - ENNReal.ofReal (W245B.p j)) ^ m := by
    refine le_trans (measure_mono (W245B.incl k (fun c => (hk c).1) hjk)) ?_
    refine le_trans (measure_union_le _ _) ?_
    rw [measure_iUnion_null]
    · rw [zero_add, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (by simp) (W245B.mu_compl j) m
    · intro i
      have := (measurePreserving_eval (fun _ : Fin m => W245B.μ) i).measure_preimage
        (W245B.D_meas.compl.nullMeasurableSet)
      exact this.trans W245B.mu_Dc
  have hreal : (Measure.pi (fun _ : Fin m => W245B.μ)).real (OMA.S_mo_344228.stays k) ≤
      (1 - W245B.p j) ^ m := by
    unfold Measure.real
    have hp1 : W245B.p j ≤ 1 := by
      unfold W245B.p; exact pow_le_one₀ (by norm_num) (by norm_num)
    have : ((1 - ENNReal.ofReal (W245B.p j)) ^ m).toReal = (1 - W245B.p j) ^ m := by
      rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by simpa using hp1) ENNReal.one_ne_top,
        ENNReal.toReal_ofReal (W245B.p_nonneg j)]
      simp
    rw [← this]
    exact ENNReal.toReal_mono (by simp) hpi
  have hpN : W245B.p j = 1 / ((2 ^ (s + 4) : ℕ) : ℝ) := by
    unfold W245B.p; rw [hj]; push_cast; (try rw [one_div_pow]); (try ring_nf)
  have hmN : m = 2 ^ (s + 4) * 2 ^ s := by
    rw [hm, hj, ← pow_add, show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hb := W245B.exp_bound (2 ^ (s + 4)) (2 ^ s) (by positivity)
  rw [← hpN, ← hmN] at hb
  have hfin : (1/2:ℝ) ^ (2 ^ s) < 1 / (m:ℝ) ^ 2 := by
    have hnat : m ^ 2 < 2 ^ (2 ^ s) := by
      rw [hm, hj, ← pow_mul, show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by have := W245B.nat_bound s hs5; omega)
    rw [one_div_pow, one_div, one_div]
    apply inv_strictAnti₀ (by positivity)
    exact_mod_cast hnat
  have := hprob
  push_cast at this
  linarith
