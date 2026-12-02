import OMAStatements.S_mo_398305
import Mathlib

open MeasureTheory in
theorem OMA.part1 (p q : ℕ) (t : ℝ) (hq : 0 < q) (ht : 0 < t) (ht1 : t ≤ 1) :
    volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} =
      ENNReal.ofReal (t ^ ((p : ℝ) / q)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set a : ℝ := t ^ ((p : ℝ) / q) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht.le _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
  have haq : a ^ q = t ^ p := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hqr.ne',
      Real.rpow_natCast]
  have hset : {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} = Set.Icc 0 a := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg]
    constructor
    · rintro ⟨⟨hx0, -⟩, hx⟩
      refine ⟨hx0, ?_⟩
      rw [← haq] at hx
      exact (pow_le_pow_iff_left₀ hx0 ha0 hq.ne').1 hx
    · rintro ⟨hx0, hxa⟩
      refine ⟨⟨hx0, hxa.trans ha1⟩, ?_⟩
      rw [← haq]
      exact pow_le_pow_left₀ hx0 hxa q
  rw [hset, Real.volume_Icc, sub_zero]


open MeasureTheory in
theorem OMA.part2 (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    volume {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} =
      ENNReal.ofReal (t + t * Real.log (1 / t)) := by
  set S := {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const))
  let f : ℝ → ENNReal := fun x => ENNReal.ofReal (if x ≤ t then 1 else t / x)
  have key : ∀ x, volume (Prod.mk x ⁻¹' S) = (Set.Icc (0:ℝ) 1).indicator f x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hx]
      by_cases hxt : x ≤ t
      · have : Prod.mk x ⁻¹' S = Set.Icc 0 1 := by
          ext y
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · rintro ⟨-, h, -⟩; exact h
          · rintro ⟨hy0, hy1⟩
            refine ⟨hx, ⟨hy0, hy1⟩, ?_⟩
            nlinarith [hx.1]
        rw [this, Real.volume_Icc]
        simp [f, hxt]
      · rw [not_le] at hxt
        have hx0 : 0 < x := ht.trans hxt
        have : Prod.mk x ⁻¹' S = Set.Icc 0 (t / x) := by
          ext y
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
          rw [le_div_iff₀ hx0]
          constructor
          · rintro ⟨-, ⟨hy0, -⟩, h⟩; exact ⟨hy0, by linarith⟩
          · rintro ⟨hy0, hy⟩
            have : y ≤ 1 := by nlinarith [hx.2]
            exact ⟨hx, ⟨hy0, this⟩, by linarith⟩
        rw [this, Real.volume_Icc]
        simp [f, not_le.2 hxt]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩
        exact hx h
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Icc]
  have hsplit : Set.Icc (0:ℝ) 1 = Set.Icc 0 t ∪ Set.Ioc t 1 :=
    (Set.Icc_union_Ioc_eq_Icc ht.le ht1).symm
  rw [hsplit, lintegral_union measurableSet_Ioc (Set.disjoint_left.2 (fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)))]
  have h1 : ∫⁻ x in Set.Icc 0 t, f x = ENNReal.ofReal t := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1)
      (fun x hx => by simp [f, hx.2])]
    simp [Real.volume_Icc]
  have hcont : ContinuousOn (fun x : ℝ => t / x) (Set.Icc t 1) :=
    continuousOn_const.div continuousOn_id (fun x hx => (ht.trans_le hx.1).ne')
  have hint : IntegrableOn (fun x : ℝ => t / x) (Set.Ioc t 1) :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h2 : ∫⁻ x in Set.Ioc t 1, f x = ENNReal.ofReal (t * Real.log (1 / t)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun x => ENNReal.ofReal (t / x))
      (fun x hx => by simp [f, not_le.2 hx.1])]
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← intervalIntegral.integral_of_le ht1]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht one_pos, one_div, one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact div_nonneg ht.le (ht.trans hx.1).le
  rw [h1, h2, ← ENNReal.ofReal_add ht.le]
  apply mul_nonneg ht.le
  apply Real.log_nonneg
  rw [one_div]
  exact one_le_inv_iff₀.2 ⟨ht, ht1⟩

theorem OMA.solution : type_of% @OMA.S_mo_398305.main :=
  ⟨fun p q t hq ht ht1 => OMA.part1 p q t hq ht ht1, fun t ht ht1 => OMA.part2 t ht ht1⟩
