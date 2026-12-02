import OMAStatements.S_mo_476803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  intro n hn E _ _ _ hE C hC hk
  -- volume bound in E
  have hbound : 2 ^ n ≤ ⌈C⌉₊ := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
    obtain ⟨S, hS, hcov⟩ := hk 0 1 one_pos
    have h1 : μ (Metric.closedBall (0 : E) (2 * 1)) ≤
        ∑ s ∈ S, μ (Metric.closedBall s 1) :=
      (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le S _)
    rw [MeasureTheory.Measure.addHaar_closedBall' μ _ (by norm_num)] at h1
    have hs : ∀ s ∈ S, μ (Metric.closedBall s 1) = μ (Metric.closedBall (0 : E) 1) := by
      intro s _
      rw [MeasureTheory.Measure.addHaar_closedBall' μ _ zero_le_one, one_pow,
        ENNReal.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul] at h1
    have hpos : 0 < μ (Metric.closedBall (0 : E) 1) := Metric.measure_closedBall_pos μ _ one_pos
    have hfin : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := MeasureTheory.measure_closedBall_lt_top.ne
    have h2 : ENNReal.ofReal ((2 * 1 : ℝ) ^ Module.finrank ℝ E) ≤ (S.card : ENNReal) :=
      (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 h1
    rw [hE, mul_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h2
    have h3 : ((2 ^ n : ℕ) : ENNReal) ≤ (S.card : ENNReal) := by exact_mod_cast h2
    exact (Nat.cast_le.1 h3).trans hS
  intro x r hr
  classical
  let c : (Fin n → Bool) → (Fin n → ℝ) := fun ε i => x i + if ε i then r else -r
  refine ⟨Finset.univ.image c, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hbound
  · intro y hy
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by positivity)] at hy
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    let ε : Fin n → Bool := fun i => decide (x i ≤ y i)
    refine ⟨c ε, ⟨ε, rfl⟩, ?_⟩
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    have hi := hy i
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hi ⊢
    rw [abs_le] at hi ⊢
    simp only [c, ε]
    by_cases h : x i ≤ y i
    · simp only [h, decide_true, if_true]
      constructor <;> linarith
    · simp only [h, decide_false]
      push Not at h
      constructor <;> simp <;> linarith
