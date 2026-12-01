import OMAStatements.S_mo_318806
import Mathlib
open MeasureTheory OMA.S_mo_318806

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  intro μ inst hpos _
  let X := fun (t : ℝ) (b : Bool) => if ⌊t⌋ % 2 = 0 then b else !b
  refine ⟨X, fun t => measurable_of_countable _, fun t b => rfl, ?_⟩
  have init : {b | X 0 b = true} = {true} := by ext b; cases b <;> simp [X]
  have prob (t : ℝ) : transition μ X t = if ⌊t⌋ % 2 = 0 then 1 else 0 := by
    unfold transition
    rw [init]
    by_cases h : ⌊t⌋ % 2 = 0
    · have e : {b | X 0 b = true ∧ X t b = true} = {true} := by
        ext b; cases b <;> simp [X, h] <;> omega
      rw [e, if_pos h, div_self hpos.ne']
    · have e : {b | X 0 b = true ∧ X t b = true} = ∅ := by
        ext b; cases b <;> simp [X, h] <;> omega
      rw [e, if_neg h, measureReal_empty, zero_div]
  let a (n : ℕ) : ℝ := 2 * (n : ℝ) + 2
  have inj : Function.Injective a := by
    intro n m h
    dsimp [a] at h
    exact_mod_cast (show (n : ℝ) = m by linarith)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨by dsimp [a]; positivity, ?_⟩
  intro hc
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let d := min (δ/2) (1/2)
  have dp : 0 < d := lt_min (by linarith) (by norm_num)
  have dδ : d < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have d1 : d ≤ 1/2 := min_le_right ..
  have f : ⌊a n⌋ = 2 * (n : ℤ) + 2 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    dsimp [a]
    constructor <;> linarith
  have g : ⌊a n - d⌋ = 2 * (n : ℤ) + 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    dsimp [a]
    constructor <;> linarith
  have near : dist (a n - d) (a n) < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos dp]
    exact dδ
  have bad := hδ near
  rw [prob, prob, f, g] at bad
  simp at bad
