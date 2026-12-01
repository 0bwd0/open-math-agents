import OMAStatements.S_mo_58245
import Mathlib
open OMA.S_mo_58245 MeasureTheory Filter Set Topology

private lemma full (p : ProbabilityMeasure Bool) : mass p univ = 1 := by
  change (p.toMeasure univ).toReal = 1
  rw [measure_univ, ENNReal.toReal_one]

private lemma other (p : ProbabilityMeasure Bool) : mass p {false} = 1 - mass p {true} := by
  have h : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
  rw [h]
  unfold mass
  rw [measureReal_compl (measurableSet_singleton true)]
  rw [show p.toMeasure.real univ = 1 from full p]

private lemma casesSet (s : Set Bool) : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = univ := by
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · right; right; right; ext b; cases b <;> simp [*]
  · right; left; ext b; cases b <;> simp [*]
  · right; right; left; ext b; cases b <;> simp [*]
  · left; ext b; cases b <;> simp [*]

private lemma lawmass {α : Type*} [MeasurableSpace α] (X : RV α) (s : Set ℝ) (hs : MeasurableSet s) : mass (law X) s = mass X.prob (X.value ⁻¹' s) := by
  change ((X.prob.toMeasure.map X.value) s).toReal = _
  rw [Measure.map_apply X.meas hs]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro ha hb hc e he
      have hm : 0 < min (mass q {true}) (1 - mass q {true}) := lt_min ha (by linarith)
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hc (e * min (mass q {true}) (1 - mass q {true})) (mul_pos he hm)
      apply eventually_atTop.mpr
      refine ⟨N, ?_⟩
      intro n hn s hs
      have h := hN n hn
      rw [Real.dist_eq] at h
      rcases casesSet s with rfl | rfl | rfl | rfl
      · simp [mass]
      · exact h.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le)
      · rw [other, other, show 1 - mass (p n) {true} - (1 - mass q {true}) = -(mass (p n) {true} - mass q {true}) by ring, abs_neg]
        exact h.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
      · simpa only [full, sub_self, abs_zero, mul_one] using he.le
    · intro hz hp hr
      obtain ⟨n, hn⟩ := (hr 1 one_pos).exists
      have h := hn {true} (by measurability)
      rw [hz, sub_zero, abs_of_pos (hp n), mul_zero] at h
      exact (hp n).not_ge h
  · intro α _ p q f hf hr e he
    filter_upwards [hr e he] with n hn
    intro s hs
    simp only [lawmass _ _ hs]
    exact hn _ (hf hs)
  · intro α _ X Y h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [h (1/2) (by norm_num)] with n hn
    have eqz (s : Set ℝ) (hs : MeasurableSet s) : mass (law Y) s = 0 ↔ mass (law (X n)) s = 0 := by
      have H := hn s hs
      constructor
      · intro hz
        simpa [hz] using H
      · intro hz
        have hp : 0 ≤ mass (law Y) s := ENNReal.toReal_nonneg
        rw [hz, zero_sub, abs_neg, abs_of_nonneg hp] at H
        linarith
    have hh : (∃ x : ℝ, mass (law Y) ({x}ᶜ) = 0) ↔ ∃ x : ℝ, mass (law (X n)) ({x}ᶜ) = 0 := exists_congr fun x => eqz _ (measurableSet_singleton x).compl
    simp only [G, hh]
