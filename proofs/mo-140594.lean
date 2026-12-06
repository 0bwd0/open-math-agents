import OMAStatements.S_mo_140594
import Mathlib

open MeasureTheory Set Metric Bornology OMA.S_mo_140594
open scoped ENNReal

lemma mo140594_loc {n : ℕ} (d : RadonDifference n) {B : Set (Space n)} (hB : IsBounded B)
    {i : Set (Space n)} (hi : MeasurableSet i) :
    d.localize hB i = (d.pos (i ∩ B)).toReal - (d.neg (i ∩ B)).toReal := by
  have := d.pos_finite
  have := d.neg_finite
  have := finiteRestriction d.pos hB
  have := finiteRestriction d.neg hB
  unfold RadonDifference.localize
  rw [VectorMeasure.sub_apply, Measure.toSignedMeasure_apply_measurable hi,
    Measure.toSignedMeasure_apply_measurable hi, measureReal_def, measureReal_def,
    Measure.restrict_apply hi, Measure.restrict_apply hi]

theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have := μ.pos_finite; have := μ.neg_finite; have := ν.pos_finite; have := ν.neg_finite
  have hp : IsFiniteMeasureOnCompacts (μ.pos + ν.pos) :=
    ⟨fun K hK => by
      rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hn : IsFiniteMeasureOnCompacts (μ.neg + ν.neg) :=
    ⟨fun K hK => by
      rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  let σ : RadonDifference n := ⟨μ.pos + ν.pos, μ.neg + ν.neg, hp, hn⟩
  have h1 : ∀ (B : Set (Space n)) (hB : IsBounded B),
      σ.localize hB = μ.localize hB + ν.localize hB := by
    intro B hB
    ext i hi
    rw [VectorMeasure.add_apply, mo140594_loc _ _ hi, mo140594_loc _ _ hi, mo140594_loc _ _ hi]
    have hsub : IsBounded (i ∩ B) := hB.subset inter_subset_right
    simp only [σ, Measure.add_apply]
    rw [ENNReal.toReal_add (hsub.measure_lt_top).ne (hsub.measure_lt_top).ne,
      ENNReal.toReal_add (hsub.measure_lt_top).ne (hsub.measure_lt_top).ne]
    ring
  refine ⟨σ, h1, ?_, ?_⟩
  · intro A B hA hB hAm hAB
    ext i hi
    rw [VectorMeasure.restrict_apply _ hAm hi, mo140594_loc _ _ (hi.inter hAm),
      mo140594_loc _ _ hi, inter_assoc, inter_eq_left.mpr hAB]
  · have h3 : morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν := by
      unfold morreyNorm
      apply iSup₂_le
      intro x r
      rw [h1]
      have hv := Measure.le_iff'.mp
        (VectorMeasure.variation_add_le (μ := μ.localize (isBounded_ball (x := x) (r := r)))
          (ν := ν.localize (isBounded_ball (x := x) (r := r)))) (ball x r)
      rw [Measure.add_apply] at hv
      calc morreyWeight n p r * (μ.localize _ + ν.localize _).variation (ball x r)
          ≤ morreyWeight n p r * ((μ.localize (isBounded_ball (x := x) (r := r))).variation
              (ball x r) + (ν.localize (isBounded_ball (x := x) (r := r))).variation
              (ball x r)) := by gcongr
        _ = morreyWeight n p r * (μ.localize (isBounded_ball (x := x) (r := r))).variation
              (ball x r) + morreyWeight n p r *
              (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r) := mul_add _ _ _
        _ ≤ _ := add_le_add
              (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) => morreyWeight n p r *
                (μ.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
              (le_iSup₂ (f := fun (x : Space n) (r : {r : ℝ // 0 < r}) => morreyWeight n p r *
                (ν.localize (isBounded_ball (x := x) (r := r))).variation (ball x r)) x r)
    exact ⟨h3, lt_of_le_of_lt h3 (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩)⟩
