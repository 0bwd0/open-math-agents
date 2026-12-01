import OMAStatements.S_mo_259598
import Mathlib

open OMA.S_mo_259598
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_259598.main := by
  intro n a b ha hab
  have hb := ha.trans hab
  let r : ℝ≥0∞ := ((b : ℝ≥0∞) ^ (n+1))⁻¹ / ((a : ℝ≥0∞) ^ (n+1))⁻¹
  have rfin : r < ∞ := by
    simp only [r, div_eq_mul_inv, inv_inv]
    apply ENNReal.mul_lt_top
    · apply ENNReal.inv_lt_top.mpr
      exact_mod_cast (pow_pos hb (n+1))
    · exact ENNReal.coe_lt_top
  have lo (x : Fin (n+1) → ℝ≥0) (h : maxObs x < a) : ratio a b x = r := by
    simp [ratio, density, h, h.trans hab, r]
  have hi (x : Fin (n+1) → ℝ≥0) (h : a ≤ maxObs x) (j : maxObs x < b) : ratio a b x = ∞ := by
    simp [ratio, density, j, not_lt.mpr h, div_eq_mul_inv, ENNReal.mul_top]
  have diag (v : ℝ≥0) : maxObs (fun _ : Fin (n+1) => v) = v := by
    apply le_antisymm (Finset.sup_le (fun _ _ => le_rfl))
    exact Finset.le_sup (f := fun _ => v) (Finset.mem_univ (0 : Fin (n+1)))
  constructor
  · intro x y h j
    by_cases q : maxObs y < a
    · rw [lo y q, lo x (h.trans_lt q)]
    · rw [hi y (le_of_not_gt q) j]; exact le_top
  · intro k hk hkb
    constructor
    · rintro ⟨c, hc⟩
      have f (v : ℝ≥0) (hv : v < b) := hc (fun _ => v) (by rwa [diag])
      by_contra q
      rcases lt_or_gt_of_ne q with h | h
      · have h1 := (f k hkb).1 (by rw [diag])
        have h2 := (f 0 hb).2 (by rwa [diag])
        rw [lo _ (by rwa [diag])] at h1
        rw [lo _ (by rwa [diag])] at h2
        exact (not_lt_of_ge h1) h2
      · have h2 := (f a hab).2 (by rwa [diag])
        rw [hi _ (by rw [diag]) (by rwa [diag])] at h2
        exact (not_lt_of_ge le_top) h2
    · rintro rfl
      refine ⟨∞, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [hi x h hx]
      · rw [lo x h]; exact rfin
