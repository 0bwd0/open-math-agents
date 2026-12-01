import OMAStatements.S_mo_158415
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  classical
  intro L W _ _ _ _ _ _ B _ _ _ ρ _ skew ι _ b H
  have act (u : W) : H u = ∑ i, ρ (b i) (ρ (b i) u) := by
    simp [H, LinearMap.sum_apply]
  have energy (u : W) : inner ℝ (H u) u = -(∑ i, ‖ρ (b i) u‖ ^ 2) := by
    rw [act, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (skew (b i) _ _).trans (by rw [real_inner_self_eq_norm_sq])
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [act, act, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [skew (b i) (ρ (b i) u) v, skew (b i) u (ρ (b i) v), neg_neg]
  · intro u
    constructor
    · intro h x
      have hz := energy u
      have hz' : (∑ i, ‖ρ (b i) u‖ ^ 2) = 0 := by simpa [h] using hz.symm
      have each := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : ι) _ => sq_nonneg ‖ρ (b i) u‖)).mp hz'
      have van (i : ι) : ρ (b i) u = 0 := by
        have he := each i (Finset.mem_univ i)
        simpa using he
      rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
      simp [van]
    · intro h
      simp [act, h]
  · intro μ u hu he
    have h := energy u
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have hp : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) _
    have hn : 0 ≤ ∑ i, ‖ρ (b i) u‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact ⟨nonpos_of_mul_nonpos_left (by linarith : μ * ‖u‖ ^ 2 ≤ 0) hp, (eq_div_iff hp.ne').mpr h⟩
