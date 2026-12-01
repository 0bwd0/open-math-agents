import OMAStatements.S_mo_344459
import Mathlib

open Set Metric OMA.S_mo_344459

private theorem subAttr {X : Type*} [MetricSpace X] {F H : Set (X → X)}
    {A C : Set X} (sub : F ⊆ H) (ifs : IsIFS F) (a : Attractor F A)
    (c : Attractor H C) : A ⊆ C := by
  obtain ⟨p, hp, hm⟩ := a.1.exists_isMaxOn a.2.1 (continuous_infDist_pt C).continuousOn
  obtain ⟨f, hf, y, hy, he⟩ := (a.2.2 p).mp hp
  obtain ⟨k, hk, hl⟩ := ifs.2.2 f hf
  obtain ⟨z, hz, hdist⟩ := c.1.exists_infDist_eq_dist c.2.1 y
  have hfc : f z ∈ C := (c.2.2 _).mpr ⟨f, sub hf, z, hz, rfl⟩
  have bound : infDist p C ≤ (k : ℝ) * infDist p C := calc
    infDist p C ≤ dist p (f z) := infDist_le_dist_of_mem hfc
    _ ≤ (k : ℝ) * dist y z := he ▸ hl.dist_le_mul y z
    _ ≤ (k : ℝ) * infDist p C := by
      rw [← hdist]
      exact mul_le_mul_of_nonneg_left (hm hy) k.coe_nonneg
  have hk' : (k : ℝ) < 1 := NNReal.coe_lt_one.mpr hk
  have hle : infDist p C ≤ 0 := by
    by_contra! hpos
    exact (not_lt_of_ge bound) (by nlinarith [mul_pos (sub_pos.mpr hk') hpos])
  intro x hx
  obtain ⟨v, hv, heq⟩ := c.1.exists_infDist_eq_dist c.2.1 x
  have hz' : dist x v = 0 := le_antisymm (heq ▸ (le_trans (hm hx) hle)) dist_nonneg
  exact (dist_eq_zero.mp hz').symm ▸ hv

theorem OMA.solution : type_of% @OMA.S_mo_344459.main := by
  intro X _ _ F G A B C hf hg ha hb hc
  exact union_subset (subAttr subset_union_left hf ha hc) (subAttr subset_union_right hg hb hc)
