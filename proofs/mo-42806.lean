import OMAStatements.S_mo_42806
import Mathlib
open OMA.S_mo_42806
private theorem finiteV {n} (I : Finset (V n)) (r : ℝ) : (vertices I r).Finite :=
  ((I.finite_toSet.image _).union (I.finite_toSet.image _)).insert _
theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  intro n k C α β ha hb
  have bpos : 0 < β := ha.trans hb
  have rpos : 0 < β / α := div_pos bpos ha
  constructor
  · intro H
    obtain ⟨I,hI,hk,h⟩ := H 0
    refine ⟨I,hI,hk,?_⟩
    intro y hy
    by_contra hout
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) ((finiteV I _).isCompact_convexHull ℝ).isClosed hout
    have h0 := hf 0 (subset_convexHull ℝ _ (Set.mem_insert _ _))
    simp only [map_zero] at h0
    let v := (InnerProductSpace.toDual ℝ (V n)).symm f
    have hv (z : V n) : inner ℝ z v = f z := by
      rw [real_inner_comm]; change (InnerProductSpace.toDual ℝ (V n) v) z = _; simp [v]
    have hh := h ((β / u) • v) (by
      intro z hz
      have p := hf ((β / α) • z) (subset_convexHull ℝ _ (Or.inr (Or.inl ⟨z,hz,rfl⟩)))
      have q := hf ((-(β / α)) • z) (subset_convexHull ℝ _ (Or.inr (Or.inr ⟨z,hz,rfl⟩)))
      simp only [map_smul, smul_eq_mul, neg_mul] at p q
      simp only [inner_zero_right, zero_sub, abs_neg, real_inner_smul_right, hv]
      rw [abs_le]; constructor <;> field_simp [ha.ne', h0.ne'] at p q ⊢ <;> nlinarith) y hy
    simp only [inner_zero_right, zero_sub, abs_neg, real_inner_smul_right, hv] at hh
    have ht := (abs_le.mp hh).2
    rw [div_mul_eq_mul_div, div_le_iff₀ h0] at ht
    nlinarith
  · rintro ⟨I,hI,hk,hC⟩ x
    refine ⟨I,hI,hk,?_⟩
    intro x' hx y hy
    simp only [← inner_sub_right] at hx ⊢
    let t : Set (V n) := {z | abs (inner ℝ z (x-x')) ≤ β}
    have ht : Convex ℝ t := by
      intro a ha' b hb' s w hs hw he
      change abs (inner ℝ (s • a + w • b) (x-x')) ≤ β
      change abs (inner ℝ a (x-x')) ≤ β at ha'
      change abs (inner ℝ b (x-x')) ≤ β at hb'
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc _ ≤ abs (s * inner ℝ a (x-x')) + abs (w * inner ℝ b (x-x')) := abs_add_le ..
           _ ≤ s * β + w * β := by simpa [abs_mul, abs_of_nonneg hs, abs_of_nonneg hw] using add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' hw)
           _ = β := by rw [← add_mul, he, one_mul]
    apply convexHull_min (t := t) _ ht (hC hy)
    rintro z (rfl | ⟨a,ha',rfl⟩ | ⟨a,ha',rfl⟩)
    · simpa [t] using bpos.le
    all_goals
      change abs (inner ℝ _ (x-x')) ≤ β
      rw [real_inner_smul_left, abs_mul]
      simp only [abs_neg, abs_of_pos rpos]
      calc _ ≤ (β / α) * α := mul_le_mul_of_nonneg_left (hx a ha') rpos.le
           _ = β := div_mul_cancel₀ _ ha.ne'
