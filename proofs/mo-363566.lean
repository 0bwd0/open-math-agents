import OMAStatements.S_mo_363566
import Mathlib

open OMA.S_mo_363566 Set

private theorem closed_dual {n} (S : Set (E n)) : IsClosed (dual S) := by
  have h : dual S = ⋂ x : S, {y : E n | 0 ≤ inner ℝ (x : E n) y} := by
    ext y
    simp [dual]
  rw [h]
  apply isClosed_iInter
  intro x
  apply isClosed_le continuous_const
  fun_prop

private theorem convex_dual {n} (S : Set (E n)) : Convex ℝ (dual S) := by
  intro x hx y hy a b ha hb hab z hz
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))

private theorem bipolar {n} (S : Set (E n)) (hs : ConeSet S) :
    dual (dual S) ⊆ closure (convexHull ℝ S) := by
  intro x hx
  by_contra hout
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S).closure isClosed_closure hout
  have hbound (s) (h : s ∈ S) := hf s (subset_closure (subset_convexHull ℝ S h))
  have hu0 : 0 < u := by simpa using hbound 0 hs.1
  have hn (s) (h : s ∈ S) : f s ≤ 0 := by
    by_contra! hp
    have hh := hbound ((u / f s) • s) (hs.2 s h _ (div_nonneg hu0.le hp.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hh
    exact lt_irrefl _ hh
  let v := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hv (s : E n) : inner ℝ v s = f s := by
    change (InnerProductSpace.toDual ℝ (E n) v) s = f s
    simp [v]
  have hm : -v ∈ dual S := by
    intro s h
    rw [real_inner_comm, inner_neg_left, hv]
    linarith [hn s h]
  have hx' := hx (-v) hm
  rw [inner_neg_left, hv] at hx'
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro n _ A B hA hB hp
  have hAB : A ⊆ dual B := by
    intro a ha b hb
    rw [real_inner_comm]
    exact hp a ha b hb
  have hforward := convexHull_min hAB (convex_dual B)
  constructor
  · intro he
    refine ⟨he ▸ closed_dual B, ?_⟩
    intro y hy
    apply bipolar B hB
    intro b hb
    have hsub : A ⊆ dual ({y} : Set (E n)) := by
      intro a ha z hz
      obtain rfl : z = y := hz
      rw [real_inner_comm]
      exact hy a ha
    have hb' := convexHull_min hsub (convex_dual _) (he.symm ▸ hb)
    rw [real_inner_comm]
    exact hb' y (by simp)
  · rintro ⟨hc,hi⟩
    apply Set.Subset.antisymm hforward
    intro x hx
    rw [← hc.closure_eq]
    apply bipolar A hA
    intro y hy
    have hsub : B ⊆ dual ({x} : Set (E n)) := by
      intro b hb z hz
      obtain rfl : z = x := hz
      rw [real_inner_comm]
      exact hx b hb
    have hy' := closure_minimal (convexHull_min hsub (convex_dual _)) (closed_dual _) (hi hy)
    rw [real_inner_comm]
    exact hy' x (by simp)
