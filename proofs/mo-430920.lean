import OMAStatements.S_mo_430920
import Mathlib

/-!
An automorphism is injective and sends 0 to 0, which gives the forward direction.
Conversely, if both are zero use the identity. Otherwise y = c • x with c ≠ 0; the bracket of a
one-dimensional Lie algebra vanishes, so multiplication by c is a Lie algebra automorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430920.main := by
  intro K L _ _ _ h x y
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun hx => by rw [hx, map_zero], fun hy => EquivLike.injective φ (by rw [hy, map_zero])⟩
  · intro hxy
    by_cases hx : x = 0
    · have hy : y = 0 := hxy.mp hx
      exact ⟨LieEquiv.refl, by rw [hx, hy, map_zero]⟩
    · have hy : y ≠ 0 := fun hy => hx (hxy.mpr hy)
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h hx y
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hy (by rw [← hc, zero_smul])
      have hlie : ∀ a b : L, ⁅a, b⁆ = 0 := by
        intro a b
        obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hx a
        obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hx b
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      let e : L ≃ₗ[K] L := LinearEquiv.smulOfNeZero K L c hc0
      exact ⟨{ e with
          map_lie' := fun {a b} => by rw [hlie, hlie]; exact map_zero e
          invFun := e.symm
          left_inv := e.left_inv
          right_inv := e.right_inv }, hc⟩
