import OMAStatements.S_mo_368001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)), fun i => ?_⟩
    have key := SemidirectProduct.inl_aut (φ := OMA.S_mo_368001.cyclicAction φ)
      (Multiplicative.ofAdd 1) (FreeGroup.of i)
    have hc : OMA.S_mo_368001.cyclicAction φ (Multiplicative.ofAdd 1) = φ := by
      simp [OMA.S_mo_368001.cyclicAction]
    rw [hc] at key
    have e := congrArg σ key
    simp only [map_mul, map_inv] at e
    have h1 : ∀ x, σ (SemidirectProduct.inl x) = ρ x := fun x => DFunLike.congr_fun hσ x
    rw [h1, h1] at e
    exact e.symm
  · rintro ⟨h, hh⟩
    have E1 : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ := by
      apply FreeGroup.ext_hom
      intro i
      simp [hh]
    have E1' : ∀ x, ρ (φ x) = h * ρ x * h⁻¹ := fun x => by
      have := DFunLike.congr_fun E1 x
      simpa using this
    have P : ∀ k : ℤ, ∀ x, ρ ((φ ^ k) x) = h ^ k * ρ x * (h ^ k)⁻¹ := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [zpow_add_one, MulAut.mul_apply, ih, E1', zpow_add_one]
        group
      | pred k ih =>
        intro x
        have hinv : ρ (φ⁻¹ x) = h⁻¹ * ρ x * h := by
          have := E1' (φ⁻¹ x)
          rw [MulAut.apply_inv_self] at this
          rw [this]; group
        rw [zpow_sub_one, MulAut.mul_apply, ih, hinv, zpow_sub_one]
        group
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) ?_, ?_⟩
    · intro g
      refine MonoidHom.ext fun x => ?_
      have := P (Multiplicative.toAdd g) x
      simp only [OMA.S_mo_368001.cyclicAction, MonoidHom.comp_apply, zpowersHom_apply, MulEquiv.coe_toMonoidHom] at this ⊢
      simp [← map_zpow, MulAut.conj_apply, this]
    · exact SemidirectProduct.lift_comp_inl _ _ _
