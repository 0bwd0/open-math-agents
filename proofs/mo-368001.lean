import OMAStatements.S_mo_368001
import Mathlib
open OMA.S_mo_368001
private theorem extendPowers {G H : Type*} [Group G] [Group H] (a : MulAut G) (b : MulAut H) (f : G →* H) (hf : ∀ x, f (a x) = b (f x)) (k : ℤ) : ∀ x, f ((a ^ k) x) = (b ^ k) (f x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => intro x; simpa [zpow_add_one, MulAut.mul_apply, hf] using ih (a x)
  | pred k ih =>
    intro x
    apply b.injective
    rw [← hf]
    simpa [← MulAut.mul_apply, ← zpow_one_add] using ih x

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  let t : Multiplicative ℤ := Multiplicative.ofAdd 1
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R (SemidirectProduct.inr t), fun i => ?_⟩
    let x : F n := FreeGroup.of i
    have e : (SemidirectProduct.inr t * SemidirectProduct.inl x : SemidirectProduct _ _ (action φ)) = SemidirectProduct.inl (φ x) * SemidirectProduct.inr t := by
      ext
      · change 1 * (φ ^ (1 : ℤ)) x = φ x * (φ ^ (0 : ℤ)) 1
        simp
      · rfl
    have he := congrArg R e
    have hr (y : F n) : R (SemidirectProduct.inl y) = ρ y := DFunLike.congr_fun hR y
    rw [map_mul, map_mul, hr, hr] at he
    change ρ (φ x) = _
    rw [he, mul_inv_cancel_right]
  · rintro ⟨h, hh⟩
    have e : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ := by
      ext i : 1
      exact hh i
    have compat (g : Multiplicative ℤ) : ρ.comp ((action φ) g).toMonoidHom = (MulAut.conj ((zpowersHom _ h) g)).toMonoidHom.comp ρ := by
      apply MonoidHom.ext
      intro x
      simpa [action, zpowersHom, ← map_zpow] using extendPowers φ (MulAut.conj h) ρ (DFunLike.congr_fun e) g.toAdd x
    exact ⟨SemidirectProduct.lift ρ (zpowersHom _ h) compat, MonoidHom.ext (SemidirectProduct.lift_inl ρ (zpowersHom _ h) compat)⟩
