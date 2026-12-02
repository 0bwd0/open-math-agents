import OMAStatements.S_mo_356194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨M⟩
    have key : ∀ (r : R) (m : ℤ), r • m = m * (r • (1 : ℤ)) := by
      intro r m
      have h := (DistribSMul.toAddMonoidHom ℤ r).map_zsmul m (1 : ℤ)
      simp only [DistribSMul.toAddMonoidHom_apply, smul_eq_mul, mul_one] at h
      exact h
    let f : R →+* ℤ :=
      { toFun := fun r => r • (1 : ℤ)
        map_one' := one_smul R (1 : ℤ)
        map_mul' := fun a b => by
          show (a * b) • (1 : ℤ) = a • (1 : ℤ) * b • (1 : ℤ)
          rw [mul_smul, key, mul_comm]
        map_zero' := zero_smul R (1 : ℤ)
        map_add' := fun a b => add_smul a b (1 : ℤ) }
    exact ⟨f⟩
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
