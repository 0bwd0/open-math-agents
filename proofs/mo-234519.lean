import OMAStatements.S_mo_234519
import Mathlib
open Matrix

def OMA.pa : Equiv.Perm (Fin 6) := ⟨![0,2,1,4,5,3], ![0,2,1,5,3,4], by decide, by decide⟩
def OMA.pb : Equiv.Perm (Fin 6) := ⟨![1,0,3,5,2,4], ![1,0,4,2,5,3], by decide, by decide⟩

theorem OMA.pm (σ : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    σ.permMatrix ℚ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem OMA.ia (i : Fin 6) : OMA.pa⁻¹ i = ![0,2,1,5,3,4] i := rfl
theorem OMA.ib (i : Fin 6) : OMA.pb⁻¹ i = ![1,0,4,2,5,3] i := rfl

theorem OMA.key : (![5, -10, 8, -1, -19, 17] : Fin 6 → ℚ) ᵥ*
    (5 • (OMA.pa⁻¹).permMatrix ℚ + 6 • (OMA.pb⁻¹).permMatrix ℚ + 7 • (1 : Matrix (Fin 6) (Fin 6) ℚ)) = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, OMA.pm, Pi.zero_apply, OMA.ia, OMA.ib]
  fin_cases j <;> simp <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 6) :=
    FreeGroup.lift (fun t : Bool => if t then OMA.pa else OMA.pb)
  refine ⟨φ.range, inferInstance, inferInstance, φ.rangeRestrict, φ.rangeRestrict_surjective, ?_⟩
  rintro ⟨h, hh⟩
  let rho : φ.range →* Matrix (Fin 6) (Fin 6) ℚ :=
    { toFun := fun g => Equiv.Perm.permMatrix ℚ ((g : Equiv.Perm (Fin 6))⁻¹)
      map_one' := by simp
      map_mul' := by intro g k; simp [_root_.mul_inv_rev, Matrix.permMatrix_mul] }
  let R := MonoidAlgebra.lift ℚ (Matrix (Fin 6) (Fin 6) ℚ) φ.range rho
  have h1 := congrArg R hh
  rw [map_mul, map_one] at h1
  have hs : R (MonoidAlgebra.single (φ.rangeRestrict (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (φ.rangeRestrict (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7) =
      5 • (OMA.pa⁻¹).permMatrix ℚ + 6 • (OMA.pb⁻¹).permMatrix ℚ +
        7 • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    simp only [R, map_add, MonoidAlgebra.lift_single, map_one]
    simp only [rho, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_rangeRestrict, φ,
      FreeGroup.lift_apply_of, if_true, Bool.false_eq_true, if_false]
    rfl
  rw [hs] at h1
  have h2 : (![5, -10, 8, -1, -19, 17] : Fin 6 → ℚ) ᵥ* (1 : Matrix (Fin 6) (Fin 6) ℚ) = 0 := by
    rw [← h1, ← Matrix.vecMul_vecMul, OMA.key, Matrix.zero_vecMul]
  have h3 := congrFun h2 5
  simp at h3
