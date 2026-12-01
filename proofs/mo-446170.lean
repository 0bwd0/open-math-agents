import OMAStatements.S_mo_446170
import Mathlib
open OMA.S_mo_446170
namespace Counter
abbrev K := AlgebraicClosure (ZMod 2)
abbrev V := Fin 2 → Block K 1
noncomputable def shear : V →ₗ[K] V where
  toFun x := ![x 0, x 0 + x 1]
  map_add' x y := by
    ext i j
    fin_cases i <;> simp [add_comm, add_left_comm]
  map_smul' c x := by
    ext i j
    fin_cases i <;> simp [mul_add]
noncomputable def S : V ≃ₗ[K] V := LinearEquiv.ofInvolutive shear (by
  intro x
  ext i j
  fin_cases i <;> simp [shear, ← add_assoc, CharTwo.add_self_eq_zero])
noncomputable abbrev D (e : V ≃ₗ[K] V) : Decomp K V := ⟨2, fun _ => 1, by simp, e⟩
noncomputable def L (i : Fin 2) : V →ₗ[K] K where
  toFun x := x i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def Q (i : Fin 2) : QuadraticForm K V := QuadraticMap.linMulLin (L i) (L i)
private theorem ev (i : Fin 2) (x : V) : Q i x = x i 0 ^ 2 := by
  rw [Q, QuadraticMap.linMulLin_apply, pow_two]; rfl
private theorem complete (e : V ≃ₗ[K] V) : Complete (Q 0) (Q 1) (D e) := by
  constructor
  · intro i j h x y
    constructor <;> simp [ev, CharTwo.add_sq]
  · intro i r s hr hs h
    change r+s = 1 at h
    omega
private theorem old (x : Block K 1) : Q 1 (inc (D (LinearEquiv.refl K V)) (0 : Fin 2) x) = 0 := by
  rw [ev]
  change ((Pi.single (0 : Fin 2) x : V) 1 0)^2 = 0
  simp [Pi.single_apply]
private theorem fresh (i : Fin 2) : Q 1 (inc (D S) i (fun _ => 1)) = 1 := by
  rw [ev]
  change (((Pi.single i (fun _ => 1) : V) 0 + (Pi.single i (fun _ => 1) : V) 1) 0)^2 = 1
  fin_cases i <;> simp [Pi.single_apply]
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446170.main) := by
  intro h
  obtain ⟨σ, he⟩ := h K (fun p hp => IsAlgClosed.exists_root p (by
    intro hd
    have hz : p.natDegree = 0 := by simp [Polynomial.natDegree, hd]
    omega)) V (Q 0) (Q 1) (D (LinearEquiv.refl K V)) (D S)
    (Counter.complete (LinearEquiv.refl K V)) (Counter.complete S)
  obtain ⟨e, hh⟩ := he (0 : Fin 2)
  have bad := (hh (e.symm (fun _ => 1))).2
  rw [e.apply_symm_apply] at bad
  exact zero_ne_one (((Counter.old (e.symm (fun _ => 1))).symm.trans bad).trans (Counter.fresh (σ (0 : Fin 2))))
