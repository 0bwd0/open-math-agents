import Mathlib
/-! # Hodge structures as complex structures
https://mathoverflow.net/questions/127257

In a rational basis of size n, scalar extensions have coordinates ℝⁿ and ℂⁿ.
The second summand is determined by conjugation. The +i eigencondition
for x+iy is y=-Jx (and then Jy=x).
-/
namespace OMA.S_mo_127257
abbrev R (n : ℕ) := Fin n → ℝ
abbrev C (n : ℕ) := Fin n → ℂ
def re {n} (z : C n) : R n := fun k => (z k).re
def im {n} (z : C n) : R n := fun k => (z k).im
def conjS {n} (P : Submodule ℂ (C n)) : Submodule ℂ (C n) where
 carrier := {z | (fun k => star (z k)) ∈ P}
 zero_mem' := by
  change (fun k => star ((0 : C n) k)) ∈ P
  have h : (fun k => star ((0 : C n) k)) = (0 : C n) := by ext k; simp
  rw [h]
  exact P.zero_mem
 add_mem' := by
  intro a b ha hb
  change (fun k => star ((a + b) k)) ∈ P
  have h := P.add_mem ha hb
  convert h using 1 <;> ext k <;> simp
 smul_mem' := by
  intro a b hb
  change (fun k => star ((a • b) k)) ∈ P
  have h := P.smul_mem (star a) hb
  convert h using 1 <;> ext k <;> simp [smul_eq_mul]
theorem main : ∀ n : ℕ, ∃ e : {J : R n →ₗ[ℝ] R n // ∀ x, J (J x) = -x} ≃ {P : Submodule ℂ (C n) // IsCompl P (conjS P)}, ∀ J z, z ∈ (e J).val ↔ im z = -J.val (re z) := by sorry
end OMA.S_mo_127257
