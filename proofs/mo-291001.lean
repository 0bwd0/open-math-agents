import OMAStatements.S_mo_291001
import Mathlib
open scoped TensorProduct

private theorem factor_dvd {k D T : Type*} [Field k] [DivisionRing D] [Ring T]
    [Algebra k D] [Algebra k T] (i : D →ₐ[k] T) (I : Ideal T) :
    Module.finrank k D ∣ Module.finrank k (I.restrictScalars k) := by
  let M := ↥(I.restrictScalars k)
  letI : Module D M := Module.compHom ↥I i.toRingHom
  letI : IsScalarTower k D M := ⟨by
    intro c d x
    apply Subtype.ext
    change i (c • d) * (x : T) = c • (i d * (x : T))
    rw [map_smul, smul_mul_assoc]⟩
  exact ⟨Module.finrank D M, (Module.finrank_mul_finrank k D M).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro k A B _ _ _ _ _ _ _ h
  let T := A ⊗[k] B
  have full (I : Ideal T) (hne : I ≠ ⊥) : I = ⊤ := by
    let J := I.restrictScalars k
    have hJ : J ≠ ⊥ := by simpa [J] using hne
    have hp : 0 < Module.finrank k J := Submodule.one_le_finrank_iff.mpr hJ
    have ha := factor_dvd (Algebra.TensorProduct.includeLeft : A →ₐ[k] T) I
    have hb := factor_dvd (Algebra.TensorProduct.includeRight : B →ₐ[k] T) I
    have hd := Nat.le_of_dvd hp (h.mul_dvd_of_dvd_of_dvd ha hb)
    by_contra hn
    have hj : J ≠ ⊤ := by simpa [J] using hn
    have hl := Submodule.finrank_lt hj
    have he : Module.finrank k T = Module.finrank k A * Module.finrank k B := Module.finrank_tensorProduct
    omega
  refine ⟨?_, IsNoetherianRing.of_finite k T, IsNoetherianRing.of_finite k Tᵐᵒᵖ⟩
  haveI : NoZeroDivisors T := ⟨by
    intro x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      let I := LinearMap.ker (LinearMap.mulRight T y)
      have hxt : x ∈ I := hxy
      have hn : I ≠ ⊥ := by intro he; rw [he] at hxt; exact hx hxt
      have h1 : (1 : T) ∈ I := by rw [full I hn]; trivial
      change 1 * y = 0 at h1
      simpa using h1⟩
  exact NoZeroDivisors.to_isDomain T
