import OMAStatements.S_mo_81123
import Mathlib

private theorem unitLeft {A : Type*} [Ring A] [Algebra ℂ A] (a : A) :
    IsUnit (Algebra.lmul ℂ A a) ↔ IsUnit a := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h
    let b : A := (↑u⁻¹ : Module.End ℂ A) 1
    have hab : a * b = 1 := by
      have := congrArg (fun f : Module.End ℂ A => f 1) u.mul_inv
      rw [hu] at this
      exact this
    have inj : Function.Injective (Algebra.lmul ℂ A a) := by
      rw [← hu]
      intro x y hxy
      have hh := congrArg (fun z : A => (↑u⁻¹ : Module.End ℂ A) z) hxy
      change ((↑u⁻¹ * ↑u : Module.End ℂ A) x) = ((↑u⁻¹ * ↑u : Module.End ℂ A) y) at hh
      simpa using hh
    have hba : b * a = 1 := by
      apply inj
      change a * (b * a) = a * 1
      rw [← mul_assoc, hab, one_mul, mul_one]
    exact ⟨⟨a,b,hab,hba⟩, rfl⟩
  · intro h
    exact h.map (Algebra.lmul ℂ A)

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  classical
  intro G _ _
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n,d,fun i => Nat.pos_of_ne_zero (hd i).out,e,?_⟩
  intro a
  have he : IsUnit a ↔ IsUnit (e a) := ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  have h : LinearMap.det (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) ≠ 0 ↔ ∀ i, (e a i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, unitLeft, he, Pi.isUnit_iff]
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa using not_congr h
