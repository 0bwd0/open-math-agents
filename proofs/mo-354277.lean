import OMAStatements.S_mo_354277
import Mathlib

open MvPolynomial

namespace MO354277Aux

abbrev A := MvPolynomial (Fin 2) ℚ

lemma pderiv_pderiv_X (a b k : Fin 2) : pderiv a (pderiv b (X k : A)) = 0 := by
  by_cases h : k = b
  · subst h
    rw [pderiv_X_self, pderiv_one]
  · rw [pderiv_X_of_ne h, map_zero]

lemma pderiv_comm (i j : Fin 2) (p : A) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, pderiv_pderiv_X, mul_zero, add_zero, hp]
    ring

/-- The constant symplectic bracket `{a, b} = ∂₀a ∂₁b - ∂₁a ∂₀b`. -/
noncomputable def br : A →ₗ[ℚ] A →ₗ[ℚ] A :=
  LinearMap.mk₂ ℚ (fun a b => pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b)
    (fun a a' b => by simp only [map_add]; ring)
    (fun c a b => by simp only [smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]; ring)
    (fun a b b' => by simp only [map_add]; ring)
    (fun c a b => by simp only [smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]; ring)

lemma br_apply (a b : A) :
    br a b = pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b := rfl

end MO354277Aux

open MO354277Aux in
theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  refine ⟨ℚ, inferInstance, inferInstance, 2, 2, br, ![1, X 0], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
    · rw [br_apply]; ring
    · simp only [br_apply, map_sub, pderiv_mul]
      rw [pderiv_comm 1 0 a, pderiv_comm 1 0 b, pderiv_comm 1 0 c]
      ring
    · simp only [br_apply, pderiv_mul]; ring
    · simp only [br_apply, pderiv_mul]; ring
  · have h1 : (1 : A) ∈ Ideal.span (Set.range ![(1 : A), X 0]) :=
      Ideal.subset_span ⟨0, rfl⟩
    rw [(Ideal.eq_top_iff_one _).2 h1]
    intro _ _ _
    exact Submodule.mem_top
  · refine ⟨fun i j k => if k = 0 then br (X i) (![(1 : A), X 0] j) else 0, fun i j => ?_⟩
    simp
  · intro Z hZ
    by_contra h
    push_neg at h
    have := hZ 1 1
    simp only [h, zero_mul, Finset.sum_const_zero] at this
    rw [br_apply] at this
    simp [pderiv_X] at this
