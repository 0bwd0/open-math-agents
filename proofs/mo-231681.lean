import OMAStatements.S_mo_231681
import Mathlib
open OMA.S_mo_231681
open scoped BigOperators
private theorem prodSingle {M I : Type*} [AddCommMonoid M] (s : Finset I) (f : I → M) :
  (∏ i ∈ s, (AddMonoidAlgebra.single (f i) 1 : AddMonoidAlgebra ℕ M)) = AddMonoidAlgebra.single (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [hi, ih, AddMonoidAlgebra.single_mul_single]
theorem OMA.solution : type_of% @OMA.S_mo_231681.main := by
  classical
  intro K _ N _ d
  let A := {a : Cell N → Fin (d+1) // (∑ c, grade c (a c)) = (d,0)}
  let e (a : A) : Cell N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun c => (a.val c : ℕ))
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext c
    apply Fin.ext
    exact DFunLike.congr_fun h c
  have hli : LinearIndependent K (fun a : A => MvPolynomial.monomial (e a) (1 : K)) :=
    (MvPolynomial.basisMonomials (Cell N) K).linearIndependent.comp e he
  change Module.finrank K (Submodule.span K (Set.range _)) = _
  rw [finrank_span_eq_card hli, Fintype.prod_sum]
  simp_rw [prodSingle]
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, A, Fintype.card_subtype]
