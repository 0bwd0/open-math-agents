import OMAStatements.S_mo_409036
import Mathlib
open OMA.S_mo_409036
private theorem expandF {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b c : ℕ) : factor a b c = ∑ s ∈ (Finset.univ : Finset G).powerset, (AddMonoidAlgebra.single (s.card*a,s.card*b,s.card*c,wt s) 1 : R G) := by
 classical
 unfold factor
 rw [Finset.prod_one_add]
 apply Finset.sum_congr rfl
 intro s hs
 clear hs
 induction s using Finset.induction_on with
 | empty => simp [wt, AddMonoidAlgebra.one_def]; rfl
 | @insert g s hg ih =>
   rw [Finset.prod_insert hg, ih, AddMonoidAlgebra.single_mul_single]
   simp [hg, Nat.add_mul, wt, add_comm, Prod.mk_add_mk]
theorem OMA.solution : type_of% @OMA.S_mo_409036.main := by
 intro G _ _ _ k
 classical
 simp only [expandF, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
 rw [Finset.card_filter, Finset.sum_product]
 simp only [Finset.sum_product, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk_add_mk, Prod.mk.injEq, Nat.mul_one, Nat.mul_zero, zero_add, add_zero, one_mul]
 simp only [and_comm, and_left_comm, and_assoc, add_comm, add_left_comm, add_assoc]
