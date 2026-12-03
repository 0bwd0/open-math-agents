import OMAStatements.S_mo_228694
import Mathlib

namespace OMA.P_mo_228694

theorem solution :
    ∀ n : ℕ, Odd n →
      ∑ M : Fin n → Fin n → Bool, ∏ i : Fin n, ∏ j : Fin n,
        ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k j then (1 : ℤ) else 0) = 0 := by
  intro n hn
  let X : (Fin n → Fin n → Bool) → ℤ := fun M =>
    ∏ i : Fin n, ∏ j : Fin n,
      ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
        ∑ k : Fin n, if M k j then (1 : ℤ) else 0)
  let tr : (Fin n → Fin n → Bool) ≃ (Fin n → Fin n → Bool) :=
    { toFun := fun M i j => M j i
      invFun := fun M i j => M j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htr : ∀ M, X (tr M) = -X M := by
    intro M
    dsimp [X, tr]
    rw [Finset.prod_comm]
    have hinner : ∀ i j : Fin n,
        ((∑ k : Fin n, if M k j then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M i k then (1 : ℤ) else 0) =
        (-1 : ℤ) * ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k j then (1 : ℤ) else 0) := by
      intro i j
      ring
    simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
    have hn2 : Odd (n * n) := hn.mul hn
    rw [hn2.neg_one_pow, neg_one_mul]
  have hsum : ∑ M, X (tr M) = ∑ M, X M := Equiv.sum_comp tr X
  have hneg : ∑ M, X (tr M) = - ∑ M, X M := by
    simp_rw [htr, Finset.sum_neg_distrib]
  have hEq : ∑ M, X M = - ∑ M, X M := hsum.symm.trans hneg
  change ∑ M, X M = 0
  omega

end OMA.P_mo_228694

theorem OMA.solution : type_of% @OMA.S_mo_228694.main := OMA.P_mo_228694.solution
