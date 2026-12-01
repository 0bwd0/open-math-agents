import Mathlib

/-! # What is known about the locus of zero-divisors in the group ring of a (non-abelian) finite group?
https://mathoverflow.net/questions/81123
-/
namespace OMA.S_mo_81123

theorem main : ∀ (G : Type*) [Group G] [Fintype G],
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) ∧
      ∃ e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ),
        ∀ a, LinearMap.det (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) = 0 ↔
          ∃ i, (e a i).det = 0 := by sorry

end OMA.S_mo_81123
