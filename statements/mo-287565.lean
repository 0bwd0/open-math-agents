import Mathlib
/-! # Large submatrices of circulant matrices
https://mathoverflow.net/questions/287565

A necessary partial-symmetry condition in the finite abelian group formulation.
The pairs in P describe a fixed-point-free partial bijection preserving every
entry of the induced principal submatrix.
-/
namespace OMA.S_mo_287565

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type*) [AddCommGroup G] [Fintype G],
    n ≤ Fintype.card G → (Fintype.card G : ℝ) ≤ (n : ℝ) ^ (1.01 : ℝ) →
    ∀ (M : Matrix (Fin n) (Fin n) Bool), (∀ i j, M i i = M j j) →
    (∃ a : Fin n ↪ G, ∀ i j k l, a i - a j = a k - a l → M i j = M k l) →
    ∃ P : Finset (Fin n × Fin n), n * n - n ≤ (Fintype.card G - 1) * P.card ∧
      (∀ p ∈ P, p.1 ≠ p.2) ∧ Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) ∧
      ∀ p ∈ P, ∀ q ∈ P, M p.1 q.1 = M p.2 q.2 := by sorry
end OMA.S_mo_287565
