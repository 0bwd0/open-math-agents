import Mathlib

/-! # A339415: Goldbach decompositions at midpoints of consecutive primes
Source: https://oeis.org/A339415

We use the index-free description of the prime pairs: the odd prime and its successor have opposite residues modulo four. The result applies to every such pair, without needing to enumerate them first.
-/
namespace OMA.S_oeis_a339415

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q →
    (∀ k : ℕ, p < k → k < q → ¬ k.Prime) → p % 4 ≠ q % 4 →
    let r := (p + q) / 2
    Even r ∧ 4 ≤ r ∧
      ((∀ t : ℕ, Even t → 4 ≤ t → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ t = a + b) →
        ∃ s : ℕ, s.Prime ∧ (r - s).Prime ∧ r = s + (r - s)) := by sorry

end OMA.S_oeis_a339415
