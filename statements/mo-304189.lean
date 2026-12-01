import Mathlib

/-! # Is there a converse of Abhyankar-Moh-Suzuki theorem?
https://mathoverflow.net/questions/304189

A sufficient condition is that successive leading-power cancellations reach degree one.
-/
namespace OMA.S_mo_304189
open Polynomial

noncomputable def reduce {k : Type*} [Field k] (p q : k[X]) : k[X] :=
  p - C (p.leadingCoeff / q.leadingCoeff ^ (p.natDegree / q.natDegree)) *
    q ^ (p.natDegree / q.natDegree)

/-- Bounded test: at each step cancel the leading term of the higher-degree
polynomial using the lower-degree polynomial, stopping at a linear polynomial. -/
noncomputable def passes {k : Type*} [Field k] : ℕ → k[X] → k[X] → Prop
  | 0, p, q => p.natDegree = 1 ∨ q.natDegree = 1
  | n+1, p, q => p.natDegree = 1 ∨ q.natDegree = 1 ∨
    (0 < q.natDegree ∧ q.natDegree ∣ p.natDegree ∧ q.natDegree ≤ p.natDegree ∧
      passes n (reduce p q) q) ∨
    (0 < p.natDegree ∧ p.natDegree ∣ q.natDegree ∧ p.natDegree < q.natDegree ∧
      passes n p (reduce q p))

theorem main : ∀ (k : Type*) [Field k] [CharZero k] (f g : k[X]),
    0 < f.natDegree → 0 < g.natDegree →
    (f.natDegree ∣ g.natDegree ∨ g.natDegree ∣ f.natDegree) →
    passes (f.natDegree + g.natDegree) f g → Algebra.adjoin k ({f, g} : Set k[X]) = ⊤ := by sorry
end OMA.S_mo_304189
