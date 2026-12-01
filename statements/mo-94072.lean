import Mathlib
/-! # Dimension of fiber over projection of affine variety
https://mathoverflow.net/questions/94072 -/
namespace OMA.S_mo_94072
open MvPolynomial
/-- Largest size of an algebraically independent subset of the coordinates on S.
This computes the dimension of the Zariski closure: on each irreducible component
a maximal independent subfamily of the coordinate generators is a transcendence basis. -/
noncomputable def dim {F : Type} [Field F] {n : ℕ} (S : Set (Fin n → F)) : ℕ := by
  classical
  exact (Finset.range (n+1)).sup fun d => if ∃ e : Fin d ↪ Fin n,
    ∀ p : MvPolynomial (Fin d) F, (∀ x ∈ S, aeval (x ∘ e) p = 0) → p = 0 then d else 0

def proj {F : Type} {m n : ℕ} (h : m ≤ n) (x : Fin n → F) : Fin m → F := x ∘ Fin.castLE h

theorem main : ∀ (F : Type) [Field F] [IsAlgClosed F] (n m : ℕ) (h : m ≤ n)
    (V : Set (Fin n → F)), V.Nonempty → zeroLocus F (vanishingIdeal F V) = V →
    (vanishingIdeal F V).IsPrime → ∀ x ∈ proj h '' V,
    dim {z ∈ V | proj h z = x} = dim V - dim (proj h '' V) := by sorry
end OMA.S_mo_94072
