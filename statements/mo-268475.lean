import Mathlib

/-! # About the representation theory of SL₂ in positive characteristic
https://mathoverflow.net/questions/268475
-/
namespace OMA.S_mo_268475

abbrev Sym (k : Type) (n : ℕ) := Fin (n+1) → k

/-- Coordinates in the basis X^(n-i) Y^i: expand the two transformed factors by the binomial theorem. -/
noncomputable def act {k : Type} [Field k] (n : ℕ) (A : Matrix (Fin 2) (Fin 2) k)
    (v : Sym k n) : Sym k n := fun t => ∑ i : Fin (n+1), v i *
    (∑ j ∈ Finset.range (n-i.val+1), ∑ l ∈ Finset.range (i.val+1),
      if j+l = t.val then ((n-i.val).choose j : k) * (i.val.choose l : k) *
        A 0 0 ^ (n-i.val-j) * A 1 0 ^ j * A 0 1 ^ (i.val-l) * A 1 1 ^ l else 0)

def intertwines {k : Type} [Field k] {p q : ℕ} (f : Sym k p →ₗ[k] Sym k q) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) k, A.det = 1 → ∀ v, f (act p A v) = act q A (f v)

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (c : ℕ) [Fact c.Prime] [CharP k c],
  (∀ p q : ℕ, (∃ f : Sym k p →ₗ[k] Sym k q, intertwines f ∧ f ≠ 0) ↔ p = q) ∧
  (∀ n (f : Sym k n →ₗ[k] Sym k n), intertwines f → ∃ a : k, f = a • LinearMap.id) := by sorry

end OMA.S_mo_268475
