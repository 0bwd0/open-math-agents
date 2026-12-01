import Mathlib

/-! # Invariants and subgroups
https://mathoverflow.net/questions/288187

Counterexample with reductive groups: SL₂ acts on SL₂ × A¹ by left multiplication
on the first factor; the subgroup is the identity. Regular functions on these
closed affine sets are restrictions of polynomials in the five ambient coordinates.
-/
namespace OMA.S_mo_288187

variable (K : Type*) [Field K]
abbrev G := Matrix.SpecialLinearGroup (Fin 2) K
abbrev Space := G K × K
abbrev Coord := Option (Fin 2 × Fin 2)
def coords (x : Space K) : Coord → K
  | none => x.2
  | some (i,j) => x.1.val i j
noncomputable def value (p : MvPolynomial Coord K) (x : Space K) := MvPolynomial.eval (coords K x) p
def act (g : G K) (x : Space K) : Space K := (g * x.1, x.2)
-- A closed slice cut out by four explicit polynomial equations.
def slice (x : Space K) : Prop := x.1.val 0 0 = 1 ∧ x.1.val 1 0 = 0 ∧ x.1.val 1 1 = 1 ∧ x.1.val 0 1 ^ 2 = x.2

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] [CharP K 2],
    (∀ x z : Space K, (∃ g : G K, act K g x = z) ↔ z.2 = x.2) ∧
    (∀ x : Space K, ∃! z : Space K, slice K z ∧ ∃ g : G K, act K g x = z) ∧
    (∃ q : MvPolynomial Coord K, ¬ ∃ p : MvPolynomial Coord K,
      (∀ (g : G K) (x : Space K), value K p (act K g x) = value K p x) ∧
      ∀ z : Space K, slice K z → value K p z = value K q z) := by sorry
end OMA.S_mo_288187
