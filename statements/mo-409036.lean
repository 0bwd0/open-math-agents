import Mathlib
/-! # Compact expression for triples of subsets with total sum zero
https://mathoverflow.net/questions/409036
-/
namespace OMA.S_mo_409036
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
abbrev R (G : Type*) [AddCommGroup G] := AddMonoidAlgebra ℕ (ℕ × ℕ × ℕ × G)
noncomputable def factor (a b c : ℕ) : R G := ∏ g : G, (1 + AddMonoidAlgebra.single (a,b,c,g) 1)
def wt (s : Finset G) := ∑ g ∈ s, g
theorem main : ∀ k : ℕ,
 ((Finset.univ.powerset ×ˢ (Finset.univ.powerset ×ˢ Finset.univ.powerset)).filter (fun t : Finset G × Finset G × Finset G => t.1.card = k ∧ t.2.1.card = k ∧ t.2.2.card = k ∧ wt t.1 + wt t.2.1 + wt t.2.2 = 0)).card =
 (factor 1 0 0 * factor 0 1 0 * factor 0 0 1 : R G).coeff (k,k,k,0) := by sorry
end OMA.S_mo_409036
