import Mathlib
/-! # Classification of n-dimensional rook subgraphs
https://mathoverflow.net/questions/348158

Finite recognition criterion: color the edges, delete each color in turn,
and test separations in the resulting spanning subgraphs. -/
namespace OMA.S_mo_348158

def deleted {V : Type*} {n : ℕ} (G : SimpleGraph V) (c : V → V → Fin n) (s : ∀ x y, G.Adj x y → c x y = c y x) (i : Fin n) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x y ≠ i
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by rw [s y x h.1.symm]; exact h.2⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem main : ∀ (n : ℕ), 0 < n → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
  G.Connected →
  ((∃ f : V → Fin n → ℕ, Function.Injective f ∧ ∀ x y, G.Adj x y ↔ ∃ i, f x i ≠ f y i ∧ ∀ j, j ≠ i → f x j = f y j) ↔
  ∃ (c : V → V → Fin n) (s : ∀ x y, G.Adj x y → c x y = c y x),
    (∀ x y, G.Adj x y → ¬ (deleted G c s (c x y)).Reachable x y) ∧
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ i j, i ≠ j ∧ ¬ (deleted G c s i).Reachable x y ∧ ¬ (deleted G c s j).Reachable x y)) := by sorry
end OMA.S_mo_348158
