import Mathlib

/-! # Local conditions on vertex-transitive graphs that guarantee polynomial growth
https://mathoverflow.net/questions/514593

A sufficient geometric condition is uniform volume doubling at dyadic scales at one vertex.
-/
namespace OMA.S_mo_514593

def B {V : Type*} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.dist x y ≤ r}

theorem main : ∀ {V : Type*} [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ x y : V, ∃ e : G.Iso G, e x = y) →
    (∀ x r, (B G x r).Finite) →
    ∀ (o : V) (K : ℕ), (∀ n : ℕ, (B G o (2^(n+1))).ncard ≤ K * (B G o (2^n)).ncard) →
    ∃ C d : ℕ, ∀ (x : V) (r : ℕ), (B G x r).ncard ≤ C * (r+1)^d := by sorry

end OMA.S_mo_514593
