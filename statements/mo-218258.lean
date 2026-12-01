import Mathlib

/-! # Number of nodes in a given distance in a (random) regular graph
https://mathoverflow.net/questions/218258

Intersection numbers give an exact answer when the graph is distance-regular
around the chosen vertex. The peak criterion compares forward and backward
valencies, not layer sizes.
-/
namespace OMA.S_mo_218258
open Finset
noncomputable def layer {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V := by
  classical
  exact univ.filter (fun x => G.dist v x = i)
noncomputable def countAdj {V : Type*} (G : SimpleGraph V) (x : V) (s : Finset V) : ℕ := by
  classical
  exact (s.filter (G.Adj x)).card

theorem main : ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), G.Connected → G.IsRegularOfDegree d → ∀ (v : V) (R : ℕ),
    (∀ x, G.dist v x ≤ R) → (layer G v R).Nonempty →
    ∀ b c : ℕ → ℕ,
    (∀ i < R, ∀ x ∈ layer G v i, countAdj G x (layer G v (i+1)) = b i) →
    (∀ i < R, ∀ y ∈ layer G v (i+1), countAdj G y (layer G v i) = c i) →
    (∀ i < R, 0 < c i) →
    (∀ k ≤ R, (layer G v k).card = (∏ i ∈ range k, b i) / (∏ i ∈ range k, c i)) ∧
    (∀ m ≤ R, (∀ i < m, c i ≤ b i) → (∀ i, m ≤ i → i < R → b i ≤ c i) →
      ∀ k, (layer G v k).card ≤ (layer G v m).card) := by sorry
end OMA.S_mo_218258
