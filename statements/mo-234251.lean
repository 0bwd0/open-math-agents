import Mathlib

/-! # Metric analogues of bounded variation
https://mathoverflow.net/questions/234251

On the compact square with its maximum metric, the Voronoi criterion for a
bounded function of the vertical coordinate alone forces it to be constant.
In particular it fails even for the vertical coordinate projection.
-/
namespace OMA.S_mo_234251

abbrev I := Set.Icc (0 : ℝ) 1

def VoronoiBV {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  BddAbove (Set.range f) ∧ BddBelow (Set.range f) ∧
  ∃ V : ℝ, 0 < V ∧ ∀ (n : ℕ), 0 < n → ∀ (c : Fin n ↪ X) (p : X → Fin n),
    (∀ x j, dist x (c (p x)) ≤ dist x (c j)) →
    (∑ i, (sSup (f '' {x | p x = i}) - sInf (f '' {x | p x = i}))) ≤ V

theorem main : ∀ g : I → ℝ,
    VoronoiBV (fun z : I × I => g z.2) ↔ ∀ u v, g u = g v := by sorry

end OMA.S_mo_234251
