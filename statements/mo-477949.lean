import Mathlib

/-!
# Cluster minimizing sum of cost of clusters
[Source](https://mathoverflow.net/questions/477949)
-/

namespace OMA.S_mo_477949

/-- The total clustering cost of a partition `C` of `Fin (g * B)` into `g` clusters
of size `B`, where each unit in cluster `s` incurs the `w`-weighted linear combination
of the average features in cluster `s`. -/
noncomputable def clusterCost {g B p : ℕ} (x : Fin (g * B) → Fin p → ℝ)
    (w : Fin p → ℝ) (C : Fin g → Finset (Fin (g * B))) : ℝ :=
  ∑ s : Fin g, ∑ _i ∈ C s, ∑ j : Fin p, w j * ((∑ k ∈ C s, x k j) / (B : ℝ))

/-- A valid clustering into `g` clusters of fixed size `B`. -/
def IsValidClustering {g B : ℕ} (C : Fin g → Finset (Fin (g * B))) : Prop :=
  (∀ s₁ s₂ : Fin g, s₁ ≠ s₂ → Disjoint (C s₁) (C s₂)) ∧
    (∀ s : Fin g, (C s).card = B) ∧ Finset.univ.biUnion C = Finset.univ

theorem main : ∀ (g B p : ℕ), 0 < g → 0 < B → 0 < p →
    ∀ (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
      (C : Fin g → Finset (Fin (g * B))),
      IsValidClustering C →
      clusterCost x w C = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j ∧
      ∀ (C' : Fin g → Finset (Fin (g * B))), IsValidClustering C' →
        clusterCost x w C ≤ clusterCost x w C' := by
  sorry

end OMA.S_mo_477949
