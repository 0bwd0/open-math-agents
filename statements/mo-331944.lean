import Mathlib
/-! # Edgeweight-Conditions for Statistically Self-similar Complete Weighted Graphs
https://mathoverflow.net/questions/331944 -/
namespace OMA.S_mo_331944
open Finset
noncomputable def cost {V : Type*} [Fintype V] (w : V → V → ℝ) (T : SimpleGraph V) : ℝ := by
  classical
  exact ∑ v, ∑ u ∈ T.neighborFinset v, w v u / 2
def mst {V : Type*} [Fintype V] (w : V → V → ℝ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ S : SimpleGraph V, S.IsTree → cost w T ≤ cost w S
noncomputable def freq {V : Type*} [Fintype V] (T : SimpleGraph V) (d : ℕ) : ℚ := by
  classical
  exact ((univ.filter (fun v => T.degree v = d)).card : ℚ) / Fintype.card V
theorem main : ∀ (n : ℕ) (_ : 3 ≤ n) (w : Fin n → Fin n → ℝ) (_ : ∀ i j, w i j = w j i)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], mst w T → (∀ S, mst w S → S = T) →
    ∀ k : ℕ, let A := {v : Fin n // T.degree v = k}; Nonempty A →
    ∀ U : SimpleGraph A, mst (fun i j : A => w i.val j.val) U → ¬ ∀ d, freq U d = freq T d := by sorry
end OMA.S_mo_331944
