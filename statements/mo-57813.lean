import Mathlib
/-! # Stability of convex sets w.r.t. integration over [0,1]
https://mathoverflow.net/questions/57813

A counterexample to (1) in the Hausdorff locally convex product of real lines.
-/
namespace OMA.S_mo_57813
open Set Filter Topology
abbrev E := ℝ → ℝ

def CountablyConvex (U : Set E) : Prop :=
  ∀ (c : ℕ → ℝ) (f : ℕ → E), (∀ n, 0 ≤ c n) → HasSum c 1 →
    (∀ n, f n ∈ U) → ∃ y ∈ U, HasSum (fun n => c n • f n) y

def HasRiemann (g : ℝ → E) (y : E) : Prop :=
  ∀ V ∈ 𝓝 y, ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (t s : ℕ → ℝ),
    t 0 = 0 → t k = 1 → (∀ i < k, t i ≤ s i ∧ s i ≤ t (i+1) ∧ t (i+1) - t i < δ) →
    (∑ i ∈ Finset.range k, (t (i+1) - t i) • g (s i)) ∈ V

theorem main : ∃ (U : Set E) (g : ℝ → E), CountablyConvex U ∧
    (∀ x ∈ Icc (0 : ℝ) 1, g x ∈ U) ∧ HasRiemann g 0 ∧ (0 : E) ∉ U := by sorry
end OMA.S_mo_57813
