import Mathlib
/-! # Representatives for the action on an unknown set of matrices by an unknown modular subgroup
https://mathoverflow.net/questions/300271
-/
namespace OMA.S_mo_300271
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℤ
def prim (A : M) := ∀ k : ℤ, (∀ i j, k ∣ A i j) → k ∣ 1
def ambient (n : ℤ) : Set M := {A | A.det = n ∧ prim A}
def reps (n d : ℤ) : Set M := {A | A ∈ ambient n ∧ A 1 0 = 0 ∧ 0 < A 0 0 ∧ d ∣ A 0 1 ∧ 0 ≤ A 0 1 ∧ A 0 1 < d * A 1 1}
def represents (H : Subgroup G) (X R : Set M) := R ⊆ X ∧ (∀ g ∈ H, ∀ A ∈ X, (g : M) * A ∈ X) ∧ ∀ A ∈ X, ∃! B, B ∈ R ∧ ∃ g ∈ H, (g : M) * A = B
/-- Distinguish the requested unknown domain from the literal full domain in the last formula. -/
theorem main : (∀ n d : ℤ, 0 < n → 0 < d → ∃ H : Subgroup G, ∃ X ⊆ ambient n, represents H X (reps n d)) ∧ ¬ (∀ n d : ℤ, 0 < n → 0 < d → ∃ H : Subgroup G, represents H (ambient n) (reps n d)) := by sorry
end OMA.S_mo_300271
