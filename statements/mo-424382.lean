import Mathlib

/-! # Construction of a function by transfinite recursion
Source: https://mathoverflow.net/questions/424382
-/
namespace OMA.S_mo_424382

/-- Closed, with a different point of the set in every positive-radius ball about each point. -/
def IsPerfectRealSet (S : Set ℝ) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ x ∧ dist y x < ε

/-- Use the reals as an index set of cardinality continuum. -/
theorem main : ∀ (F : ℝ → ℝ → ℝ) (K : Set ℝ), K.Nonempty → IsPerfectRealSet K →
    ∃ g : ℝ → ℝ, ∀ (i : ℝ) (P : Set ℝ), P.Nonempty → IsPerfectRealSet P →
      (fun x => g x + F i x) '' P ⊂ K := by sorry

end OMA.S_mo_424382
