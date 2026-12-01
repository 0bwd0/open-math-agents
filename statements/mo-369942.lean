import Mathlib

/-! # Analogue of Lipschitz continuity of W^{1,∞} for Hölder continuity and Sobolev-Slobodeckij spaces
https://mathoverflow.net/questions/369942

Finite essential suprema are expressed by a.e. bounds, and the embedding is understood up to a.e. equality. Values outside the open set play no role.
-/
namespace OMA.S_mo_369942
open MeasureTheory Set

theorem main : ∀ (n : ℕ), 0 < n → ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → U.Nonempty →
    ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (B K : ℝ), 0 ≤ K →
    (∀ᵐ x ∂volume.restrict U, |u x| ≤ B) →
    (∀ᵐ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.restrict U).prod (volume.restrict U),
      |u z.1 - u z.2| ≤ K * dist z.1 z.2 ^ a) →
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, u =ᵐ[volume.restrict U] v ∧
      (∀ x ∈ U, |v x| ≤ B) ∧ ∀ x ∈ U, ∀ y ∈ U, |v x - v y| ≤ K * dist x y ^ a := by sorry
end OMA.S_mo_369942
