import Mathlib
/-! # Extending a representation of a free group to an extension of a mapping torus
https://mathoverflow.net/questions/368001

Increasing self-homeomorphisms of the line are exactly its order automorphisms.
The criterion is simultaneous conjugacy on the given free generators. -/
namespace OMA.S_mo_368001
abbrev Line := ℝ ≃o ℝ
abbrev F (n : ℕ) := FreeGroup (Fin n)
abbrev action {n : ℕ} (φ : MulAut (F n)) := zpowersHom _ φ
theorem main : ∀ (n : ℕ) (φ : MulAut (F n)) (ρ : F n →* Line) (_ : ρ ≠ 1),
    (∃ R : SemidirectProduct (F n) (Multiplicative ℤ) (action φ) →* Line,
      R.comp SemidirectProduct.inl = ρ) ↔
    ∃ h : Line, ∀ i : Fin n, ρ (φ (FreeGroup.of i)) =
      h * ρ (FreeGroup.of i) * h⁻¹ := by sorry
end OMA.S_mo_368001
