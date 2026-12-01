import Mathlib
/-! # Annihilator of a closed subgroup of adeles
https://mathoverflow.net/questions/269823
-/
namespace OMA.S_mo_269823
open NumberField IsDedekindDomain
open scoped NumberField
variable (K : Type*) [Field K] [NumberField K]
abbrev V := HeightOneSpectrum (𝓞 K)
abbrev F (v : V K) := v.adicCompletion K
noncomputable abbrev O (v : V K) := v.adicCompletionIntegers K
noncomputable abbrev A := AdeleRing (𝓞 K) K
variable {K}
/-- Local conductor (for the standard trace character this is the inverse different). -/
def conductor {v : V K} (χ : AddChar (F K v) Circle) : Set (F K v) :=
  {x | ∀ u ∈ O K v, χ (x*u) = 1}
noncomputable def pairing (φ : (v : InfinitePlace K) → AddChar v.Completion Circle)
    (χ : (v : V K) → AddChar (F K v) Circle) (b h : A K) : Circle :=
  (∏ v, φ v (b.1 v * h.1 v)) * ∏ᶠ v, χ v (b.2 v * h.2 v)
/-- For local generators t_v = π_v ^ n_v, the finite factors of the answer
are t_v⁻¹ times the local conductor; the infinite factors vanish. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K]
    (φ : (v : InfinitePlace K) → AddChar v.Completion Circle)
    (χ : (v : V K) → AddChar (F K v) Circle)
    (_ : ∀ v, ∃ z, φ v z ≠ 1)
    (_ : ∀ᶠ v in Filter.cofinite, (1 : F K v) ∈ conductor (χ v))
    (t : (v : V K) → F K v) (_ : ∀ v, t v ≠ 0)
    (_ : ∀ᶠ v in Filter.cofinite, t v = 1) (b : A K),
    (∀ h : A K, (∀ v, ∃ u ∈ O K v, h.2 v = t v * u) → pairing φ χ b h = 1) ↔
    (∀ v, b.1 v = 0) ∧ ∀ v, b.2 v * t v ∈ conductor (χ v) := by sorry
end OMA.S_mo_269823
