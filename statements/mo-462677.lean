import Mathlib
/-! # What are alternative or equivalent definitions of a positive-definite function on a group?
https://mathoverflow.net/questions/462677 -/
namespace OMA.S_mo_462677
open scoped ComplexOrder InnerProductSpace

theorem main : ∀ (G H : Type) [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : G → H →L[ℂ] H),
    (∀ f : G →₀ H, 0 ≤ ∑ s ∈ f.support, ∑ t ∈ f.support,
      inner ℂ (φ (star s * t) (f t)) (f s)) ↔
    (∀ (ι : Type) [Fintype ι] (g : ι → G) (v : ι → H),
      0 ≤ ∑ i, ∑ j, inner ℂ (φ (star (g i) * g j) (v j)) (v i)) := by sorry
end OMA.S_mo_462677
