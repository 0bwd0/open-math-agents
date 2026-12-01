import Mathlib
/-! # What are midway sections of simplices?
https://mathoverflow.net/questions/378880

Use barycentric coordinates at the step vertices. In even section dimension `2*m`,
the first block indexes vertices with `i = 0,...,m` initial minus signs; the second
indexes their negatives in height, with `2*m+1-i` initial minus signs. The coordinate
sum at the corresponding vertices is respectively `h` and `-h`. Thus `slice` is
exactly the midway section in this affine coordinate system. Both polytopes are in
standard form (affine equations and coordinate nonnegativity), so preservation of
all active coordinate inequalities identifies their face posets.
-/
namespace OMA.S_mo_378880
abbrev V (m : ℕ) := Fin (m+1) → ℝ
noncomputable def h (m : ℕ) (i : Fin (m+1)) : ℝ := 2*(m:ℝ)+1-2*(i.val:ℝ)
def slice (m : ℕ) : Set (V m × V m) := {p | (∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2 i) ∧ (∑ i, p.1 i) + (∑ i, p.2 i) = 1 ∧ (∑ i, h m i * p.1 i) = ∑ i, h m i * p.2 i}
def simplex (m : ℕ) : Set (V m) := {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ e : slice m ≃ (simplex m ×ˢ simplex m : Set (V m × V m)), ∀ p i, (((e p).val.1 i = 0) ↔ p.val.1 i = 0) ∧ (((e p).val.2 i = 0) ↔ p.val.2 i = 0) := by sorry
end OMA.S_mo_378880
