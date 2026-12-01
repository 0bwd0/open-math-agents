import Mathlib

/-! # Clifford Algebra - axiomatic definition by Hestenes
https://mathoverflow.net/questions/410630

Countermodel for the questions about A1–A6, prior to the additional Clifford axioms.
The four displayed grades are extended by zero in every higher degree.
-/
namespace OMA.S_mo_410630

abbrev G := ℝ × ZMod 2

def Compatible (p : ℕ → G → G) (s : G) : Prop :=
  ∀ r x, p r (s*x) = s*p r x ∧ s*p r x = p r x*s

theorem main : ∃ p : ℕ → G → G,
    (∀ r x y, p r (x+y) = p r x + p r y) ∧
    (∀ r x, p r (p r x) = p r x) ∧
    (∀ r ≥ 4, ∀ x, p r x = 0) ∧
    (∀ x, (∑ r ∈ Finset.range 4, p r x) = x) ∧
    (∀ x, p 0 x = x ↔ x.2 = 0) ∧
    (∀ s, p 0 s = s → Compatible p s) ∧
    (∀ s, p 1 s = s → Compatible p s) ∧
    (∃ s, s ≠ 0 ∧ p 1 s = s ∧ p 0 s ≠ s) ∧
    p 0 1 ≠ 1 ∧
    (∃ a b : Fin 4 → G, a ≠ b ∧ (∀ i : Fin 4, p i (a i) = a i ∧ p i (b i) = b i) ∧
      (∑ i, a i) = ∑ i, b i) ∧
    (∀ (K : Type) [Field K], ¬ Nonempty (Module K G)) := by sorry
end OMA.S_mo_410630
