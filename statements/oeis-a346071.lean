import Mathlib
/-! # A346071: least cube root with at least n distinct three-cube representations
https://oeis.org/A346071 -/
namespace OMA.S_oeis_a346071

def qualifies (n m : ℕ) : Prop := ∃ f : Fin n → ℕ × ℕ × ℕ, Function.Injective f ∧ ∀ i, let (x,y,z) := f i; x > y ∧ y > z ∧ z > 0 ∧ m^3 = x^3+y^3+z^3

theorem main : ∀ n : ℕ, 0 < n → ∃ m, IsLeast {s | qualifies n s} m := by sorry
end OMA.S_oeis_a346071
