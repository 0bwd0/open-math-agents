import Mathlib
/-! # On the prime spectrum of R[[X]] when the prime spectrum of R is Noetherian
https://mathoverflow.net/questions/323581
-/
namespace OMA.S_mo_323581
/-- Ascending chain condition restricted to radical ideals. -/
def ACC (R : Type) [CommRing R] : Prop := ∀ I : ℕ →o Ideal R, (∀ n, (I n).IsRadical) → ∃ n, ∀ m, n ≤ m → I n = I m
 theorem main : ∀ (R : Type) [CommRing R], ACC R → ACC (PowerSeries R) := by sorry
end OMA.S_mo_323581
