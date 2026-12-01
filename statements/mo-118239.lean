import Mathlib

/-! # Number of Inverse Pairs Modulo Prime p
Source: https://mathoverflow.net/questions/118239
-/
namespace OMA.S_mo_118239

/-- Each first coordinate in the intersection determines one ordered inverse pair. -/
theorem main : ∀ (p t : ℕ), Nat.Prime p → 1 ≤ t → t < p →
  let A : Finset (ZMod p) := (Finset.Icc 1 t).image (fun a : ℕ => (a : ZMod p))
  max 1 (2 * t - (p - 1)) ≤ (A ∩ A.image Inv.inv).card := by sorry

end OMA.S_mo_118239
