import Mathlib

/-! # Circulant matrix inverse in GF(p)
https://mathoverflow.net/questions/460002

Frobenius powering method in the cyclic convolution algebra. Search for
repeated residues among 1,p,...,p^n modulo n. A single candidate power
then both tests invertibility and supplies the inverse polynomial.
-/
namespace OMA.S_mo_460002
open Polynomial
abbrev Cyclic (p n : ℕ) := AdjoinRoot ((X : (ZMod p)[X]) ^ n - 1)
noncomputable def symbol (p n : ℕ) (f : (ZMod p)[X]) : Cyclic p n :=
  AdjoinRoot.mk _ f

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    (∃ s t : ℕ, s < t ∧ t ≤ n ∧ p ^ s % n = p ^ t % n) ∧
    ∀ s t : ℕ, s < t → p ^ s % n = p ^ t % n →
    ∀ f : (ZMod p)[X], let a := symbol p n f
      IsUnit a ↔ a * a ^ (p ^ t - p ^ s - 1) = 1 := by sorry
end OMA.S_mo_460002
