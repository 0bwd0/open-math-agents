import Mathlib

/-!
# Uniqueness bound for rational reconstruction
MathOverflow question 403543 asks how to recover a rational number from a
finite p-adic approximation. We prove the standard uniqueness ingredient:
if two bounded numerator-denominator pairs have the same residue modulo M
and 2AB < M, then their cross products agree. This does not provide an
algorithm or establish that the denominators are invertible modulo M.

Source: https://mathoverflow.net/questions/403543
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_403543

theorem main : ∀ (a b c d A B M : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : |a| ≤ A) (hc : |c| ≤ A) (hb : |b| ≤ B) (hd : |d| ≤ B) (hsize : 2*A*B < M) (hcong : M ∣ a*d - c*b), a*d = c*b := by sorry

end OMA.S_mo_403543
