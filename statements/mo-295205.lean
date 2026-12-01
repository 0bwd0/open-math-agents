import Mathlib

/-!
# A rank-one solution of a generalized Sylvester equation

A sufficient condition for a nonzero rank-one solution to AXB-CXD=0 is
that A and C agree on a nonzero column u, while B and D agree on a nonzero
row v. Then X = u vᵀ works. This is a special sufficient condition for the
nonunique low-rank case asked about in the question; no classification or
necessity is claimed.

Source: https://mathoverflow.net/questions/295205
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open Matrix
namespace OMA.S_mo_295205

theorem main : ∀ (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ)
  (u v : Fin n → ℂ), u ≠ 0 → v ≠ 0 →
  A *ᵥ u = C *ᵥ u → v ᵥ* B = v ᵥ* D →
  ∃ X : Matrix (Fin n) (Fin n) ℂ, X ≠ 0 ∧ X.rank ≤ 1 ∧ A*X*B-C*X*D = 0 := by sorry

end OMA.S_mo_295205