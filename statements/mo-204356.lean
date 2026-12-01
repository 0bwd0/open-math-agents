import Mathlib

/-!
# Rank-zero Bohr sets do not control sparse one-dimensional progressions

For d = 1, a rank-(d-1) Bohr set has no defining inequalities and is all
of ℤ. The progressions {-p, 0, p} have three points, but every interval
[-N,N] containing them has at least 2p+1 points. Thus no constant depending
only on d can satisfy the requested bound. The statement gives an explicit
counterexample for every natural constant C (hence for every real constant).

Source: https://mathoverflow.net/questions/204356
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_204356

noncomputable def progression (p : ℕ) : Finset ℤ := (Finset.Icc (-1 : ℤ) 1).image (fun z => z * (p : ℤ))

theorem main : ∀ C : ℕ, ∃ p : ℕ, 0 < p ∧ ∀ N : ℕ, p ≤ N →
    progression p ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    C * (progression p).card < (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by sorry

end OMA.S_mo_204356