import Mathlib

/-!
# Sierksma's conjecture on the number of Tverberg partitions ("Dutch cheese problem")

Source: G. Sierksma, *Convexity without linearity; the Dutch cheese problem*, mimeographed notes,
University of Groningen (1979); see I. Bárány and P. Soberón, *Tverberg's theorem is 50 years
old: a survey*, Bull. Amer. Math. Soc. 55 (2018) (arXiv:1712.06119). Statement: every set of
`(r - 1)(d + 1) + 1` points in `ℝᵈ` has at least `((r - 1)!)ᵈ` Tverberg partitions into `r` parts.
The bound is attained (White; Bukh, Loh, Nivasch; Pór). Known: `r = 2` (Radon) and `d = 1`;
the only verified non-trivial case is `d = 2`, `r = 3` (Hell 2008; elementary proof by
P. Soberón, arXiv:2604.18485, 2026, which says the conjecture has remained open for almost fifty
years). General lower bounds are about `((r - 1)!)^{d/2}` for prime powers `r` (Vučić and
Živaljević; Hell).

Modelling choices:
* The points are an injective family `X : Fin N → ℝᵈ` (`ℝᵈ = Fin d → ℝ`) with
  `N = (r - 1)(d + 1) + 1`.
* A Tverberg partition into `r` parts is an (unordered) partition of the index set into `r`
  nonempty blocks whose convex hulls have a common point; partitions are `Finpartition`s of
  `Finset.univ`, whose blocks are nonempty by definition, and they are counted with `Set.ncard`.
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

/-- The number of Tverberg partitions of the points `X` into `r` parts. -/
noncomputable def numTverbergPartitions {N d : ℕ} (X : Fin N → (Fin d → ℝ)) (r : ℕ) : ℕ :=
  {P : Finpartition (Finset.univ : Finset (Fin N)) | P.parts.card = r ∧
    (⋂ p ∈ P.parts, convexHull ℝ (X '' (p : Set (Fin N)))).Nonempty}.ncard

/-- Sierksma: `(r - 1)(d + 1) + 1` points in `ℝᵈ` have at least `((r - 1)!)ᵈ` Tverberg
partitions into `r` parts. -/
theorem main : ∀ (r d : ℕ), 2 ≤ r → 1 ≤ d →
    ∀ X : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), Function.Injective X →
      ((r - 1).factorial) ^ d ≤ numTverbergPartitions X r := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture
