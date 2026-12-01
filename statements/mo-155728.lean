import Mathlib

namespace OMA.S_mo_155728

/-- The centered uniform marginal on [−√3,√3] has mean zero and variance 1,
    and the volume ratio of consecutive √3-cubes is 1/(2√3). This supplies
    the coordinate-projection benchmark for the isotropic cube; product-moment
    and geometric projection identifications are not formalized here.
    Source: https://mathoverflow.net/questions/155728
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∫ x in (-Real.sqrt 3)..(Real.sqrt 3), x) = 0 ∧
    (∫ x in (-Real.sqrt 3)..(Real.sqrt 3), x^2) / (2 * Real.sqrt 3) = 1 ∧
    (∀ d : ℕ,
      (MeasureTheory.volume (Set.Icc (fun _ : Fin d => -Real.sqrt 3)
        (fun _ : Fin d => Real.sqrt 3))).toReal /
      (MeasureTheory.volume (Set.Icc (fun _ : Fin (d+1) => -Real.sqrt 3)
        (fun _ : Fin (d+1) => Real.sqrt 3))).toReal = 1 / (2 * Real.sqrt 3)) := by
  sorry

end OMA.S_mo_155728