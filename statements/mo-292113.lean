import Mathlib

/-!
Source: https://mathoverflow.net/questions/292113
Formalization: AI-generated with Codex, submitted by @Genbox.

In dimension one the ball is (x-r,x+r). For arbitrary center and positive
radius its intersection with [0,1] has volume
max(0, min(1,x+r)-max(0,x-r)); ENNReal.ofReal implements the truncation.
Higher-dimensional intersections are not addressed.
-/
namespace OMA.S_mo_292113

open MeasureTheory
open scoped ENNReal

theorem main : ∀ (x r : ℝ) (hr : 0 < r),
    volume (Set.Ioo (x-r) (x+r) ∩ Set.Icc (0 : ℝ) 1) =
      ENNReal.ofReal (min 1 (x+r) - max 0 (x-r)) := by
  sorry

end OMA.S_mo_292113
