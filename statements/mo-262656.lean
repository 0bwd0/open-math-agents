import Mathlib
/-!
# A boundary counterexample to a proposed Sobolev-space identification
On Ω=(0,1), the constant function 1 is smooth, integrable, and has zero
integrable derivative, hence belongs to the generating class in the
question. Its limit at the boundary is 1, so it does not vanish at infinity
on Ω. Thus the proposed identification with C₀(Ω)∩W¹,¹(Ω) fails.
Source: https://mathoverflow.net/questions/262656
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_262656

open Filter MeasureTheory

theorem main :
  IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 ∧
  (∫ x in (0:ℝ)..1, (1:ℝ)) = 1 ∧
  (∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x) ∧
  Tendsto (fun _ : ℝ => (1:ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
  ¬ Tendsto (fun _ : ℝ => (1:ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
end OMA.S_mo_262656