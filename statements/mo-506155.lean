import Mathlib
/-! # Non-equivalent norms in the Picard–Lindelöf fixed-point argument
https://mathoverflow.net/questions/506155 -/
namespace OMA.S_mo_506155
open Set
open scoped NNReal
noncomputable section
abbrev I (h : ℝ) := Icc (0 : ℝ) h
abbrev V (h : ℝ) := C(I h, ℝ)
def extV {h : ℝ} (H : 0 ≤ h) (v : V h) (t : ℝ) := v (projIcc 0 h H t)
/-- A C¹ path in velocity coordinates, with prescribed initial value. -/
def path {h : ℝ} (H : 0 ≤ h) (a : ℝ) (v : V h) (t : ℝ) := a + ∫ s in 0..t, extV H v s
/-- Picard iteration in velocity coordinates: integrate the new velocity to recover the path. -/
def step {h : ℝ} (H : 0 ≤ h) (a : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (v : V h) : V h :=
  ⟨fun t => f t (path H a v t), by
    have hc : Continuous (extV H v) := v.continuous.comp (continuous_projIcc ..)
    have hp : Continuous (path H a v) := continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable ..) 0)
    exact hf.comp (continuous_subtype_val.prodMk (hp.comp continuous_subtype_val))⟩
theorem main : ∀ (h : ℝ) (hh : 0 < h) (a : ℝ) (L : ℝ≥0) (hs : (L : ℝ) * h < 1)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hl : ∀ t ∈ I h, LipschitzWith L (f t)),
    CompleteSpace (V h) ∧
    (∀ v : V h, ∀ t : I h, HasDerivAt (path hh.le a v) (v t) t.val) ∧
    (∀ ε : ℝ, 0 < ε → ∃ v : V h, 1 ≤ ‖v‖ ∧ ∀ t : I h, |path hh.le a v t - a| < ε) ∧
    ContractingWith (L * ⟨h, hh.le⟩) (step hh.le a f hf) ∧
    ∃! v : V h, ∀ t : I h, v t = f t (path hh.le a v t) := by sorry
end
end OMA.S_mo_506155
