import Mathlib
/-! # What exactly is the relationship between Donsker-Varadhan variational formula and the Laplace principle?
https://mathoverflow.net/questions/432194

We test the proposed optimizer implication on the discrete two-point space. A law is
encoded by its mass at true; the speed t is the reciprocal of epsilon.
-/
namespace OMA.S_mo_432194
open Filter Topology
noncomputable def mean (p : ℝ) (f : Bool → ℝ) := (1-p)*f false + p*f true
noncomputable def kl (q p : ℝ) := (1-q)*Real.log ((1-q)/(1-p)) + q*Real.log (q/p)
noncomputable def lap (p t : ℝ) (g : Bool → ℝ) := Real.log (mean p (fun x => Real.exp (t*g x))) / t

theorem main : ∀ (p q : ℝ → ℝ) (I f : Bool → ℝ) (x : Bool),
  (∀ t > 0, p t ∈ Set.Ioo 0 1 ∧ q t ∈ Set.Ioo 0 1) →
  (∀ g : Bool → ℝ, Tendsto (fun t => lap (p t) t g) atTop
    (𝓝 (max (g false-I false) (g true-I true)))) →
  (∀ t > 0, ∀ r ∈ Set.Ioo (0:ℝ) 1, mean r f - kl r (p t)/t ≤ mean (q t) f - kl (q t) (p t)/t) →
  (∀ y, f y-I y ≤ f x-I x) →
  Tendsto (fun t => mean (q t) f) atTop (𝓝 (f x)) ∧
  Tendsto (fun t => kl (q t) (p t)/t) atTop (𝓝 (I x)) := by sorry
end OMA.S_mo_432194
