import Mathlib
/-! # Moments of matrix multiplied with diagonal matrix with Gaussians
https://mathoverflow.net/questions/147419

We specify the circular Gaussian marginal by its (determining) scalar mixed moments. Independence is modeled by product measure. The circulant kernel is given by inverse Fourier transform of its ordered eigenvalues.
-/
namespace OMA.S_mo_147419
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate
abbrev I (d : ℕ) := ZMod d
noncomputable def kernel (d : ℕ) [NeZero d] (eig : I d → ℂ) (i j : I d) : ℂ := (∑ k, eig k * Complex.exp (2 * Real.pi * Complex.I * ((k*(i-j)).val : ℂ) / d)) / d
def Paths (A : Type) : ℕ → Type
| 0 => PUnit
| n+1 => Paths A n × A
instance instPaths (A : Type) [Fintype A] (n : ℕ) : Fintype (Paths A n) := by induction n with | zero => exact inferInstanceAs (Fintype PUnit) | succ n ih => exact inferInstanceAs (Fintype (Paths A n × A))
noncomputable def weight {A : Type} [DecidableEq A] (T : A → A → ℂ) (i : A) : (n : ℕ) → Paths A n → A → ℂ
| 0, _, j => if i=j then 1 else 0
| n+1, (p,k), j => weight T i n p k * T k j
def count {A : Type} [DecidableEq A] (src : Bool) : (n : ℕ) → Paths A n → A → A → ℕ
| 0, _, _, _ => 0
| n+1, (p,k), j, a => count src n p k a + (if a = (if src then k else j) then 1 else 0)
theorem main : ∀ (d : ℕ) [NeZero d] (eig : I d → ℂ) (v : ℝ) (_ : 0 < v) (μ : Measure ℂ) [IsProbabilityMeasure μ], (∀ r s : ℕ, Integrable (fun z : ℂ => conj z ^ r * z ^ s) μ ∧ (∫ z : ℂ, conj z ^ r * z ^ s ∂μ) = (if r=s then (r.factorial : ℂ) * (v : ℂ)^r else 0)) → ∀ (n : ℕ) (i j : I d), (∫ z : I d → ℂ, ((diagonal (fun a => conj (z a)) * (of (kernel d eig)) * diagonal z)^n) i j ∂Measure.pi (fun _ => μ)) = ∑ p : Paths (I d) n, weight (kernel d eig) i n p j * ∏ a, (if count true n p j a = count false n p j a then ((count true n p j a).factorial : ℂ) * (v : ℂ)^(count true n p j a) else 0) := by sorry
end OMA.S_mo_147419
