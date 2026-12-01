import Mathlib

/-! # How to obtain the probability distribution of a sum of dependent discrete random variables more efficiently
https://mathoverflow.net/questions/278622 -/
namespace OMA.S_mo_278622
open MeasureTheory

noncomputable def kernel (M : ℕ) (a b : ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ := fun u v =>
  let p := 1 / (1 + Real.exp (-(a + b * (u.val : ℝ))))
  if u ≤ v then ((M-u.val).choose (v.val-u.val) : ℝ) * p^(v.val-u.val) * (1-p)^(M-v.val) else 0

/-- Repeated squaring with one recursive call on the half exponent. -/
noncomputable def fast {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if t = 0 then 1 else
    let H := fast K (t/2)
    if t%2 = 0 then H*H else H*H*K
termination_by t
decreasing_by omega

/-- `S` denotes the partial sums. The joint-probability equation expresses the
conditional binomial law without division by the mass of a possibly null state. -/
theorem main : ∀ (T M : ℕ) (_ : 0 < T) (_ : 0 < M) (m : Fin (M+1)) (_ : 0 < m.val)
    (a b : ℝ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → Fin (M+1)), (∀ t, Measurable (S t)) → (∀ ω, S 0 ω = 0) →
    (∀ t < T, ∀ u v, μ.real {ω | S t ω = u ∧ S (t+1) ω = v} =
      μ.real {ω | S t ω = u} * kernel M a b u v) →
    μ.real {ω | S T ω = m} = fast (kernel M a b) T 0 m := by sorry

end OMA.S_mo_278622
