import OMAStatements.S_mo_152299
import Mathlib

open Complex Filter Topology

private lemma regular {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, z ≠ -(n : ℂ) := by
  intro n h
  rw [h] at hz
  simp at hz
  exact (not_lt_of_ge (Nat.cast_nonneg n)) hz

private lemma beta_step (x r : ℂ) (hx : 0 < x.re) (hr : 0 < r.re) :
    digamma (x+r) = digamma x - deriv (fun z : ℂ => betaIntegral z r) x / betaIntegral x r := by
  have hs : 0 < (x+r).re := by simpa using add_pos hx hr
  have hX := Complex.Gamma_ne_zero (regular hx)
  have hR := Complex.Gamma_ne_zero (regular hr)
  have hS := Complex.Gamma_ne_zero (regular hs)
  have E : (fun z : ℂ => betaIntegral z r) =ᶠ[𝓝 x] fun z => Gamma z * Gamma r / Gamma (z+r) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx] with z hz
    exact Complex.betaIntegral_eq_Gamma_mul_div z r hz hr
  have D := ((Complex.differentiableAt_Gamma x (regular hx)).hasDerivAt.mul_const (Gamma r)).div ((Complex.differentiableAt_Gamma (x+r) (regular hs)).hasDerivAt.comp x ((hasDerivAt_id x).add_const r)) hS
  rw [E.deriv_eq, Complex.betaIntegral_eq_Gamma_mul_div x r hx hr]
  change deriv Complex.Gamma (x+r) / Gamma (x+r) = deriv Complex.Gamma x / Gamma x - _
  rw [show deriv (fun z : ℂ => Gamma z * Gamma r / Gamma (z+r)) x = _ from D.deriv]
  simp only [Function.comp_apply, id_eq, mul_one]
  field_simp
  <;> ring

private lemma whole (x : ℂ) (hx : ∀ k : ℕ, x ≠ -(k : ℂ)) (n : ℕ) :
    digamma (x+n) = digamma x + ∑ k ∈ Finset.range n, (x+k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ k : ℕ, x+n ≠ -(k : ℂ) := by
      intro k hk
      apply hx (k+n)
      push_cast
      linear_combination hk
    rw [Nat.cast_succ, ← add_assoc, digamma_apply_add_one _ h, ih, Finset.sum_range_succ, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_152299.main := by
  intro x p q hq r hx hy N H hN hH
  have E := beta_step (x+N) (r+H) hN hH
  rw [show x+(N:ℂ)+(r+H) = x+r+((N+H:ℕ):ℂ) by push_cast; ring, whole _ hy, whole _ hx] at E
  linear_combination E
