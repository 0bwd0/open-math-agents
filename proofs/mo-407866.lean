import OMAStatements.S_mo_407866
import Mathlib

open OMA.S_mo_407866
open scoped ContDiff

private lemma deriv_sec {f : ℝ → ℝ} (h : Section f) : Section (deriv f) := by
  refine ⟨h.1.deriv', ?_⟩
  intro x
  have e : (fun y => f (y + T)) = f := funext h.2
  have hd := ((h.1.differentiable (by simp) (x + T)).hasDerivAt.comp x ((hasDerivAt_id x).add_const T))
  have he : HasDerivAt (fun y => f (y + T)) (deriv f (x + T)) x := by simpa [Function.comp_def] using hd
  rw [e] at he
  exact he.deriv.symm

private lemma parts {f g : ℝ → ℝ} (hf : Section f) (hg : Section g) :
    pairing f (deriv g) = -pairing (deriv f) g := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (fun x _ => (hf.1.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hg.1.differentiable (by simp) x).hasDerivAt)
    ((deriv_sec hf).1.continuous.intervalIntegrable _ _) ((deriv_sec hg).1.continuous.intervalIntegrable _ _)
  simpa [pairing, (show f T = f 0 by simpa using hf.2 0), (show g T = g 0 by simpa using hg.2 0)] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407866.main) := by
  intro h
  obtain ⟨k, hk, H⟩ := h (by
    intro f g hf hg
    unfold P
    have h₁ := parts (deriv_sec hf) hg
    have h₂ := parts hf (deriv_sec hg)
    linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (k + 1)
  let f := fun x : ℝ => Real.cos ((n:ℝ) * x)
  have hf : Section f := by
    constructor
    · dsimp [f]; fun_prop
    · intro x
      simpa [f, mul_add] using Real.cos_periodic.nat_mul n ((n:ℝ) * x)
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => (n:ℝ) * y) n x := by simpa using (hasDerivAt_id x).const_mul (n:ℝ)
  have df : deriv f = fun x => -Real.sin ((n:ℝ)*x) * n := by
    funext x
    exact ((Real.hasDerivAt_cos _).comp x (d x)).deriv
  have dd (x : ℝ) : P f x = -((n:ℝ)^2) * f x := by
    unfold P
    rw [df]
    have e := ((((Real.hasDerivAt_sin _).comp x (d x)).neg).mul_const (n:ℝ)).deriv
    convert e using 1 <;> dsimp [f, Function.comp_def] <;> ring
  have hp : 0 < ∫ x in (0:ℝ)..T, f x ^ 2 := by
    apply intervalIntegral.integral_pos Real.two_pi_pos (hf.1.continuous.pow 2).continuousOn (fun x _ => sq_nonneg _)
    exact ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp [f]⟩
  have he : pairing (fun x => P f x + k * f x) f = (k - (n:ℝ)^2) * ∫ x in (0:ℝ)..T, f x ^ 2 := by
    unfold pairing
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    change (P f x + k * f x) * f x = _
    rw [dd]; ring
  have hh := H f hf
  rw [he] at hh
  have hn' : k - (n:ℝ)^2 < 0 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos hn' hp)
