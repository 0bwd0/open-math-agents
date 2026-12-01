import OMAStatements.S_mo_402560
import Mathlib

open OMA.S_mo_402560 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402560.main) := by
  intro h
  let J := RingHom.ker (Polynomial.evalRingHom (-1 : ℂ))
  have hJ : J ≠ ⊤ := by
    intro ht
    have h1 : (1 : Polynomial ℂ) ∈ J := ht.symm ▸ Submodule.mem_top
    change Polynomial.evalRingHom (-1 : ℂ) 1 = 0 at h1
    simpa using h1
  obtain ⟨f, hf, hp, hn, ha⟩ := h J hJ
  have hm : (X + C 1 : Polynomial ℂ) ∈ J := by
    change Polynomial.evalRingHom (-1 : ℂ) _ = 0
    simp
  have hode (x : ℝ) : deriv f x + f x = 0 := by
    have hv := ha _ hm x
    unfold act at hv
    rw [Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul]),
      Polynomial.sum_X_index (by simp), Polynomial.sum_C_index (by simp)] at hv
    simpa using hv
  let g : ℝ → ℂ := fun x => Real.exp x • f x
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    have hfx := (hf.differentiable (by simp) x).hasDerivAt
    have hd := (Real.hasDerivAt_exp x).smul hfx
    change HasDerivAt g (Real.exp x • deriv f x + Real.exp x • f x) x at hd
    rwa [← smul_add, hode, smul_zero] at hd
  have hc (x : ℝ) : g x = g 0 := is_const_of_deriv_eq_zero
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) x 0
  have hp0 : f (2 * Real.pi) = f 0 := by simpa using hp 0
  have hr : Real.exp (2 * Real.pi) • f 0 = f 0 := by
    simpa [g, hp0] using hc (2 * Real.pi)
  have hz : (Real.exp (2 * Real.pi) - 1) • f 0 = 0 := by
    rw [sub_smul, one_smul, hr, sub_self]
  have hne : Real.exp (2 * Real.pi) - 1 ≠ 0 := by
    have hpos : 0 < 2 * Real.pi := by positivity
    have he := Real.one_lt_exp_iff.mpr hpos
    linarith
  have hz0 := (smul_eq_zero.mp hz).resolve_left hne
  apply hn
  funext x
  have hx : Real.exp x • f x = 0 := by simpa [g, hz0] using hc x
  exact (smul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero x)
