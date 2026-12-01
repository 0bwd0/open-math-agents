import OMAStatements.S_mo_386211
import Mathlib

open OMA.S_mo_386211
open scoped UpperHalfPlane MatrixGroups Topology

theorem OMA.solution : type_of% @OMA.S_mo_386211.main := by
  intro G σ hd hlocal h2 h4 g τ
  let D := UpperHalfPlane.denom g τ
  have hD : D ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  let c : ℂ := (g 1 0 : ℤ)
  let A (z : ℂ) := (Real.pi : ℂ) * Complex.I * c * z^2 / D
  have fpos (z : ℂ) : factor (-1) (1/2) g τ z = D⁻¹ * Complex.exp (A z) := by
    unfold factor A D c
    norm_num
    congr 2 <;> ring
  have fneg (z : ℂ) : factor 1 (-1/2) g τ z = D * Complex.exp (-A z) := by
    unfold factor A D c
    norm_num
    congr 2 <;> ring
  have ht : Filter.Tendsto (fun z : ℂ => z/D) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id.div_const D : ContinuousAt (fun z : ℂ => z / D) 0).tendsto
  have eq : (fun z : ℂ => σ (g • τ) (z/D)) = (fun z => D⁻¹ * Complex.exp (A z) * σ τ z) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 0) ?_ ?_ ?_
    · intro z _
      apply Differentiable.analyticAt
      exact (hd _).comp (differentiable_id.div_const D)
    · intro z _
      apply Differentiable.analyticAt
      dsimp only [A]
      fun_prop
    filter_upwards [hlocal τ, ht.eventually (hlocal (g • τ))] with z hz ht'
    have hw : w (z/D) = w z / D := by unfold w; ring
    have hs : (∑' n, term G (g • τ) (z/D) n) = ∑' n, term G τ z n := by
      apply tsum_congr
      intro n
      simp only [term, h4, hw, div_pow]
      change 2 * (D ^ degree n * _) * (_ / D ^ degree n) / _ = _
      field_simp [hD] <;> ring
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw2 : w z ^ 2 = -4 * (Real.pi : ℂ)^2 * z^2 := by
      simp only [w, mul_pow, Complex.I_sq]
      ring
    have hex : G 2 (g • τ) * w (z/D)^2 = G 2 τ * w z ^ 2 - A z := by
      rw [h2, hw]
      change (D^2 * G 2 τ + Complex.I * c * D / _) * (w z / D)^2 = _
      rw [div_pow, hw2]
      unfold A
      field_simp [hp,hD] <;> ring
    change σ (g • τ) (z/D) = D⁻¹ * Complex.exp (A z) * σ τ z
    rw [ht'.2, hz.2, hs, hex, hw]
    rw [show G 2 τ * w z ^ 2 - A z + ∑' n, term G τ z n = (G 2 τ * w z ^ 2 + ∑' n, term G τ z n) - A z by ring, Complex.exp_sub]
    field_simp [hD] <;> ring
  intro z
  dsimp only
  have he := congrFun eq z
  change σ (g • τ) (z/D) = D⁻¹ * Complex.exp (A z) * σ τ z at he
  rw [fpos, fneg, he, Complex.exp_neg]
  simp [mul_inv_rev, mul_comm]
