import OMAStatements.S_mo_307106
import Mathlib
open OMA.S_mo_307106
open scoped ComplexConjugate
private theorem polygon {n : ℕ} (A B : Frame n) (i j : Fin n) (h : i ≠ j) : (∑ k, edge A B i j k) = 0 := by
  simpa [edge, U, inner_conj_symm, A.orthonormal.inner_eq_zero h] using B.sum_inner_mul_inner (A i) (A j)
private theorem minor {n : ℕ} (A B : Frame n) (i j k l : Fin n) : J A B i j k l = (edge A B i j k).im * (edge A B i j l).re - (edge A B i j k).re * (edge A B i j l).im := by
  simp [J, edge, Complex.mul_re, Complex.mul_im]
  ring
private theorem length_side {n : ℕ} (A B : Frame n) (i j k : Fin n) : side A B i j k = ‖edge A B i j k‖ := by
  have bound (t : Fin n) : ‖U A B t k‖ ≤ 1 := by
    simpa [U, A.norm_eq_one, B.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) (A t) (B k)
  simp [side, fs, Real.cos_arccos (by linarith [norm_nonneg (U A B i k)]) (bound i), Real.cos_arccos (by linarith [norm_nonneg (U A B j k)]) (bound j), edge, norm_mul]
theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  constructor
  · intro n A B i j h
    exact ⟨polygon A B i j h, minor A B i j⟩
  · intro A B i j h
    dsimp only
    simp only [length_side, minor]
    let x := edge A B i j 0
    let y := edge A B i j 1
    let z := edge A B i j 2
    have hz : x + y + z = 0 := by simpa [x,y,z,Fin.sum_univ_three] using polygon A B i j h
    change 4 * (x.im*y.re-x.re*y.im)^2 = (‖x‖+‖y‖+‖z‖)*(-‖x‖+‖y‖+‖z‖)*(‖x‖-‖y‖+‖z‖)*(‖x‖+‖y‖-‖z‖)
    have ez : z = -(x+y) := by linear_combination hz
    have her (a b c : ℝ) : (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) = 4*a^2*b^2-(c^2-a^2-b^2)^2 := by ring
    rw [her,ez,norm_neg]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
