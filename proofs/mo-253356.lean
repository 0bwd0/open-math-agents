import OMAStatements.S_mo_253356
import Mathlib
open OMA.S_mo_253356 Matrix Complex
private abbrev A : M := !![Complex.I, 0; 0, -Complex.I]
private abbrev B : M := !![0, 1; -1, 0]
private def conjM (u : Mˣ) (x : M) : M := (u : M) * x * (↑(u⁻¹) : M)
private lemma trconj (u : Mˣ) (x : M) : (conjM u x).trace = x.trace := by
  unfold conjM
  rw [Matrix.trace_mul_cycle]
  change (u.inv * u.val * x).trace = x.trace
  rw [u.inv_val, one_mul]
private lemma detconj (u : Mˣ) (x : M) : (conjM u x).det = x.det := by
  have h := congrArg Matrix.det u.val_inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  simp only [conjM, Matrix.det_mul]
  linear_combination x.det * h
private lemma linconj (u : Mˣ) (s t : ℂ) : conjM u (s • A + t • B) = s • conjM u A + t • conjM u B := by
  simp only [conjM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
private lemma pencil (s t : ℂ) : (s • A + t • B).det = s^2+t^2 := by
  simp [Matrix.det_fin_two, A, B, smul_eq_mul]
  linear_combination -s^2 * Complex.I_mul_I

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  intro R hR h
  have ha : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hb : B.det = 1 := by simp [B, Matrix.det_fin_two]
  have ta : A.trace = 0 := by simp [A, Matrix.trace_fin_two]
  have tb : B.trace = 0 := by simp [B, Matrix.trace_fin_two]
  have tab : (A*B).trace = 0 := by simp [A,B,Matrix.trace_fin_two]
  obtain ⟨u, hx, hy⟩ := h A B ha hb (ta ▸ R.zero_mem) (tb ▸ R.zero_mem) (tab ▸ R.zero_mem)
  let X := conjM u A
  let Y := conjM u B
  obtain ⟨a, ha' : (a : ℂ) = X 0 0⟩ := hR (hx 0 0)
  obtain ⟨b, hb' : (b : ℂ) = X 0 1⟩ := hR (hx 0 1)
  obtain ⟨c, hc' : (c : ℂ) = Y 0 0⟩ := hR (hy 0 0)
  obtain ⟨d, hd' : (d : ℂ) = Y 0 1⟩ := hR (hy 0 1)
  have tx : X 0 0 + X 1 1 = 0 := (Matrix.trace_fin_two X).symm.trans ((trconj u A).trans ta)
  have ty : Y 0 0 + Y 1 1 = 0 := (Matrix.trace_fin_two Y).symm.trans ((trconj u B).trans tb)
  have ex : X 1 1 = -(a : ℂ) := by linear_combination tx + ha'
  have ey : Y 1 1 = -(c : ℂ) := by linear_combination ty + hc'
  have form (s t : ℂ) : (s • X + t • Y).det = s^2 + t^2 := by
    rw [← pencil, ← detconj u (s • A + t • B), linconj]
  have eqn := form (d : ℂ) (-(b : ℂ))
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul, ← ha', ← hb', ← hc', ← hd', ex, ey] at eqn
  have hz : (d : ℂ) * b + -(b : ℂ) * d = 0 := by ring
  rw [hz,zero_mul,sub_zero] at eqn
  have er : (d*a + -b*c)*(d*(-a) + -b*(-c)) = d^2+(-b)^2 := by exact_mod_cast eqn
  have bz : b = 0 := by nlinarith [sq_nonneg (d*a-b*c), sq_nonneg d, sq_nonneg b]
  have dx := detconj u A
  change X.det = A.det at dx
  rw [ha, Matrix.det_fin_two, ← hb', bz, Complex.ofReal_zero, zero_mul, sub_zero, ← ha', ex] at dx
  have bad : a * -a = 1 := by exact_mod_cast dx
  nlinarith [sq_nonneg a]
