import OMAStatements.S_mo_387216
import Mathlib

open OMA.S_mo_387216

private theorem site (a b : Letter) : mat a * mat b = phase a b • mat (combine a b) := by
  ext i j
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [mat, phase, combine, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem kron_smul_smul {l m n p : Type}
    (r s : ℂ) (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    Matrix.kronecker (r • A) (s • B) = (r * s) • Matrix.kronecker A B := by
  ext ⟨i, k⟩ ⟨j, q⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  intro n
  induction n with
  | zero =>
    intro a b
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change (∑ _ : Fin 1, (1 : ℂ) * 1) = (∏ k, phase (a k) (b k)) • (1 : ℂ)
    simp
  | succ n ih =>
    intro a b
    change
      (Matrix.kronecker (mat (a 0)) (tensor (fun j => a j.succ)) *
        Matrix.kronecker (mat (b 0)) (tensor (fun j => b j.succ))) =
      (∏ j, phase (a j) (b j)) •
        Matrix.kronecker (mat (combine (a 0) (b 0)))
          (tensor (fun j => combine (a j.succ) (b j.succ)))
    calc
      _ = Matrix.kronecker
          (mat (a 0) * mat (b 0))
          (tensor (fun j => a j.succ) * tensor (fun j => b j.succ)) :=
        (Matrix.mul_kronecker_mul (mat (a 0)) (mat (b 0))
          (tensor (fun j => a j.succ)) (tensor (fun j => b j.succ))).symm
      _ = _ := by
        rw [site, ih]
        rw [kron_smul_smul]
        simp [Fin.prod_univ_succ]
