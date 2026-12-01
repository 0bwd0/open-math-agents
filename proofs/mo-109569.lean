import OMAStatements.S_mo_109569
import Mathlib
open Matrix Polynomial OMA.S_mo_109569

theorem OMA.solution : type_of% @OMA.S_mo_109569.main := by
  intro n hn A x hin hmono
  let M : Matrix (Fin n) (Fin n) ℝ[X] := fun i j => C (A i j) + if i = j then X else 0
  let b := A *ᵥ x
  refine ⟨∑ i, C (x i) * (∑ j, M.adjugate i j * C (b j)), M.det, ?_⟩
  intro k hk
  have hm : (evalRingHom k).mapMatrix M = shift A k := by
    ext i j
    change eval k (C (A i j) + (if i = j then X else 0)) = A i j + k * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hd := (evalRingHom k).map_det M
  rw [hm] at hd
  change eval k M.det = _ at hd
  have ha := (evalRingHom k).map_adjugate M
  rw [hm] at ha
  have he (i j : Fin n) : eval k (M.adjugate i j) = (shift A k).adjugate i j := congrFun (congrFun ha i) j
  refine ⟨hd, hd ▸ hin k hk, ?_⟩
  rw [hd, value, Matrix.inv_def]
  simp only [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv, smul_eq_mul, ← Matrix.mulVec_mulVec, Polynomial.eval_finsetSum, eval_mul, eval_C, he]
  simp [Matrix.mulVec, dotProduct, b, div_eq_inv_mul]
