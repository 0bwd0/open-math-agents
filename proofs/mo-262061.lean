import OMAStatements.S_mo_262061
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro p hp n hn A hA d hd hv
  choose v c he hc hs using hv
  let w (i : Fin n) := (c i)⁻¹ • v i
  have hw (i : Fin n) : A.mulVec (w i) = d i • w i := by
    dsimp [w]
    rw [Matrix.mulVec_smul, he, smul_comm]
  have hunit (i : Fin n) : dotProduct (w i) (w i) = 1 := by
    simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, hs]
    field_simp [hc i]
  have horth (i j : Fin n) (h : i ≠ j) : dotProduct (w i) (w j) = 0 := by
    have heq := Matrix.dotProduct_mulVec (w i) A (w j)
    have hrow : Matrix.vecMul (w i) A = A.mulVec (w i) := by
      rw [← Matrix.mulVec_transpose, hA]
    rw [hrow, hw j, hw i] at heq
    have heq' : d j * dotProduct (w i) (w j) = d i * dotProduct (w i) (w j) :=
      (dotProduct_smul (d j) (w i) (w j)).symm.trans
        (heq.trans (smul_dotProduct (d i) (w i) (w j)))
    by_contra hne
    exact h (hd (mul_right_cancel₀ hne heq').symm)
  let U : Matrix (Fin n) (Fin n) ℚ_[p] := Matrix.of fun k i => w i k
  have hleft : U.transpose * U = 1 := by
    ext i j
    change dotProduct (w i) (w j) = (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j
    by_cases hij : i = j
    · subst j
      simpa using hunit i
    · simpa [Matrix.one_apply, hij] using horth i j hij
  have hright : U * U.transpose = 1 := mul_eq_one_comm.mp hleft
  refine ⟨U, hleft, hright, ?_⟩
  have hinter : A * U = U * diagonal d := by
    ext k i
    rw [Matrix.mul_diagonal]
    change A.mulVec (w i) k = w i k * d i
    rw [hw, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← hinter, Matrix.mul_assoc, hright, mul_one]
