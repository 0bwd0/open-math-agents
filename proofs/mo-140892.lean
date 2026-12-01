import OMAStatements.S_mo_140892
import Mathlib
open Polynomial OMA.S_mo_140892
theorem OMA.solution : type_of% @OMA.S_mo_140892.main := by
  intro K _ s m hm ho f n
  classical
  let A := rightMat s f
  let e : Equiv.Perm (Fin m) := Equiv.addRight 1
  let B := A.submatrix e e
  let D : Fin m → K[X] := fun i => if i.val + 1 = m then X else 1
  let h := Polynomial.mapRingHom s.toRingHom
  have he (i : Fin m) : (e i).val = (i.val + 1) % m := by simp [e, Fin.val_add, Nat.add_mod_mod]
  have hs (i : Fin m) : s ^ (e i).val = s ^ (i.val+1) := by
    rw [he]; simpa only [ho] using pow_mod_orderOf s (i.val + 1)
  have ht (i : Fin m) : (e i).val = if i.val + 1 = m then 0 else i.val + 1 := by
    rw [he]; split_ifs with hi
    · simp [hi]
    · apply Nat.mod_eq_of_lt; omega
  have eqn : Matrix.diagonal D * B = (h.mapMatrix A) * Matrix.diagonal D := by
    ext i j : 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have sub : e j - e i = j - i := by simp [e]
    change D i * ((f (e j - e i)).map ((s ^ (e i).val).toRingHom) * (if e j < e i then X else 1)) = (((f (j-i)).map ((s ^ i.val).toRingHom) * (if j < i then X else 1)).map s.toRingHom) * D j
    rw [sub, hs, Polynomial.map_mul, Polynomial.map_map, pow_succ']
    simp only [D, Fin.lt_def, ht]
    split_ifs <;> simp only [Polynomial.map_X, Polynomial.map_one, one_mul, mul_one] <;> first | ac_rfl | omega
  have hd : (Matrix.diagonal D).det ≠ 0 := by
    simp only [Matrix.det_diagonal, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, D]
    intro i; split_ifs <;> simp
  have hb : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hh := congrArg Matrix.det eqn
  rw [Matrix.det_mul, Matrix.det_mul, hb, mul_comm _ (Matrix.diagonal D).det] at hh
  have hf := mul_left_cancel₀ hd hh
  rw [← RingHom.map_det] at hf
  simpa [h, Polynomial.coeff_map] using (congrArg (fun p : K[X] => p.coeff n) hf.symm)
