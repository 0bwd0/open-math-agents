import OMAStatements.S_mo_376639
import Mathlib

namespace OMA.S_mo_376639

open Polynomial

theorem solution_aux : type_of% @OMA.S_mo_376639.main := by
  have hZ : cartanE6.charpoly =
      (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
    let t : ℤ[X] := X - 2
    have hM_eq : cartanE6.charmatrix =
        !![t, 1, 0, 0, 0, 0;
           1, t, 1, 0, 0, 0;
           0, 1, t, 1, 0, 1;
           0, 0, 1, t, 1, 0;
           0, 0, 0, 1, t, 0;
           0, 0, 1, 0, 0, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.charmatrix, cartanE6, Matrix.scalar_apply, t] <;> ring
    let M4 : Matrix (Fin 4) (Fin 4) ℤ[X] :=
      !![t, 1, 0, 1;
         1, t, 1, 0;
         0, 1, t, 0;
         1, 0, 0, t]
    have hdetM4 : M4.det = t ^ 4 - 3 * t ^ 2 + 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have h0 : M4.submatrix Fin.succ (Fin.succAbove 0) =
          !![t, 1, 0; 1, t, 0; 0, 0, t] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have h1 : M4.submatrix Fin.succ (Fin.succAbove 1) =
          !![1, 1, 0; 0, t, 0; 1, 0, t] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have h3 : M4.submatrix Fin.succ (Fin.succAbove 3) =
          !![1, t, 1; 0, 1, t; 1, 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h0, h1, h3]
      simp [M4, Matrix.det_fin_three]
      ring
    let M5a : Matrix (Fin 5) (Fin 5) ℤ[X] :=
      !![t, 1, 0, 0, 0;
         1, t, 1, 0, 1;
         0, 1, t, 1, 0;
         0, 0, 1, t, 0;
         0, 1, 0, 0, t]
    let M5b : Matrix (Fin 5) (Fin 5) ℤ[X] :=
      !![1, 1, 0, 0, 0;
         0, t, 1, 0, 1;
         0, 1, t, 1, 0;
         0, 0, 1, t, 0;
         0, 1, 0, 0, t]
    have hdetM5b : M5b.det = M4.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
      have hsub : M5b.submatrix (Fin.succAbove 0) Fin.succ = M4 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hsub]
      simp [M5b]
    let M4b : Matrix (Fin 4) (Fin 4) ℤ[X] :=
      !![1, 1, 0, 1;
         0, t, 1, 0;
         0, 1, t, 0;
         0, 0, 0, t]
    have hdetM4b : M4b.det = t * (t ^ 2 - 1) := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
      have hsub : M4b.submatrix (Fin.succAbove 0) Fin.succ =
          !![t, 1, 0; 1, t, 0; 0, 0, t] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hsub]
      simp [M4b, Matrix.det_fin_three]
      ring
    have hdetM5a : M5a.det = t * M4.det - M4b.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
      have h0 : M5a.submatrix Fin.succ (Fin.succAbove 0) = M4 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have h1 : M5a.submatrix Fin.succ (Fin.succAbove 1) = M4b := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h0, h1]
      simp [M5a]
      ring
    rw [Matrix.charpoly, hM_eq, Matrix.det_succ_row_zero, Fin.sum_univ_six]
    have h0 : (!![t, 1, 0, 0, 0, 0;
                  1, t, 1, 0, 0, 0;
                  0, 1, t, 1, 0, 1;
                  0, 0, 1, t, 1, 0;
                  0, 0, 0, 1, t, 0;
                  0, 0, 1, 0, 0, t] : Matrix (Fin 6) (Fin 6) ℤ[X]).submatrix
        Fin.succ (Fin.succAbove 0) = M5a := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h1 : (!![t, 1, 0, 0, 0, 0;
                  1, t, 1, 0, 0, 0;
                  0, 1, t, 1, 0, 1;
                  0, 0, 1, t, 1, 0;
                  0, 0, 0, 1, t, 0;
                  0, 0, 1, 0, 0, t] : Matrix (Fin 6) (Fin 6) ℤ[X]).submatrix
        Fin.succ (Fin.succAbove 1) = M5b := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h0, h1, hdetM5a, hdetM5b, hdetM4, hdetM4b]
    simp [t]
    ring
  refine ⟨hZ, ?_⟩
  rw [← Matrix.charpoly_map, hZ]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, eq_intCast]
  have h1 : (X - C (2 - √(2 + √3))) * (X - C (2 + √(2 + √3))) =
      X ^ 2 - C 4 * X + C (2 - √3) := by
    have hsq : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
    have hprod : (2 - √(2 + √3)) * (2 + √(2 + √3)) = 2 - √3 := by nlinarith
    have hsum : (2 - √(2 + √3)) + (2 + √(2 + √3)) = 4 := by ring
    calc (X - C (2 - √(2 + √3))) * (X - C (2 + √(2 + √3)))
        = X ^ 2 - C ((2 - √(2 + √3)) + (2 + √(2 + √3))) * X +
            C ((2 - √(2 + √3)) * (2 + √(2 + √3))) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 2 - C 4 * X + C (2 - √3) := by rw [hsum, hprod]
  have h2 : (X - C (2 - √(2 - √3))) * (X - C (2 + √(2 - √3))) =
      X ^ 2 - C 4 * X + C (2 + √3) := by
    have h3 : (0 : ℝ) ≤ 2 - √3 := by
      have : √3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hsq : √(2 - √3) ^ 2 = 2 - √3 := Real.sq_sqrt h3
    have hprod : (2 - √(2 - √3)) * (2 + √(2 - √3)) = 2 + √3 := by nlinarith
    have hsum : (2 - √(2 - √3)) + (2 + √(2 - √3)) = 4 := by ring
    calc (X - C (2 - √(2 - √3))) * (X - C (2 + √(2 - √3)))
        = X ^ 2 - C ((2 - √(2 - √3)) + (2 + √(2 - √3))) * X +
            C ((2 - √(2 - √3)) * (2 + √(2 - √3))) := by
          simp only [map_add, map_mul]; ring
      _ = X ^ 2 - C 4 * X + C (2 + √3) := by rw [hsum, hprod]
  have h3 : (X ^ 2 - C 4 * X + C (2 - √3)) * (X ^ 2 - C 4 * X + C (2 + √3)) =
      X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 := by
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hprod : (2 - √3) * (2 + √3) = 1 := by nlinarith
    have hsum : (2 - √3) + (2 + √3) = 4 := by ring
    have heq : (X ^ 2 - C 4 * X + C (2 - √3)) * (X ^ 2 - C 4 * X + C (2 + √3)) =
        (X ^ 2 - C 4 * X) ^ 2 + C ((2 - √3) + (2 + √3)) * (X ^ 2 - C 4 * X) +
          C ((2 - √3) * (2 + √3)) := by
      simp only [map_add, map_mul]; ring
    rw [heq, hsum, hprod]
    simp only [map_ofNat, map_one]
    ring
  have hreord : (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
      (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) =
      ((X - C (2 - √(2 + √3))) * (X - C (2 + √(2 + √3)))) *
      ((X - C (2 - √(2 - √3))) * (X - C (2 + √(2 - √3)))) := by ring
  have hgoal : (X - C (1 : ℝ)) * (X - C 3) *
      (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
      (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) =
      (X - C 1) * (X - C 3) *
        ((X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3)))) := by ring
  rw [hgoal, hreord, h1, h2, h3]
  simp only [map_one, map_ofNat]

end OMA.S_mo_376639

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := OMA.S_mo_376639.solution_aux
