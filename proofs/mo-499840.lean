import OMAStatements.S_mo_499840
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_499840.main := by
  constructor
  · rintro ⟨P, Q, hPQ, hset⟩
    have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
    have h1 : (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) ∈
        {N | ∃ a b c : ℝ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]} :=
      ⟨1, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    have h2 : (!![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) ∈
        {N | ∃ a b c : ℝ, N = !![0, a, b, c; 0, 0, 0, b; 0, 0, 0, a; 0, 0, 0, 0]} :=
      ⟨0, 1, 0, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    rw [← hset] at h1 h2
    obtain ⟨a1, b1, c1, e1⟩ := h1
    obtain ⟨a2, b2, c2, e2⟩ := h2
    set X1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    set Y1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
    set M1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, a1, b1, c1; 0, 0, 0, a1; 0, 0, 0, b1; 0, 0, 0, 0]
    set M2 : Matrix (Fin 4) (Fin 4) ℝ := !![0, a2, b2, c2; 0, 0, 0, a2; 0, 0, 0, b2; 0, 0, 0, 0]
    have k1 : Q * X1 * P = M1 := by
      rw [e1]; simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
    have k2 : Q * Y1 * P = M2 := by
      rw [e2]; simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
    have sq : ∀ Z : Matrix (Fin 4) (Fin 4) ℝ, (Q * Z * P) * (Q * Z * P) = Q * (Z * Z) * P := by
      intro Z
      calc (Q * Z * P) * (Q * Z * P) = Q * Z * (P * Q) * Z * P := by
            simp only [Matrix.mul_assoc]
        _ = Q * (Z * Z) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have XX : X1 * X1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X1, Matrix.mul_apply, Fin.sum_univ_four]
    have YY : Y1 * Y1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y1, Matrix.mul_apply, Fin.sum_univ_four]
    have M1sq : M1 * M1 = 0 := by rw [← k1, sq, XX]; simp
    have M2sq : M2 * M2 = 0 := by rw [← k2, sq, YY]; simp
    have ea1 : a1 * a1 + b1 * b1 = 0 := by
      have := congrFun (congrFun M1sq 0) 3
      simpa [M1, Matrix.mul_apply, Fin.sum_univ_four] using this
    have ea2 : a2 * a2 + b2 * b2 = 0 := by
      have := congrFun (congrFun M2sq 0) 3
      simpa [M2, Matrix.mul_apply, Fin.sum_univ_four] using this
    have ha1 : a1 = 0 := by nlinarith
    have hb1 : b1 = 0 := by nlinarith
    have M12 : M1 * M2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M1, M2, ha1, hb1, Matrix.mul_apply, Fin.sum_univ_four]
    have prod : (Q * X1 * P) * (Q * Y1 * P) = Q * (X1 * Y1) * P := by
      calc (Q * X1 * P) * (Q * Y1 * P) = Q * X1 * (P * Q) * Y1 * P := by
            simp only [Matrix.mul_assoc]
        _ = Q * (X1 * Y1) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [k1, k2, M12] at prod
    have : X1 * Y1 = P * (Q * (X1 * Y1) * P) * Q := by
      simp only [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
    rw [← prod] at this
    have := congrFun (congrFun this 0) 3
    simp [X1, Y1, Matrix.mul_apply, Fin.sum_univ_four] at this
  · refine ⟨!![1, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1/2, -Complex.I/2, 0; 0, 0, 0, 1],
      !![1, 0, 0, 0; 0, 1/2, 1, 0; 0, -Complex.I/2, Complex.I, 0; 0, 0, 0, 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf
    · ext N
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, c, rfl⟩
        refine ⟨(a - Complex.I * b)/2, a + Complex.I * b, c, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf
      · rintro ⟨a, b, c, rfl⟩
        refine ⟨a + b/2, Complex.I * (2 * a - b)/2, c, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

