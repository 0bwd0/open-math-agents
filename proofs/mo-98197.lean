import OMAStatements.S_mo_98197
import Mathlib

open Matrix Unitary OMA.S_mo_98197

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hs hdet
  have hh : S.IsHermitian := by
    change Sᴴ = S
    ext i j
    simpa using hs.apply i j
  have hq : q0 S = 2 * (S ^ 2).trace - S.trace ^ 2 := by
    simp only [q0, trace_fin_three, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hs.apply 0 1, hs.apply 1 2, hs.apply 0 2]
    ring
  let r := hh.eigenvalues
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal r
  let U := hh.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ U
  have he : S = e D := hh.spectral_theorem
  have hetrace (A : Matrix (Fin 3) (Fin 3) ℝ) : (e A).trace = A.trace := by
    dsimp only [e]
    rw [conjStarAlgAut_apply, trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]
  have ht : S.trace = D.trace := by rw [he, hetrace]
  have hsquare : (S ^ 2).trace = (D ^ 2).trace := by rw [he, ← map_pow, hetrace]
  rw [hq, ht, hsquare]
  simp only [D, diagonal_pow, trace_diagonal, Pi.pow_apply, Fin.sum_univ_three]
  rw [hh.det_eq_prod_eigenvalues, Fin.prod_univ_three] at hdet
  change r 0 * r 1 * r 2 = 0 at hdet
  rcases mul_eq_zero.1 hdet with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h]
      nlinarith [sq_nonneg (r 1 - r 2)]
    · rw [h]
      nlinarith [sq_nonneg (r 0 - r 2)]
  · rw [h]
    nlinarith [sq_nonneg (r 0 - r 1)]
