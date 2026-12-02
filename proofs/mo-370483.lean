import OMAStatements.S_mo_370483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let f : ℤ × ℤ →+* Matrix (Fin 2) (Fin 2) ℤ :=
    (Matrix.diagonalRingHom (Fin 2) ℤ).comp (RingHom.pi ![RingHom.fst ℤ ℤ, RingHom.snd ℤ ℤ])
  refine ⟨RingCat.of (Matrix (Fin 2) (Fin 2) ℤ), f, ?_⟩
  rintro ⟨B, C, e, he⟩
  let q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![0, 0]]
  have hp : e (f (1, 0)) = (1, 0) := by
    rw [he]; simp
  have hcomm : f (1, 0) * q = q * f (1, 0) := by
    apply e.injective
    rw [map_mul, map_mul, hp]
    ext <;> simp
  have h1 : f (1, 0) * q = q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, q]
  have h2 : q * f (1, 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, q]
  rw [h1, h2] at hcomm
  have := congrFun (congrFun hcomm 0) 1
  simp [q] at this
