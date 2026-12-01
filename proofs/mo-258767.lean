import OMAStatements.S_mo_258767
import Mathlib

open OMA.S_mo_258767 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258767.main) := by
  intro h
  let g : MvPolynomial (Fin 2) ℂ := X 1 + X 0 ^ 2
  let v : E 2 := EuclideanSpace.single 0 1
  have hv (z : ℂ) : value g (z • v) = z ^ 2 := by
    simp [value, g, v, WithLp.ofLp_smul]
  have h1 := isHomogeneous_X ℂ (1 : Fin 2)
  have h2 := (isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have ho : HasOrder g 1 := by
    constructor
    · simp [g, homogeneousComponent_of_mem h1, homogeneousComponent_of_mem h2]
    · intro j hj
      change homogeneousComponent j (X 1 + X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) = 0
      rw [map_add, homogeneousComponent_of_mem h1, homogeneousComponent_of_mem h2]
      simp [show j ≠ 1 by omega, show j ≠ 1 * 2 by omega]
  have par := h 2 (by decide) (OpenPartialHomeomorph.refl _) g 1 v 1 2 ho (by simp [v]) (by norm_num) rfl (by simp) (by simpa using hv 0) (by
    intro z hz hn
    simpa [hv] using pow_ne_zero 2 hn) (by
    refine ⟨fun t => 2 * t, by fun_prop, ?_, ?_⟩
    · intro t
      simp [hv, circleMap_zero, Complex.norm_exp_ofReal_mul_I, norm_pow]
      rw [show (2 : ℂ) * t * Complex.I = (2 : ℕ) * ((t : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
    · intro t
      push_cast
      ring)
  norm_num [Int.ModEq] at par
