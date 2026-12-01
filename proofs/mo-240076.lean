import OMAStatements.S_mo_240076
import Mathlib

open Polynomial OMA.S_mo_240076

theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  intro k
  let m : ℤ := 4*(k : ℤ)+2
  refine ⟨⟨1,0,0,0,m⟩, ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have hmon : (X^4 + C m).Monic := monic_X_pow_add_C m (by decide : 4 ≠ 0)
    have hdeg : (X^4 + C m).degree = 4 := by rw [degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_add_C]; rfl
    apply irreducible_of_eisenstein_criterion (P := P)
    · exact (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).2 (by norm_num)
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro n hn
      rw [hdeg] at hn
      have hne : n ≠ 4 := by intro he; subst n; norm_num at hn
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, if_neg hne, zero_add, coeff_C]
      split <;> simp [m] <;> omega
    · rw [hdeg]; decide
    · rw [show P^2 = Ideal.span {(2:ℤ)^2} from Ideal.span_singleton_pow _ _, Ideal.mem_span_singleton]
      simp [coeff_add, coeff_X_pow, m] <;> omega
    · exact hmon.isPrimitive
  · simp [Quartic.I, m]; ring
  · simp [Quartic.J]
