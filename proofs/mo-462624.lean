import OMAStatements.S_mo_462624
import Mathlib

open OMA.S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n hn a B
  let e (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0
  constructor
  · intro h
    constructor
    · intro i
      have H := h (1, 0, 0) (0, 0, e i)
      simpa [omega, act, e, mul_ite] using H
    · intro i j
      have H := h (0, 0, e i) (0, 0, e j)
      simp [omega, act, e, mul_ite, ite_mul] at H
      linarith
  · rintro ⟨ha,hB⟩ u v
    simp [omega, act, ha, add_mul, mul_add, Finset.sum_add_distrib]
    have E : (∑ i, (∑ j, B i j * u.2.2 j) * v.2.2 i) = ∑ i, u.2.2 i * ∑ j, B i j * v.2.2 j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hB j i]
      ring
    linarith
