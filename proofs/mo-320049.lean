import OMAStatements.S_mo_320049
import Mathlib

open OMA.S_mo_320049

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro A _ t ht hu
  have cancel (a b : A) (h : 2*a = 2*b) : a = b := hu.mul_left_cancel h
  constructor
  · intro h
    constructor
    · intro e x he
      apply cancel
      have H := h e x
      rw [he] at H
      linear_combination (norm := noncomm_ring) -H
    · intro a b ha hb
      apply cancel
      have H := h a b
      rw [ha, hb] at H
      linear_combination (norm := noncomm_ring) H
  · rintro ⟨hc, ha⟩ x y
    have E (z : A) : t (z + t z) = z + t z := by rw [map_add, ht z, add_comm]
    have O (z : A) : t (z - t z) = -(z - t z) := by rw [map_sub, ht z, neg_sub]
    have h₁ := hc (x + t x) y (E x)
    have h₂ := hc (y + t y) (x - t x) (E y)
    have h₃ := ha (x - t x) (y - t y) (O x) (O y)
    apply cancel
    linear_combination (norm := noncomm_ring) -2*h₁ + h₂ + h₃
