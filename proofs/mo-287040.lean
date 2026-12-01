import OMAStatements.S_mo_287040
import Mathlib

open OMA.S_mo_287040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro h
  have hp : Nat.Prime 3 := by decide
  have hc := h 3 (by decide)
  have htwo : (3:ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  norm_num [htwo, hp.primeFactors, hp.factorization_self, localTerm, chi, Finset.erase_eq_of_notMem] at hc
  let s : Finset (ℤ × ℤ × ℤ) := {(1,0,2), (-1,0,2), (1,0,-2), (-1,0,-2)}
  have hsub : (↑s : Set (ℤ × ℤ × ℤ)) ⊆ sols 3 := by
    intro t ht
    simp [s] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num [sols]
  have hf : (sols 3).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hl := Set.ncard_le_ncard hsub hf
  have hs : s.card = 4 := by decide
  simp [hs] at hl
  omega
