import OMAStatements.S_mo_421688
import Mathlib
open Polynomial OMA.S_mo_421688
private theorem splitPower (z : ℂ) (n : ℤ) : z ^ n = z ^ n.toNat / z ^ (-n).toNat := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_421688.main := by
  intro m hm a _
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  letI : NeZero (m : ℚ) := ⟨by exact_mod_cast (show m ≠ 0 by omega)⟩
  have hmin : cyclotomic m ℚ = minpoly ℚ z := hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by omega))
  have hd (p : ℚ[X]) : cyclotomic m ℚ ∣ p ↔ aeval z p = 0 := by
    rw [hmin]
    constructor
    · rintro ⟨q, rfl⟩
      simp [minpoly.aeval]
    · exact minpoly.dvd ℚ z
  have he (b : Fin m → ℤ) : aeval z (P b) = ∏ k : Fin m, (1 + z ^ (k : ℕ)) ^ (b k).toNat := by simp [P]
  change (∏ k : Fin m, (1 + z ^ (k : ℕ)) ^ a k) = 1 ↔ _
  simp_rw [splitPower]
  rw [Finset.prod_div_distrib, hd, hd, map_sub, sub_eq_zero, he, he]
  simp only [Pi.neg_apply]
  generalize (∏ k : Fin m, (1 + z ^ (k : ℕ)) ^ (a k).toNat) = x
  generalize (∏ k : Fin m, (1 + z ^ (k : ℕ)) ^ (-(a k)).toNat) = y
  by_cases h : y = 0
  · simp [h]
  · simp [div_eq_one_iff_eq h, h]
