import OMAStatements.S_mo_88524
import Mathlib

open Polynomial in
theorem OMA.geom_72 (p : ℤ) (n : ℕ) :
    (1 - C p * X) * (∑ i ∈ Finset.range n, C (p ^ i) * X ^ i) = 1 - C (p ^ n) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_succ, C_mul]
    ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_88524.main := by
  intro p d hp hd
  have hS : (1 - C (p : ℤ) * X) * (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) +
      C ((p : ℤ) ^ d) * X * X ^ (d - 1) = 1 := by
    rw [OMA.geom_72]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨hS, ?_⟩
  intro U V h
  -- U agrees with the geometric sum modulo p^d
  have hU : U.coeff (d - 1) ≠ 0 := by
    intro h0
    let f := Int.castRingHom (ZMod (p ^ d))
    have hpd : f ((p : ℤ) ^ d) = 0 := by
      simp only [f, map_pow, eq_intCast, Int.cast_natCast]
      rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    have k1 := congrArg (Polynomial.map f) h
    have k2 := congrArg (Polynomial.map f) hS
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_sum, hpd, C_0,
      zero_mul, add_zero] at k1 k2
    change (1 - C (f p) * X) * U.map f = 1 at k1
    change (1 - C (f p) * X) * (∑ i ∈ Finset.range d, C (f ((p : ℤ) ^ i)) * X ^ i) = 1 at k2
    set A := (1 : (ZMod (p ^ d))[X]) - C (f p) * X
    set S := ∑ i ∈ Finset.range d, C (f ((p : ℤ) ^ i)) * X ^ i
    have hUS : U.map f = S := by
      calc U.map f
          = U.map f * (A * S) := by rw [k2, mul_one]
        _ = (A * U.map f) * S := by ring
        _ = S := by rw [k1, one_mul]
    have c1 := congrArg (fun P => coeff P (d - 1)) hUS
    simp only [coeff_map, h0, map_zero, S, finsetSum_coeff, coeff_C_mul_X_pow] at c1
    rw [Finset.sum_eq_single (d - 1)] at c1
    · simp only [if_true] at c1
      have : ((p ^ (d - 1) : ℕ) : ZMod (p ^ d)) = 0 := by
        rw [c1]; simp [f]
      rw [ZMod.natCast_eq_zero_iff] at this
      have hlt : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right hp (by omega)
      have hpos : 0 < p ^ (d - 1) := by positivity
      exact absurd (Nat.le_of_dvd hpos this) (by omega)
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hm
      simp at hm
      omega
  have hU0 : U ≠ 0 := by
    intro h0; apply hU; simp [h0]
  have hUd : d - 1 ≤ U.natDegree := le_natDegree_of_ne_zero hU
  refine ⟨hUd, ?_⟩
  have e : U - C (p : ℤ) * (X * U) + C ((p : ℤ) ^ d) * (X * V) = 1 := by
    rw [← h]; ring
  have c := congrArg (fun P => coeff P (U.natDegree + 1)) e
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_one] at c
  rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < U.natDegree + 1)] at c
  simp only [Nat.add_one_ne_zero, if_false] at c
  have hl : U.coeff U.natDegree ≠ 0 := by
    rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hU0
  have hV : V.coeff U.natDegree ≠ 0 := by
    intro hv
    rw [hv, mul_zero, add_zero, zero_sub, neg_eq_zero, mul_eq_zero] at c
    rcases c with c | c
    · have : (p : ℤ) = 0 := c
      omega
    · exact hl c
  exact hUd.trans (le_natDegree_of_ne_zero hV)
