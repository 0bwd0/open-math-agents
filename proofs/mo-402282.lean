import OMAStatements.S_mo_402282
import Mathlib

namespace OMA.S_mo_402282

private lemma rat_pow_four_add_eq_one {u v : ℚ} (h : u ^ 4 + v ^ 4 = 1) :
    u = 0 ∨ v = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hu, hv⟩ := hne
  let a : ℕ := u.num.natAbs * v.den
  let b : ℕ := v.num.natAbs * u.den
  let c : ℕ := u.den * v.den
  have ha : a ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu)) v.den_nz
  have hb : b ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hv)) u.den_nz
  have hc : c ≠ 0 := mul_ne_zero u.den_nz v.den_nz
  have heq_q : ((a : ℚ) ^ 4 + (b : ℚ) ^ 4) = (c : ℚ) ^ 4 := by
    have huq : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
    have hvq : (v.num : ℚ) = v * v.den := (Rat.mul_den_eq_num v).symm
    have hna : ((u.num.natAbs : ℚ)) ^ 4 = (u.num : ℚ) ^ 4 := by
      have hsq : ((u.num.natAbs : ℤ) : ℚ) ^ 2 = (u.num : ℚ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq u.num
      calc ((u.num.natAbs : ℚ)) ^ 4 = (((u.num.natAbs : ℤ) : ℚ) ^ 2) ^ 2 := by norm_cast; ring
        _ = ((u.num : ℚ) ^ 2) ^ 2 := by rw [hsq]
        _ = (u.num : ℚ) ^ 4 := by ring
    have hnb : ((v.num.natAbs : ℚ)) ^ 4 = (v.num : ℚ) ^ 4 := by
      have hsq : ((v.num.natAbs : ℤ) : ℚ) ^ 2 = (v.num : ℚ) ^ 2 := by
        exact_mod_cast Int.natAbs_sq v.num
      calc ((v.num.natAbs : ℚ)) ^ 4 = (((v.num.natAbs : ℤ) : ℚ) ^ 2) ^ 2 := by norm_cast; ring
        _ = ((v.num : ℚ) ^ 2) ^ 2 := by rw [hsq]
        _ = (v.num : ℚ) ^ 4 := by ring
    dsimp only [a, b, c]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, hna, hnb, huq, hvq]
    linear_combination (u.den : ℚ) ^ 4 * (v.den : ℚ) ^ 4 * h
  have heq : a ^ 4 + b ^ 4 = c ^ 4 := by exact_mod_cast heq_q
  exact fermatLastTheoremFour a b c ha hb hc heq

private lemma rat_pow_even_eq_one {n : ℕ} (hn : 0 < n) (heven : Even n) {x : ℚ}
    (hx : x ^ n = 1) : x = 1 ∨ x = -1 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : k ≠ 0 := by omega
  have hx2 : (x ^ 2) ^ k = 1 := by rw [← pow_mul, mul_comm, ← two_mul]; exact hx
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_eq : x ^ 2 = 1 := by
    rcases lt_trichotomy (x ^ 2) 1 with hlt | heq | hgt
    · have : (x ^ 2) ^ k < 1 ^ k := pow_lt_pow_left₀ hlt hx2_nonneg hk
      rw [one_pow] at this; linarith
    · exact heq
    · have : 1 ^ k < (x ^ 2) ^ k := pow_lt_pow_left₀ hgt zero_le_one hk
      rw [one_pow] at this; linarith
  exact sq_eq_one_iff.mp hx2_eq

private lemma w_main :
    ∀ n : ℕ, 0 < n → 4 ∣ n → ∀ x y : ℚ,
      x ^ n + y ^ n = 1 ↔ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have heven : Even (4 * k) := ⟨2 * k, by ring⟩
  constructor
  · intro hxy
    have h4eq : (x ^ k) ^ 4 + (y ^ k) ^ 4 = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm k 4]; exact hxy
    rcases rat_pow_four_add_eq_one h4eq with hxk | hyk
    · have hx0 : x = 0 := pow_eq_zero hxk
      rw [hx0, zero_pow (by omega), zero_add] at hxy
      exact Or.inl ⟨hx0, rat_pow_even_eq_one hn heven hxy⟩
    · have hy0 : y = 0 := pow_eq_zero hyk
      rw [hy0, zero_pow (by omega), add_zero] at hxy
      exact Or.inr ⟨hy0, rat_pow_even_eq_one hn heven hxy⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · rw [zero_pow (by omega), one_pow, zero_add]
    · rw [zero_pow (by omega), heven.neg_one_pow, zero_add]
    · rw [zero_pow (by omega), one_pow, add_zero]
    · rw [zero_pow (by omega), heven.neg_one_pow, add_zero]

end OMA.S_mo_402282

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := OMA.S_mo_402282.w_main
