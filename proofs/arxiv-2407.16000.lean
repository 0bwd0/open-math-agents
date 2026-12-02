import OMAStatements.S_arxiv_2407_16000
import Mathlib

open Polynomial in
theorem OMA.key_2407 {R : Type} [CommRing R] (a : R) (d : ℕ) (ha : a ^ d = 0) :
    OMA.S_arxiv_2407_16000.geometricFactor a d * (X + C a) = X ^ d := by
  unfold OMA.S_arxiv_2407_16000.geometricFactor
  have h := geom_sum₂_mul (X : Polynomial R) (C (-a)) d
  rw [sub_eq_add_neg, ← C_neg, neg_neg] at h
  rw [h, ← C_pow, neg_pow, ha, mul_zero, C_0, sub_zero]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16000.main := by
  intro R _ _ a d hd ha
  have hk := OMA.key_2407 a d ha
  have hm : (X ^ d : Polynomial R).Monic := monic_X_pow d
  have hL : (X + C a : Polynomial R).Monic := monic_X_add_C a
  have notunit : ¬ IsUnit (X + C a : Polynomial R) := by
    intro hu
    rw [isUnit_iff_coeff_isUnit_isNilpotent] at hu
    have := hu.2 1 one_ne_zero
    simp at this
    exact not_isNilpotent_one this
  intro q L Q
  have mem : ∀ p : Polynomial R, q p = 0 ↔ X ^ d ∣ p := by
    intro p
    show Ideal.Quotient.mk _ p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hLQ : q (OMA.S_arxiv_2407_16000.geometricFactor a d) * q (X + C a) = 0 := by
    rw [← map_mul, hk, mem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show q (X + C a) ≠ 0
    rw [Ne, mem]
    rintro ⟨w, hw⟩
    have h1 := congrArg (fun p => coeff p 1) hw
    simp only [coeff_add, coeff_X_one, coeff_C, coeff_X_pow_mul'] at h1
    have : ¬ d ≤ 1 := by omega
    simp [this] at h1
  · show q (OMA.S_arxiv_2407_16000.geometricFactor a d) ≠ 0
    rw [Ne, mem]
    rintro ⟨w, hw⟩
    apply notunit
    rw [hw, mul_assoc] at hk
    have : X ^ d * (w * (X + C a) - 1) = 0 := by rw [mul_sub, hk, mul_one, sub_self]
    rw [hm.mul_right_eq_zero_iff, sub_eq_zero] at this
    exact ⟨⟨X + C a, w, by rw [mul_comm]; exact this, this⟩, rfl⟩
  · intro u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    show q (X + C a) * q v = 0 ↔ q (OMA.S_arxiv_2407_16000.geometricFactor a d) ∣ q v
    constructor
    · intro h
      rw [← map_mul, mem] at h
      obtain ⟨w, hw⟩ := h
      rw [← hk, mul_comm (OMA.S_arxiv_2407_16000.geometricFactor a d), mul_assoc] at hw
      have : (X + C a) * (v - OMA.S_arxiv_2407_16000.geometricFactor a d * w) = 0 := by
        rw [mul_sub, hw, sub_self]
      rw [hL.mul_right_eq_zero_iff, sub_eq_zero] at this
      exact ⟨q w, by rw [this, map_mul]⟩
    · rintro ⟨w, hw⟩
      rw [hw, ← mul_assoc, mul_comm (q (X + C a)), hLQ, zero_mul]
  · intro u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    show q (OMA.S_arxiv_2407_16000.geometricFactor a d) * q v = 0 ↔ q (X + C a) ∣ q v
    constructor
    · intro h
      rw [← map_mul, mem] at h
      obtain ⟨w, hw⟩ := h
      have h0 : OMA.S_arxiv_2407_16000.geometricFactor a d * (v - (X + C a) * w) = 0 := by
        rw [mul_sub, hw, ← mul_assoc, hk, sub_self]
      have : X ^ d * (v - (X + C a) * w) = 0 := by
        rw [← hk, mul_comm (OMA.S_arxiv_2407_16000.geometricFactor a d), mul_assoc, h0, mul_zero]
      rw [hm.mul_right_eq_zero_iff, sub_eq_zero] at this
      exact ⟨q w, by rw [this, map_mul]⟩
    · rintro ⟨w, hw⟩
      rw [hw, ← mul_assoc, hLQ, zero_mul]
