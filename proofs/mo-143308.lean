import OMAStatements.S_mo_143308
import Mathlib

theorem OMA.mo143308_aux (m k j : ℕ) (hj : j < m) (hk : 1 ≤ k) (hkm : 2 * k < m) :
    (2 * k + m - j) % m = 0 ↔ j = 2 * k := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e : 2 * k + m - j = (2 * k - j) + m := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h
    subst h
    simp

theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm hev
  set c : ℂ := (2 - (m : ℂ)) / 2 - 1 with hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hk2 : 2 * k < m := by obtain ⟨r, hr⟩ := hev; omega
    have key : ∀ j ∈ Finset.range m,
        (if j = 0 then (2 - (m : ℂ)) / 2 else 1) *
          (if (2 * k + m - j) % m = 0 then (2 - (m : ℂ)) / 2 else 1) =
        1 + ((if j = 0 then c else 0) + (if j = 2 * k then c else 0)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [OMA.mo143308_aux m k j hj hk1 hk2]
      by_cases h0 : j = 0
      · have : j ≠ 2 * k := by omega
        rw [if_pos h0, if_pos h0, if_neg this, if_neg this, hc]
        ring
      · by_cases h2 : j = 2 * k
        · rw [if_neg h0, if_neg h0, if_pos h2, if_pos h2, hc]
          ring
        · rw [if_neg h0, if_neg h0, if_neg h2, if_neg h2]
          ring
    simp only at key ⊢
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h0m : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have h2m : 2 * k ∈ Finset.range m := Finset.mem_range.mpr hk2
    simp only [h0m, h2m, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hc]
    ring
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : k % m = k := Nat.mod_eq_of_lt (by omega)
    have h2 : (m - k) % m = m - k := Nat.mod_eq_of_lt (by omega)
    simp only [h1, h2]
    rw [if_neg (by omega), if_neg (by omega), mul_one]
  · simp only
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : 2 * k < m := by obtain ⟨r, hr⟩ := hev; omega
    have hk3 : m / 2 + k < m := by obtain ⟨r, hr⟩ := hev; omega
    simp only
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk3, Nat.mod_eq_of_lt hk2,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · simp

