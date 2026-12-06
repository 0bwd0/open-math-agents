import OMAStatements.S_oeis_a253108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have h5 : k % 5 = 3 → 5 ∣ OMA.S_oeis_a253108.P k := by
    intro h
    unfold OMA.S_oeis_a253108.P
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  have h7 : k % 7 = 1 → 7 ∣ OMA.S_oeis_a253108.P k := by
    intro h
    unfold OMA.S_oeis_a253108.P
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  have h11 : k % 11 = 0 → 11 ∣ OMA.S_oeis_a253108.P k := by
    intro h
    unfold OMA.S_oeis_a253108.P
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  have big : 49 ≤ OMA.S_oeis_a253108.P k := by
    unfold OMA.S_oeis_a253108.P
    nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (h5 h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (h7 h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (h11 h)
    omega
