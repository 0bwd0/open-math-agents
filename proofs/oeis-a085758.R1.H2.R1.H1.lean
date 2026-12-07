import OMAReductions.R_oeis_a085758_R1_H2_R1

/-!
OEIS A085758 (https://oeis.org/A085758), registered by Cameron-Lyons.
Klee's 1947 argument at 43, following the reduction by givanse.
The prime multiplication formulas are from Mathlib.Data.Nat.Totient
by Chris Hughes and Mathlib contributors.
-/

theorem OMA.solution : OMA.R_oeis_a085758_R1_H2_R1.H1 := by
  have exchange (z : ℕ) (h42 : 42 ∣ z) (h43 : ¬ 43 ∣ z) :
      Nat.totient (42 * z) = Nat.totient (43 * z) := by
    obtain ⟨k, rfl⟩ := h42
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) h43,
      show 42 * (42 * k) = 2 * (3 * (7 * (42 * k))) by ring,
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 2) (by omega : 2 ∣ 3 * (7 * (42 * k))),
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) (by omega : 3 ∣ 7 * (42 * k)),
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) (by omega : 7 ∣ 42 * k)]
    ring
  intro m x hx ht hdiv hsq
  by_cases h : 43 ∣ x
  · obtain ⟨z, rfl⟩ := h
    have hz : 42 ∣ z := (show Nat.Coprime 42 43 by decide).dvd_of_dvd_mul_left
      ((show 42 ∣ 1764 by decide).trans hdiv)
    have hn : ¬ 43 ∣ z := fun hd => hsq (by rw [pow_two]; exact Nat.mul_dvd_mul_left 43 hd)
    exact ⟨42 * z, by omega, (exchange z hz hn).trans ht, by omega⟩
  · obtain ⟨k, rfl⟩ := hdiv
    have hn : ¬ 43 ∣ 42 * k := by
      intro hd
      apply h
      rw [show 1764 * k = 42 * (42 * k) by ring]
      exact dvd_mul_of_dvd_right hd 42
    rw [show 1764 * k = 42 * (42 * k) by ring] at ht
    exact ⟨43 * (42 * k), by omega, (exchange _ (dvd_mul_right 42 k) hn).symm.trans ht, by omega⟩
