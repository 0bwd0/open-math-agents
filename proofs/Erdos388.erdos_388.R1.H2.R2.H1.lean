import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2

-- Credit: @DTitovAI

/-!
The binomial-coefficient approach was suggested by @ANaka (desk note #1202997).
Cancel the shorter factorial from the product identity. The factorial of the
length difference divides the upper binomial coefficient, and Legendre's
formula bounds its two-adic valuation from below.
-/

open Finset

private theorem block_eq_ascFactorial (a b : ℕ) :
    (∏ i ∈ Icc 1 b, (a + i)) = (a + 1).ascFactorial b := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
    Nat.ascFactorial_eq_prod_range]
  simp [Nat.add_assoc]

private theorem half_power_dvd_factorial (d : ℕ) : (2 : ℕ) ^ (d / 2) ∣ d.factorial := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero d)).2
  rw [Nat.factorization_factorial Nat.prime_two (b := Nat.log 2 d + 2) (by omega)]
  have hmem : 1 ∈ Ico 1 (Nat.log 2 d + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa only [Nat.pow_one] using
    (Finset.single_le_sum (f := fun j : ℕ => d / 2 ^ j) (fun _ _ => Nat.zero_le _) hmem)

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2.H1 := by
  intro m k x l hl hlk hprod
  have hfact : k.factorial * (m + k).choose k = l.factorial * (x + l).choose l := by
    simpa only [block_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose] using hprod
  have hbin : (l + 1).ascFactorial (k - l) * (m + k).choose k = (x + l).choose l := by
    apply Nat.mul_left_cancel (Nat.factorial_pos l)
    rw [← mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hlk]
    exact hfact
  have hdvd : (2 : ℕ) ^ ((k - l) / 2) ∣ (x + l).choose l := by
    rw [← hbin]
    exact ((half_power_dvd_factorial (k - l)).trans
      (Nat.factorial_dvd_ascFactorial (l + 1) (k - l))).mul_right _
  have hc := Nat.choose_ne_zero (show l ≤ x + l by omega)
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization hc).1 hdvd
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hval).trans
    (Nat.pow_factorization_choose_le (p := 2) (k := l) (by omega))
