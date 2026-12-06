import OMAReductions.R_mse_2161989_R1_H2_R2
import Mathlib

/-!
# Bounding prime Pell denominators via divisor parameterization

Proves `OMA.R_mse_2161989_R1_H2_R2.H1`: every prime `p` with `b = f p <= B` satisfies
`p * b^2 = (a - 1) * (a + 1)` with `a >= 2`, so `p | a - 1` or `p | a + 1`. Writing
`a - 1 = k * p` or `a + 1 = k * p` gives `b^2 = k * (k * p +/- 2)`, whence `k | b^2` and
`p = (b^2 / k -/+ 2) / k`. Covering the filtered prime set by this explicit image over
`b in [1, B]` and `k | b^2` bounds its cardinality by `2 * sum_{b=1}^B d(b^2)`.
-/

theorem OMA.solution : OMA.R_mse_2161989_R1_H2_R2.H1 := by
  intro s B
  let pairSet : ℕ → ℕ → Finset ℕ := fun b k => {(b ^ 2 / k - 2) / k, (b ^ 2 / k + 2) / k}
  let inner : ℕ → Finset ℕ := fun b => (b ^ 2).divisors.biUnion (pairSet b)
  let cover : Finset ℕ := (Finset.Icc 1 B).biUnion inner
  have hsub : (Finset.range s).filter (fun p => p.Prime ∧ OMA.S_mse_2161989.f p ≤ B) ⊆ cover := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨_, hprime, hle⟩
    set b := OMA.S_mse_2161989.f p
    obtain ⟨hb_pos, a, ha⟩ := OMA.R_mse_2161989_R1_H2_R2.f_prime_spec hprime
    have hb_mem : b ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hb_pos, hle⟩
    have ha_ge2 : 2 ≤ a := by
      have hp2 := hprime.two_le
      have hsq : 3 ≤ a * a := by nlinarith
      by_contra hlt
      have ha1 : a ≤ 1 := by omega
      nlinarith
    have hfac : (a - 1) * (a + 1) = p * b ^ 2 := by
      have ha' : p * b ^ 2 + 1 = a * a := ha
      have h1 : (a - 1) * (a + 1) + 1 = a * a := by
        zify [show 1 ≤ a by omega]
        ring
      omega
    have hdvd : p ∣ (a - 1) * (a + 1) := ⟨b ^ 2, hfac⟩
    refine Finset.mem_biUnion.mpr ⟨b, hb_mem, ?_⟩
    have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
    rcases hprime.dvd_mul.mp hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hmul : p * b ^ 2 = p * (k * (k * p + 2)) := by
        have hap1 : a + 1 = p * k + 2 := by omega
        calc
          p * b ^ 2 = (a - 1) * (a + 1) := hfac.symm
          _ = (p * k) * (p * k + 2) := by rw [hk, hap1]
          _ = p * (k * (k * p + 2)) := by ring
      have hb2_eq : b ^ 2 = k * (k * p + 2) := Nat.eq_of_mul_eq_mul_left hprime.pos hmul
      have hk_mem : k ∈ (b ^ 2).divisors := Nat.mem_divisors.mpr ⟨⟨k * p + 2, hb2_eq⟩, hb2_ne⟩
      have hdiv : b ^ 2 / k = k * p + 2 := by
        rw [hb2_eq]
        exact Nat.mul_div_cancel_left _ hk_pos
      have hp_eq : (b ^ 2 / k - 2) / k = p := by
        rw [hdiv, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel_left p hk_pos
      refine Finset.mem_biUnion.mpr ⟨k, hk_mem, ?_⟩
      simp [pairSet, hp_eq]
    · have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hpk_ge2 : 2 ≤ p * k := by omega
      have hmul : p * b ^ 2 = p * (k * (k * p - 2)) := by
        have ham1 : a - 1 = p * k - 2 := by omega
        have hcalc : (p * k - 2) * (p * k) = p * (k * (k * p - 2)) := by
          zify [hpk_ge2, show 2 ≤ k * p by rw [mul_comm]; exact hpk_ge2]
          ring
        calc
          p * b ^ 2 = (a - 1) * (a + 1) := hfac.symm
          _ = (p * k - 2) * (p * k) := by rw [ham1, hk]
          _ = p * (k * (k * p - 2)) := hcalc
      have hb2_eq : b ^ 2 = k * (k * p - 2) := Nat.eq_of_mul_eq_mul_left hprime.pos hmul
      have hk_mem : k ∈ (b ^ 2).divisors := Nat.mem_divisors.mpr ⟨⟨k * p - 2, hb2_eq⟩, hb2_ne⟩
      have hdiv : b ^ 2 / k = k * p - 2 := by
        rw [hb2_eq]
        exact Nat.mul_div_cancel_left _ hk_pos
      have hkp_ge2 : 2 ≤ k * p := by rw [mul_comm]; exact hpk_ge2
      have hp_eq : (b ^ 2 / k + 2) / k = p := by
        rw [hdiv, Nat.sub_add_cancel hkp_ge2]
        exact Nat.mul_div_cancel_left p hk_pos
      refine Finset.mem_biUnion.mpr ⟨k, hk_mem, ?_⟩
      simp [pairSet, hp_eq]
  have hcard_cover : cover.card ≤ 2 * ∑ b ∈ Finset.Icc 1 B, (b ^ 2).divisors.card := by
    calc
      cover.card ≤ ∑ b ∈ Finset.Icc 1 B, (inner b).card := Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Finset.Icc 1 B, ∑ k ∈ (b ^ 2).divisors, (pairSet b k).card := by
        refine Finset.sum_le_sum fun b _ => Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Finset.Icc 1 B, ∑ _k ∈ (b ^ 2).divisors, 2 := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => ?_
        exact Finset.card_le_two
      _ = 2 * ∑ b ∈ Finset.Icc 1 B, (b ^ 2).divisors.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (Finset.card_le_card hsub).trans hcard_cover
