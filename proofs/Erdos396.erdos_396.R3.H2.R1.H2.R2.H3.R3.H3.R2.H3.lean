import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2

theorem OMA.aux_main : ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    have hi0' : i0 < k + 1 := Finset.mem_range.mp hi0
    rw [Finset.sum_eq_single_of_mem i0 hi0]
    · exact h i0 (by omega) hd0
    · intro j hj hne
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hd0
        have h2 : (n - j) - (n - i0) = i0 - j := by omega
        rw [h2] at h1
        exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · have h1 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hd0 hdj
        have h2 : (n - i0) - (n - j) = j - i0 := by omega
        rw [h2] at h1
        exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi))]
    exact Nat.zero_le m

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 := OMA.aux_main
