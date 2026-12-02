import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3
-- Credit: @ryanchard
-- For p > k + 1 at most one of the k + 1 consecutive numbers n - i is divisible by p,
-- so the sum of valuations is a single term (or zero).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H3 := by
  intro k n p m hp hkn hkp hbound
  have huniq : ∀ i j : ℕ, i ≤ k → j ≤ k → i < j → p ∣ n - i → p ∣ n - j → False := by
    intro i j hi hj hij hdi hdj
    have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdi hdj
    have he : (n - i) - (n - j) = j - i := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  by_cases hex : ∃ i₀ ∈ Finset.range (k + 1), p ∣ n - i₀
  · obtain ⟨i₀, hi₀, hd₀⟩ := hex
    have hi₀' : i₀ ≤ k := by rw [Finset.mem_range] at hi₀; omega
    rw [Finset.sum_eq_single i₀]
    · exact hbound i₀ hi₀' hd₀
    · intro i hi hne
      have hi' : i ≤ k := by rw [Finset.mem_range] at hi; omega
      apply padicValNat.eq_zero_of_not_dvd
      intro hdi
      rcases lt_or_gt_of_ne hne with h | h
      · exact huniq i i₀ hi' hi₀' h hdi hd₀
      · exact huniq i₀ i hi₀' hi' h hd₀ hdi
    · intro h
      exact absurd hi₀ h
  · push_neg at hex
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      exact padicValNat.eq_zero_of_not_dvd (hex i hi)
