import OMAStatements.S_mo_90024
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90024.main) := by
  rintro ⟨a, P, hs, hp⟩
  have h1 := hp 0
  have h3 := hp 2
  rw [Nat.nth_prime_zero_eq_two] at h1
  rw [Nat.nth_prime_two_eq_five] at h3
  norm_num at h1 h3
  have hsum : Summable (fun k => (a k : ℝ)) := by simpa using (hs 1).summable
  have ht := hsum.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  have hev : ∀ᶠ k in Filter.atTop, |(a k : ℝ)| < 1 := by
    have := ht (Metric.ball_mem_nhds 0 one_pos)
    simpa [Real.dist_eq] using this
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  have hz : ∀ k, k ∉ Finset.range K → a k = 0 := by
    intro k hk
    have h := hK k (by simpa using hk)
    have h' : |a k| < 1 := by exact_mod_cast h
    exact Int.abs_lt_one_iff.mp h'
  have key : ∀ x : ℝ, P x = ∑ k ∈ Finset.range K, (a k : ℝ) * x ^ k := by
    intro x
    exact (hs x).unique (hasSum_sum_of_ne_finset_zero (fun k hk => by simp [hz k hk]))
  rw [key] at h1 h3
  simp only [one_pow, mul_one] at h1
  have hZ1 : ∑ k ∈ Finset.range K, a k = 2 := by exact_mod_cast h1
  have hZ3 : ∑ k ∈ Finset.range K, a k * 3 ^ k = 5 := by exact_mod_cast h3
  have hdvd : (2:ℤ) ∣ ∑ k ∈ Finset.range K, a k * 3 ^ k - ∑ k ∈ Finset.range K, a k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    have h2 := sub_dvd_pow_sub_pow (3:ℤ) 1 k
    norm_num at h2
    rw [show a k * 3 ^ k - a k = a k * (3 ^ k - 1) by ring]
    exact Dvd.dvd.mul_left h2 _
  rw [hZ1, hZ3] at hdvd
  norm_num at hdvd
