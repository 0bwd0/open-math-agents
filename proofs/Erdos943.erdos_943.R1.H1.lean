import OMAReductions.R_Erdos943_erdos_943_R1

open AdditiveCombinatorics Nat Filter Asymptotics
open scoped Classical

private lemma powerful_iff (m : ℕ) :
    Powerful m ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m := by
  change (∀ p ∈ m.primeFactors, p ^ 2 ∣ m) ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m
  constructor
  · intro h p hp hpm
    by_cases hm0 : m = 0
    · subst hm0; exact dvd_zero _
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩)
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

private lemma sumRep_powerful_eq_card (n : ℕ) :
    sumRep Powerful n =
      ((Finset.range (n + 1)).filter fun x =>
        (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
        (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card := by
  change sumRep {x | Powerful x} n = _
  rw [sumRep_def]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_setOf_eq] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hp2 : n - p.1 = p.2 := by omega
    rw [hp2]
    exact ⟨(powerful_iff p.1).mp hp.2.1, (powerful_iff p.2).mp hp.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
    exact Prod.ext heq (by omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨(x, n - x), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_setOf_eq]
    exact ⟨by omega, (powerful_iff x).mpr hx.2.1, (powerful_iff (n - x)).mpr hx.2.2⟩

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro h
  choose N hN using fun j : ℕ => h (j + 1) (by omega)
  let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N
  have hM_ge : ∀ j k, j ≤ k → N j ≤ M k := fun j k hjk =>
    Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega))
  let K : ℕ → ℕ := fun n =>
    ((Finset.range (n + 1)).filter (fun j => M j ≤ n)).sup id
  have hK_spec : ∀ n, M 0 ≤ n → N (K n) ≤ n := by
    intro n hn
    have hne : ((Finset.range (n + 1)).filter (fun j => M j ≤ n)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩⟩
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
    have hKj : K n = j₀ := hmax
    rw [hKj]
    exact le_trans (hM_ge j₀ j₀ le_rfl) (Finset.mem_filter.mp hj₀).2
  have hK_ge : ∀ k n, max (M k) k ≤ n → k ≤ K n := by
    intro k n hn
    have hmem : k ∈ (Finset.range (n + 1)).filter (fun j => M j ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_trans (le_max_left _ _) hn⟩
    exact Finset.le_sup (f := id) hmem
  let o : ℕ → ℝ := fun n => 1 / ((K n : ℝ) + 1)
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    refine Filter.eventually_atTop.mpr ⟨max (M k) k, fun n hn => ?_⟩
    have hkn : k ≤ K n := hK_ge k n hn
    have hle : (k : ℝ) + 1 ≤ (K n : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ K n + 1 by omega)
    have hdiv : 1 / ((K n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    have ho_nonneg : 0 ≤ o n := by dsimp [o]; positivity
    simp only [Pi.one_apply, Real.norm_eq_abs, abs_of_nonneg ho_nonneg, abs_one, mul_one]
    exact le_trans hdiv hk.le
  · refine Filter.eventually_atTop.mpr ⟨max (M 0) 1, fun n hn => ?_⟩
    have hn0 : M 0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let j : ℕ := K n + 1
    have hpow := hN (K n) n (hK_spec n hn0)
    have hreal : ((sumRep Powerful n : ℕ) : ℝ) ^ j ≤ (n : ℝ) := by
      rw [sumRep_powerful_eq_card]
      exact_mod_cast hpow
    have hrpow_eq : ((n : ℝ) ^ (o n)) ^ j = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have hexp : o n * (j : ℝ) = 1 := by
        dsimp [o, j]
        push_cast
        field_simp
      rw [hexp, Real.rpow_one]
    by_contra hgt
    push Not at hgt
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (o n) := Real.rpow_nonneg hn_pos.le _
    have hlt : ((n : ℝ) ^ (o n)) ^ j < ((sumRep Powerful n : ℕ) : ℝ) ^ j :=
      pow_lt_pow_left₀ hgt hrpow_nn (by positivity)
    linarith
