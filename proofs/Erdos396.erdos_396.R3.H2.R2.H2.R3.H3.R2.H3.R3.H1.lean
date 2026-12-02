import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3

theorem OMA.aux_sum_val_factorial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    ring

theorem OMA.aux_val_factorial_le (p : ℕ) [hp : Fact p.Prime] (m : ℕ) : padicValNat p m.factorial ≤ m := by
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have h1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have : padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial := Nat.le_mul_of_pos_left _ h1
  omega

theorem OMA.aux_main : ∀ k n p : ℕ, p.Prime → k < n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro k n p hp hkn _ hd
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    have hlt : i + 1 < p ^ (k + 1) :=
      lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
    have hne : n - i ≠ 0 := by omega
    have hsum : n - i + (i + 1) = n + 1 := by omega
    have hiff : ∀ j, j ≤ k + 1 → (p ^ j ∣ n - i ↔ p ^ j ∣ i + 1) := by
      intro j hj
      have hj' : p ^ j ∣ n - i + (i + 1) := by
        rw [hsum]; exact (pow_dvd_pow p hj).trans hd
      exact ⟨fun h => (Nat.dvd_add_right h).mp hj', fun h => (Nat.dvd_add_left h).mp hj'⟩
    have hb1 : padicValNat p (i + 1) < k + 1 := by
      by_contra hcon
      have : p ^ (k + 1) ∣ i + 1 :=
        (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hb2 : padicValNat p (n - i) < k + 1 := by
      by_contra hcon
      have h1 : p ^ (k + 1) ∣ n - i :=
        (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
      have : p ^ (k + 1) ∣ i + 1 := (hiff _ le_rfl).mp h1
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    apply le_antisymm
    · exact (padicValNat_dvd_iff_le (by omega)).mp
        ((hiff _ hb2.le).mp pow_padicValNat_dvd)
    · exact (padicValNat_dvd_iff_le hne).mp
        ((hiff _ hb1.le).mpr pow_padicValNat_dvd)
  rw [Finset.sum_congr rfl key, OMA.aux_sum_val_factorial]
  exact OMA.aux_val_factorial_le p (k + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H1 := OMA.aux_main
