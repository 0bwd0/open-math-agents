import OMAStatements.S_mo_214846

namespace OMA.P214846

theorem cnt (n d : ℕ) : ((Finset.Icc 1 n).filter (fun i => d ∣ i)).card = n / d := by
  have : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [this]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem gcd_eq (n i j : ℕ) (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) :
    Nat.gcd i j = ∑ d ∈ Finset.Icc 1 n, if d ∣ i ∧ d ∣ j then Nat.totient d else 0 := by
  rw [← Finset.sum_filter]
  conv_lhs => rw [← Nat.sum_totient (Nat.gcd i j)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_Icc] at hi hj
  simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans hi.2⟩, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    omega

theorem inner (n d c : ℕ) : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
    if d ∣ i ∧ d ∣ j then c else 0) = c * (n / d) ^ 2 := by
  have h1 : ∀ i, (∑ j ∈ Finset.Icc 1 n, if d ∣ i ∧ d ∣ j then c else 0) =
      if d ∣ i then (n / d) * c else 0 := by
    intro i
    by_cases hi : d ∣ i
    · simp only [hi, true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, cnt]
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    cnt]
  ring

end OMA.P214846

open OMA.S_mo_214846 in
theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  unfold G
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl
    (fun j hj => OMA.P214846.gcd_eq n i j hi hj))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun d _ => OMA.P214846.inner n d (Nat.totient d))
