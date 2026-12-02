import OMAStatements.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    apply (Int.natAbs_eq_iff (n := 1)).mp
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    exact h p hp (Int.ofNat_dvd_left.mpr hd)
  · rintro (rfl | rfl) p hp hd
    all_goals
      have hp₁ : p ∣ 1 := by simpa using Int.ofNat_dvd_left.mp hd
      exact hp.ne_one (Nat.dvd_one.mp hp₁)
