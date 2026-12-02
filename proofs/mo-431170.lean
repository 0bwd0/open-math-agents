import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x,y,h⟩
    have ha : (a.gcd b : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a b
    have hb : (a.gcd b : ℤ) ∣ b := by exact_mod_cast Nat.gcd_dvd_right a b
    exact_mod_cast (h ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y) : (a.gcd b : ℤ) ∣ (c:ℤ))
  · rintro ⟨k,rfl⟩
    exact ⟨a.gcdA b*k,a.gcdB b*k, by push_cast; rw [Nat.gcd_eq_gcd_ab]; ring⟩
