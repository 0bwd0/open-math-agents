import OMAStatements.S_mo_10889

open OMA.S_mo_10889

theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  intro L M a b hab hlcm c d T hcd hrec
  rcases hab with ⟨hLa, hab_lt, hbM⟩
  have hM3 : 3 ≤ M := by omega
  have hadm_top : Admissible L M (M - 2) (M - 1) := ⟨by omega, by omega, by omega⟩
  have hcop : Nat.Coprime (M - 2) (M - 1) := by
    rw [Nat.Coprime]
    have h1 : M - 1 = (M - 2) + 1 := by omega
    rw [h1, Nat.gcd_rec]
    simp
  have hlcm_top : Nat.lcm (M - 2) (M - 1) = (M - 2) * (M - 1) := hcop.lcm_eq_mul
  have hlcm_le_mul : Nat.lcm a b ≤ a * b := by
    have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    calc
      Nat.lcm a b = 1 * Nat.lcm a b := (one_mul _).symm
      _ ≤ Nat.gcd a b * Nat.lcm a b := Nat.mul_le_mul_right _ hgcd_pos
      _ = a * b := Nat.gcd_mul_lcm a b
  have hmul_le : (M - 2) * (M - 1) ≤ a * b := by
    calc
      (M - 2) * (M - 1) = Nat.lcm (M - 2) (M - 1) := hlcm_top.symm
      _ ≤ Nat.lcm a b := hlcm (M - 2) (M - 1) hadm_top
      _ ≤ a * b := hlcm_le_mul
  have ha_le : a ≤ M - 2 := by omega
  have hb_le : b ≤ M - 1 := by omega
  have ha_eq : a = M - 2 := by
    by_contra hne
    have halt : a < M - 2 := lt_of_le_of_ne ha_le hne
    have hlt1 : a * b ≤ a * (M - 1) := Nat.mul_le_mul_left a hb_le
    have hlt2 : a * (M - 1) < (M - 2) * (M - 1) :=
      Nat.mul_lt_mul_of_pos_right halt (by omega)
    omega
  have hb_eq : b = M - 1 := by
    by_contra hne
    have hblt : b < M - 1 := lt_of_le_of_ne hb_le hne
    have hlt1 : a * b ≤ (M - 2) * b := Nat.mul_le_mul_right b ha_le
    have hlt2 : (M - 2) * b < (M - 2) * (M - 1) :=
      Nat.mul_lt_mul_of_pos_left hblt (by omega)
    omega
  have hTd : T < d := by
    by_contra hle
    have hle' : d ≤ T := Nat.le_of_not_lt hle
    rcases hcd with ⟨_, hcd_lt, _⟩
    have heq := @hrec (⟨d, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨c, by omega⟩) (by
      dsimp only
      ring)
    have h0 := congrArg (fun p : Fin (T + 1) × Fin (T + 1) => p.1.val) heq
    dsimp only at h0
    omega
  have hTb : T < b := by
    rcases hcd with ⟨_, _, hdM⟩
    omega
  have hcop_ba : Nat.Coprime b a := by
    rw [ha_eq, hb_eq]
    exact hcop.symm
  have rec_of_le : ∀ {i₁ i₂ j₁ j₂ : Fin (T + 1)},
      i₁.val ≤ i₂.val →
      a * i₁.val + b * j₁.val = a * i₂.val + b * j₂.val →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ hi hsum
    have hmul : b * (j₁.val - j₂.val) = a * (i₂.val - i₁.val) := by
      have hj : j₂.val ≤ j₁.val := by nlinarith
      zify [hi, hj]
      linarith
    have hdvd : b ∣ a * (i₂.val - i₁.val) := ⟨j₁.val - j₂.val, hmul.symm⟩
    have hdvd_i : b ∣ (i₂.val - i₁.val) := hcop_ba.dvd_of_dvd_mul_left hdvd
    have hi_diff : i₂.val - i₁.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_i (by omega)
    have hi_eq : i₁ = i₂ := Fin.ext (by omega)
    have hj_eq : j₁ = j₂ := Fin.ext (by
      have : b * j₁.val = b * j₂.val := by
        have := hsum
        rw [hi_eq] at this
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this)
    exact ⟨hi_eq, hj_eq⟩
  intro x₁ x₂ hsum
  rcases x₁ with ⟨i₁, j₁⟩
  rcases x₂ with ⟨i₂, j₂⟩
  dsimp only at hsum
  rcases le_total i₁.val i₂.val with hi | hi
  · rcases rec_of_le hi hsum with ⟨rfl, rfl⟩
    rfl
  · rcases rec_of_le hi hsum.symm with ⟨rfl, rfl⟩
    rfl
