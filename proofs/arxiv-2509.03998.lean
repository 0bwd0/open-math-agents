import OMAStatements.S_arxiv_2509_03998

namespace OMA.X_arxiv_2509_03998

theorem two_dvd_of_sq {z : ℤ} (h : (2 : ℤ) ∣ z ^ 2) : (2 : ℤ) ∣ z :=
  Int.prime_two.dvd_of_dvd_pow h

theorem key (m : ℤ) (hm : Odd m) : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs = n →
    2 * y ^ 2 = x ^ 2 * m → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h
    by_contra hx
    have hm2 : ¬ (2 : ℤ) ∣ m := by
      rintro ⟨t, ht⟩; obtain ⟨s, hs⟩ := hm; omega
    have hx2 : (2 : ℤ) ∣ x := by
      have : (2 : ℤ) ∣ x ^ 2 * m := ⟨y ^ 2, by linarith⟩
      rcases Int.prime_two.dvd_or_dvd this with h1 | h1
      · exact two_dvd_of_sq h1
      · exact absurd h1 hm2
    obtain ⟨a, rfl⟩ := hx2
    have hy2 : (2 : ℤ) ∣ y := by
      apply two_dvd_of_sq
      exact ⟨a ^ 2 * m, by nlinarith⟩
    obtain ⟨b, rfl⟩ := hy2
    have h' : 2 * b ^ 2 = a ^ 2 * m := by nlinarith
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hlt : a.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have : 0 < a.natAbs := Int.natAbs_pos.mpr ha
      simp; omega
    exact ha (ih _ hlt a b rfl h')

end OMA.X_arxiv_2509_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    have hx := OMA.X_arxiv_2509_03998.key (2 * x + 1) ⟨x, rfl⟩ _ x y rfl h
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · rintro ⟨rfl, rfl⟩; ring
