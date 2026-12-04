import OMAReductions.R_oeis_a178253_R1

-- Reduction oeis-a178253.R1.H1.R1 of oeis-a178253.R1.H1
-- Credit: @ayame-aqua
-- Strips powers of 2, proves the infinite 2-parameter family y = 3 + 2^b + 2^c (3 <= b, 2b <= c)
-- via popcount(y^2) = 9 (odd), and splits the remaining odd weight-4 bases by y mod 4.

namespace OMA.R_oeis_a178253_R1_H1_R1

def H1 : Prop :=
  ∀ y : ℕ, y % 4 = 3 → (Nat.digits 2 y).sum = 4 → y ≠ 15 →
    (¬ ∃ b c : ℕ, 3 ≤ b ∧ 2 * b ≤ c ∧ y = 3 + 2 ^ b + 2 ^ c) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

def H2 : Prop :=
  ∀ y : ℕ, y % 4 = 1 → (Nat.digits 2 y).sum = 4 →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

namespace W4

lemma exists_odd_mul_two_pow :
    ∀ x : ℕ, 0 < x → ∃ r y : ℕ, Odd y ∧ x = 2 ^ r * y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | hodd
    · have hk_pos : 0 < k := by omega
      have hk_lt : k < x := by omega
      obtain ⟨r, y, hy, rfl⟩ := ih k hk_lt hk_pos
      refine ⟨r + 1, y, hy, ?_⟩
      rw [hk, pow_succ']
      ring
    · exact ⟨0, x, hodd, by simp⟩

lemma square_three_add_two_pows_odious (bp cp : ℕ) :
    Odd (Nat.digits 2 ((3 + 2 ^ (bp + 3) + 2 ^ (2 * (bp + 3) + cp)) ^ 2)).sum := by
  have heq : (3 + 2 ^ (bp + 3) + 2 ^ (2 * (bp + 3) + cp)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (bp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 1) *
        (1 + 2 ^ (cp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 2) *
          (1 + 2 ^ (bp + cp + 2) * 1))))))) := by
    simp only [two_mul, pow_add]
    ring
  rw [heq]
  repeat rw [OMA.R_oeis_a178253_R1.W2.digits_two_one_add_pow (by omega) (by positivity)]
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [h1]
  exact ⟨4, by norm_num⟩

end W4

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1.H1 := by
  intro h1 h2 x hx hsum hnot15
  obtain ⟨r, y, hy_odd, rfl⟩ := W4.exists_odd_mul_two_pow x hx
  have hy_pos : 0 < y := by
    rcases hy_odd with ⟨t, rfl⟩
    omega
  have hysum : (Nat.digits 2 y).sum = 4 := by
    rwa [OMA.R_oeis_a178253_R1.W2.digits_two_pow_mul hy_pos] at hsum
  have hy_ne15 : y ≠ 15 := by
    intro hy15
    exact hnot15 ⟨r, by rw [hy15]; norm_num⟩
  have hmod : y % 4 = 1 ∨ y % 4 = 3 := by
    rcases hy_odd with ⟨t, rfl⟩
    omega
  have hy_sol : ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
    rcases hmod with hm1 | hm3
    · exact h2 y hm1 hysum
    · by_cases hfam : ∃ b c : ℕ, 3 ≤ b ∧ 2 * b ≤ c ∧ y = 3 + 2 ^ b + 2 ^ c
      · obtain ⟨b, c, hb, hbc, rfl⟩ := hfam
        obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
        obtain ⟨cp, rfl⟩ := Nat.exists_eq_add_of_le hbc
        exact ⟨2, by norm_num, W4.square_three_add_two_pows_odious bp cp⟩
      · exact h1 y hm3 hysum hy_ne15 hfam
  obtain ⟨m, hm, hod⟩ := hy_sol
  refine ⟨m, hm, ?_⟩
  rw [mul_pow, ← pow_mul, OMA.R_oeis_a178253_R1.W2.digits_two_pow_mul (pow_pos hy_pos m)]
  exact hod

end OMA.R_oeis_a178253_R1_H1_R1
