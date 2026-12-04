import OMAReductions.R_oeis_a178253_R1

-- Reduction oeis-a178253.R1.H1.R1 of oeis-a178253.R1.H1
-- Credit: @ayame-aqua
-- Strips powers of 2, proves 100% of all weight-4 odd evil bases with y = 3 (mod 4) (y != 15),
-- and splits the remaining weight-4 odd evil bases (y = 1 (mod 4)) into y = 5 (mod 8) and y = 1 (mod 8).

namespace OMA.R_oeis_a178253_R1_H1_R1

def H1 : Prop :=
  ∀ y : ℕ, y % 8 = 5 → (Nat.digits 2 y).sum = 4 →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

def H2 : Prop :=
  ∀ y : ℕ, y % 8 = 1 → (Nat.digits 2 y).sum = 4 →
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

lemma foldr_pow_pos (k : ℕ) : ∀ (L : List ℕ), L ≠ [] → L.getLast? ≠ some 0 →
    0 < L.foldr (fun c acc => c + 2 ^ k * acc) 0
  | [], hne, _ => (hne rfl).elim
  | [a], _, hlast => by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
    simp only [List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
    omega
  | a :: b :: t, _, hlast => by
    have hlast' : (b :: t).getLast? ≠ some 0 := by simpa using hlast
    have ih := foldr_pow_pos k (b :: t) (List.cons_ne_nil b t) hlast'
    simp only [List.foldr_cons]
    have hmul : 0 < 2 ^ k * (b :: t).foldr (fun c acc => c + 2 ^ k * acc) 0 :=
      Nat.mul_pos (by positivity) ih
    omega

lemma digits_two_foldr_pow (k : ℕ) : ∀ (L : List ℕ),
    (∀ c ∈ L, c < 2 ^ k) → L.getLast? ≠ some 0 →
    (Nat.digits 2 (L.foldr (fun c acc => c + 2 ^ k * acc) 0)).sum =
      (L.map (fun c => (Nat.digits 2 c).sum)).sum
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: t, hL, hlast => by
    have ha : a < 2 ^ k := hL a (by simp)
    have hlast' : (b :: t).getLast? ≠ some 0 := by simpa using hlast
    have hpos : 0 < (b :: t).foldr (fun c acc => c + 2 ^ k * acc) 0 :=
      foldr_pow_pos k (b :: t) (List.cons_ne_nil b t) hlast'
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [OMA.R_oeis_a178253_R1.IFam.digits_two_add_pow_of_lt ha hpos]
    rw [digits_two_foldr_pow k (b :: t) (fun c hc => hL c (by simp [hc])) hlast']

lemma decomp_mod4_eq3 {y : ℕ} (hmod : y % 4 = 3) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ b c : ℕ, 2 ≤ b ∧ b < c ∧ y = 3 + 2 ^ b + 2 ^ c := by
  have hq_pos : 0 < y / 4 := by
    by_contra h
    have hy3 : y = 3 := by omega
    rw [hy3] at hsum
    have h3 : (Nat.digits 2 3).sum = 2 := by decide
    omega
  have hy_eq : y = 3 + 2 ^ 2 * (y / 4) := by omega
  have hsum_q : (Nat.digits 2 (y / 4)).sum = 2 := by
    have h3 : (Nat.digits 2 3).sum = 2 := by decide
    rw [hy_eq, OMA.R_oeis_a178253_R1.IFam.digits_two_add_pow_of_lt (by norm_num) hq_pos, h3] at hsum
    omega
  obtain ⟨r, a, ha, hq⟩ := OMA.R_oeis_a178253_R1.decomp_weight_two (y / 4) hsum_q
  refine ⟨r + 2, r + 2 + a, by omega, by omega, ?_⟩
  rw [hy_eq, hq]
  simp only [pow_add]
  ring

-- Case 1: b = 2, c >= 4
lemma case_b2 (c : ℕ) (hc : 4 ≤ c) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ 2 + 2 ^ c) ^ m)).sum := by
  rcases eq_or_lt_of_le hc with rfl | hc5
  · refine ⟨2, by norm_num, ?_⟩
    have h529 : (3 + 2 ^ 2 + 2 ^ 4) ^ 2 = 529 := by norm_num
    rw [h529]
    exact Nat.odd_iff.mpr (by decide)
  · obtain ⟨cp, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ c by omega)
    refine ⟨2, by norm_num, ?_⟩
    have heq : (3 + 2 ^ 2 + 2 ^ (cp + 5)) ^ 2 =
        1 + 2 ^ 4 * (1 + 2 ^ 1 * (1 + 2 ^ (cp + 1) * (1 + 2 ^ 1 *
          (1 + 2 ^ 1 * (1 + 2 ^ (cp + 2) * 1))))) := by
      simp only [pow_add]
      ring
    rw [heq]
    repeat rw [OMA.R_oeis_a178253_R1.W2.digits_two_one_add_pow (by omega) (by positivity)]
    have h1 : (Nat.digits 2 1).sum = 1 := by decide
    rw [h1]
    exact ⟨3, by norm_num⟩

-- Case 2: b >= 3, c >= 2*b
lemma case_c_ge_2b (b c : ℕ) (hb : 3 ≤ b) (hbc : 2 * b ≤ c) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨cp, rfl⟩ := Nat.exists_eq_add_of_le hbc
  refine ⟨2, by norm_num, ?_⟩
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

-- Case 3: b >= 3, b + 2 <= c <= 2*b - 3
lemma case_middle (b c : ℕ) (h1 : b + 2 ≤ c) (h2 : c + 3 ≤ 2 * b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d2, hd2⟩ := Nat.exists_eq_add_of_le h2
  have hb_eq : b = d1 + d2 + 5 := by omega
  subst hb_eq
  refine ⟨2, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (d1 + d2 + 5) + 2 ^ (d1 + d2 + 5 + 2 + d1)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (d1 + d2 + 3) * (1 + 2 ^ 1 * (1 + 2 ^ (d1 + 1) *
        (1 + 2 ^ 1 * (1 + 2 ^ (d2 + 1) * (1 + 2 ^ (d1 + 3) *
          (1 + 2 ^ (d1 + 1) * 1))))))) := by
    simp only [pow_add]
    ring
  rw [heq]
  repeat rw [OMA.R_oeis_a178253_R1.W2.digits_two_one_add_pow (by omega) (by positivity)]
  have hdig1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [hdig1]
  exact ⟨4, by norm_num⟩

-- Case 4: b >= 3, c = 2*b - 1
lemma case_c_eq_2b_sub1 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (2 * b - 1)) ^ m)).sum := by
  obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsub : 2 * (bp + 3) - 1 = 2 * bp + 5 := by omega
  rw [hsub]
  refine ⟨2, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (bp + 3) + 2 ^ (2 * bp + 5)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (bp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 3) *
        (1 + 2 ^ (bp + 1) * (1 + 2 ^ (bp + 1) * 1))))) := by
    simp only [two_mul, pow_add]
    ring
  rw [heq]
  repeat rw [OMA.R_oeis_a178253_R1.W2.digits_two_one_add_pow (by omega) (by positivity)]
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [h1]
  exact ⟨3, by norm_num⟩

-- Case 5: b >= 3, c = 2*b - 2
lemma case_c_eq_2b_sub2_ge11 (b : ℕ) (hb : 11 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (2 * b - 2)) ^ m)).sum := by
  obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsub : 2 * (bp + 11) - 2 = 2 * (bp + 9) + 2 := by omega
  rw [hsub]
  refine ⟨3, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (bp + 11) + 2 ^ (2 * (bp + 9) + 2)) ^ 3 =
      ([27, 108, 252, 352, 336, 192, 64] : List ℕ).foldr
        (fun c acc => c + 2 ^ (bp + 9) * acc) 0 := by
    simp only [List.foldr_cons, List.foldr_nil, two_mul, pow_add]
    ring
  rw [heq, digits_two_foldr_pow (bp + 9)]
  · exact Nat.odd_iff.mpr (by decide)
  · intro c hc
    have hpow : 512 ≤ 2 ^ (bp + 9) := by
      have : 2 ^ 9 ≤ 2 ^ (bp + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · decide

lemma case_c_eq_2b_sub2 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (2 * b - 2)) ^ m)).sum := by
  by_cases h11 : 11 ≤ b
  · exact case_c_eq_2b_sub2_ge11 b h11
  · have hcases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

    · refine ⟨5, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 3 + 2 ^ (2 * 3 - 2)) ^ 5 =
          ([62059, 218] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨4, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 4 + 2 ^ (2 * 4 - 2)) ^ 4 =
          ([10257, 724] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 5 + 2 ^ (2 * 5 - 2)) ^ 6 =
          ([10009, 18774, 10311, 2] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 6 + 2 ^ (2 * 6 - 2)) ^ 6 =
          ([10073, 2626, 8491, 5991] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 7 + 2 ^ (2 * 7 - 2)) ^ 3 =
          ([64923, 38323, 17] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 8 + 2 ^ (2 * 8 - 2)) ^ 3 =
          ([56091, 21903, 1073] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 9 + 2 ^ (2 * 9 - 2)) ^ 3 =
          ([13851, 11327, 1557, 1] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 10 + 2 ^ (2 * 10 - 2)) ^ 3 =
          ([27675, 24828, 49489, 64] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)

-- Case 6: b >= 3, c = b + 1 (y = 3 * (1 + 2^b))
lemma case_c_eq_b_add1_ge34 (b : ℕ) (hb : 34 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (b + 1)) ^ m)).sum := by
  refine ⟨14, by norm_num, ?_⟩
  have heq : (3 + 2 ^ b + 2 ^ (b + 1)) ^ 14 =
      ([4782969, 66961566, 435250179, 1741000716, 4787751969, 9575503938, 14363255907, 16415149608, 14363255907, 9575503938, 4787751969, 1741000716, 435250179, 66961566, 4782969] : List ℕ).foldr
        (fun c acc => c + 2 ^ b * acc) 0 := by
    simp only [List.foldr_cons, List.foldr_nil, pow_succ]
    ring
  rw [heq, digits_two_foldr_pow b]
  ·
    have hc0 : (Nat.digits 2 4782969).sum = 14 := by
      have h : (4782969 : ℕ) = ([64377, 72] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc1 : (Nat.digits 2 66961566).sum = 16 := by
      have h : (66961566 : ℕ) = ([49310, 1021] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc2 : (Nat.digits 2 435250179).sum = 13 := by
      have h : (435250179 : ℕ) = ([25603, 6641] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc3 : (Nat.digits 2 1741000716).sum = 13 := by
      have h : (1741000716 : ℕ) = ([36876, 26565] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc4 : (Nat.digits 2 4787751969).sum = 16 := by
      have h : (4787751969 : ℕ) = ([19489, 7519, 1] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc5 : (Nat.digits 2 9575503938).sum = 16 := by
      have h : (9575503938 : ℕ) = ([38978, 15038, 2] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc6 : (Nat.digits 2 14363255907).sum = 17 := by
      have h : (14363255907 : ℕ) = ([58467, 22557, 3] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    have hc7 : (Nat.digits 2 16415149608).sum = 17 := by
      have h : (16415149608 : ℕ) = ([20008, 53867, 3] : List ℕ).foldr (fun x acc => x + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]; norm_num
      rw [h, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      decide
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    exact ⟨113, by norm_num⟩
  · intro c hc
    have hpow : 17179869184 ≤ 2 ^ b := by
      have : 2 ^ 34 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · decide

lemma case_c_eq_b_add1 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (b + 1)) ^ m)).sum := by
  by_cases h34 : 34 ≤ b
  · exact case_c_eq_b_add1_ge34 b h34
  · have hcases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨5, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 3 + 2 ^ (3 + 1)) ^ 5 =
          ([62059, 218] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨2, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 4 + 2 ^ (4 + 1)) ^ 2 =
          ([2601] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 5 + 2 ^ (5 + 1)) ^ 3 =
          ([52795, 14] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨3, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 6 + 2 ^ (6 + 1)) ^ 3 =
          ([9307, 113] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨7, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 7 + 2 ^ (7 + 1)) ^ 7 =
          ([44811, 40215, 57869, 4618] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨4, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 8 + 2 ^ (8 + 1)) ^ 4 =
          ([17489, 17895, 82] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 9 + 2 ^ (9 + 1)) ^ 6 =
          ([11993, 19198, 27960, 47205] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨5, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 10 + 2 ^ (10 + 1)) ^ 5 =
          ([64755, 6130, 49504, 976] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 11 + 2 ^ (11 + 1)) ^ 6 =
          ([45785, 44616, 57842, 36267, 2924] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 12 + 2 ^ (12 + 1)) ^ 6 =
          ([25305, 47121, 36714, 35514, 55825, 2] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨6, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 13 + 2 ^ (13 + 1)) ^ 6 =
          ([49881, 56866, 31402, 43916, 25134, 182] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨7, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 14 + 2 ^ (14 + 1)) ^ 7 =
          ([18571, 32499, 3894, 1452, 56043, 48380, 8751] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨8, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 15 + 2 ^ (15 + 1)) ^ 8 =
          ([6561, 26244, 45927, 4967, 12321, 40154, 6966, 41626, 25] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨9, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 16 + 2 ^ (16 + 1)) ^ 9 =
          ([19683, 46075, 53230, 14982, 55251, 55263, 15009, 53253, 46085, 19685] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨10, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 17 + 2 ^ (17 + 1)) ^ 10 =
          ([59049, 1332, 12006, 64098, 28032, 55123, 50401, 52045, 60175, 23691, 46597, 922] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨9, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 18 + 2 ^ (18 + 1)) ^ 9 =
          ([19683, 53228, 65226, 40876, 49230, 3543, 22367, 37800, 46076, 46077, 13198, 1] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨12, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 19 + 2 ^ (19 + 1)) ^ 12 =
          ([7153, 31336, 2954, 48589, 57350, 57469, 14790, 29691, 43027, 8654, 36362, 16424, 52544, 40733, 49106, 129] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨9, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 20 + 2 ^ (20 + 1)) ^ 9 =
          ([19683, 16304, 60459, 51919, 37799, 55227, 31685, 32349, 55610, 44286, 46075, 52786, 4] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨10, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 21 + 2 ^ (21 + 1)) ^ 10 =
          ([59049, 21312, 54560, 41518, 3996, 27222, 50131, 17948, 19882, 63983, 47200, 26763, 8275, 39589, 3] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨11, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 22 + 2 ^ (22 + 1)) ^ 11 =
          ([46075, 62018, 55150, 19118, 805, 38136, 64513, 13249, 61656, 34316, 61446, 212, 48382, 46378, 56252, 53229, 10] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨12, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 23 + 2 ^ (23 + 1)) ^ 12 =
          ([7153, 42504, 45223, 52488, 25605, 52992, 57456, 36282, 14515, 4968, 58277, 12588, 44551, 413, 3068, 1485, 10730, 48924, 129] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨11, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 24 + 2 ^ (24 + 1)) ^ 11 =
          ([46075, 51458, 7611, 43757, 51092, 48640, 399, 64892, 57550, 52990, 37600, 31745, 202, 61118, 38058, 48073, 64285, 691] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨11, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 25 + 2 ^ (25 + 1)) ^ 11 =
          ([46075, 37378, 15223, 43956, 14930, 61446, 6381, 30656, 6623, 48924, 14387, 200, 51390, 48640, 21979, 9513, 30447, 40920, 21] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨14, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 26 + 2 ^ (26 + 1)) ^ 14 =
          ([64377, 30792, 63234, 16447, 40726, 25604, 15089, 24396, 25125, 6906, 56911, 49025, 39635, 58711, 24605, 64100, 51962, 54772, 25620, 7409, 61796, 657, 40951, 36791, 4] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨14, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 27 + 2 ^ (27 + 1)) ^ 14 =
          ([64377, 61512, 60932, 223, 31833, 8222, 57227, 62658, 13013, 24396, 37545, 24695, 27090, 56653, 7652, 50536, 5620, 54042, 24407, 35616, 16639, 40726, 57424, 58878, 9197, 1] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨17, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 28 + 2 ^ (28 + 1)) ^ 17 =
          ([34243, 14258, 44575, 41005, 55055, 58262, 9012, 37419, 53171, 38047, 43251, 29334, 53918, 8732, 18414, 4778, 42257, 38698, 8675, 63810, 59178, 23749, 20281, 14792, 28923, 13138, 3570, 28017, 57908, 45786, 10332, 123] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨14, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 29 + 2 ^ (29 + 1)) ^ 14 =
          ([64377, 49224, 47123, 3199, 50576, 1639, 58056, 49731, 54772, 12437, 13693, 31005, 5639, 23154, 33171, 7652, 2968, 22483, 12491, 30077, 51210, 25570, 5696, 15775, 64385, 56903, 4670] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨14, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 30 + 2 ^ (30 + 1)) ^ 14 =
          ([64377, 32840, 28711, 12543, 5696, 12703, 5696, 8863, 24396, 4509, 44966, 18110, 33246, 14549, 18861, 58482, 55325, 42515, 40623, 62658, 16853, 5696, 1183, 61796, 10137, 65392, 46992, 1167] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨13, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 31 + 2 ^ (31 + 1)) ^ 13 =
          ([21459, 32792, 8411, 32926, 25234, 16858, 46263, 4965, 8677, 11327, 27470, 29650, 18313, 47756, 9156, 50758, 19817, 10490, 63759, 28321, 52073, 18758, 60721, 7024, 5060, 40600, 194] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨14, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 32 + 2 ^ (32 + 1)) ^ 14 =
          ([64377, 72, 49310, 1021, 25603, 6641, 36876, 26565, 19489, 7519, 38979, 15038, 58469, 22557, 20011, 53867, 58470, 22557, 38981, 15038, 19491, 7519, 36877, 26565, 25603, 6641, 49310, 1021, 64377, 72] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)
    · refine ⟨15, by norm_num, ?_⟩
      have heq : (3 + 2 ^ 33 + 2 ^ (33 + 1)) ^ 15 =
          ([62059, 218, 26762, 6568, 46988, 26421, 57705, 10534, 18556, 63209, 42344, 2869, 32001, 9565, 54446, 52683, 43967, 39831, 62335, 10987, 50545, 26292, 24609, 29860, 62587, 19906, 30802, 44476, 19257, 3345, 33589, 31029, 109] : List ℕ).foldr (fun c acc => c + 2 ^ 16 * acc) 0 := by
        simp only [List.foldr_cons, List.foldr_nil]
        norm_num
      rw [heq, digits_two_foldr_pow 16 _ (by decide) (by decide)]
      exact Nat.odd_iff.mpr (by decide)

-- Complete proof for ALL weight-4 odd evil bases with y = 3 (mod 4) and y != 15
lemma all_mod4_eq3 {y : ℕ} (hmod : y % 4 = 3) (hsum : (Nat.digits 2 y).sum = 4) (hne15 : y ≠ 15) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
  obtain ⟨b, c, hb2, hbc, rfl⟩ := decomp_mod4_eq3 hmod hsum
  rcases eq_or_lt_of_le hb2 with rfl | hb3
  · have hc4 : 4 ≤ c := by
      by_contra h
      have hc3 : c = 3 := by omega
      subst hc3
      exact hne15 (by norm_num)
    exact case_b2 c hc4
  · by_cases hge : 2 * b ≤ c
    · exact case_c_ge_2b b c hb3 hge
    · by_cases hsub1 : c = 2 * b - 1
      · rw [hsub1]
        exact case_c_eq_2b_sub1 b hb3
      · by_cases hsub2 : c = 2 * b - 2
        · rw [hsub2]
          exact case_c_eq_2b_sub2 b hb3
        · by_cases hadd1 : c = b + 1
          · rw [hadd1]
            exact case_c_eq_b_add1 b hb3
          · exact case_middle b c (by omega) (by omega)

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
  have hmod8 : y % 8 = 1 ∨ y % 8 = 5 ∨ y % 4 = 3 := by
    rcases hy_odd with ⟨t, rfl⟩
    omega
  have hy_sol : ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
    rcases hmod8 with hm1 | hm5 | hm3
    · exact h2 y hm1 hysum
    · exact h1 y hm5 hysum
    · exact W4.all_mod4_eq3 hm3 hysum hy_ne15
  obtain ⟨m, hm, hod⟩ := hy_sol
  refine ⟨m, hm, ?_⟩
  rw [mul_pow, ← pow_mul, OMA.R_oeis_a178253_R1.W2.digits_two_pow_mul (pow_pos hy_pos m)]
  exact hod

end OMA.R_oeis_a178253_R1_H1_R1
