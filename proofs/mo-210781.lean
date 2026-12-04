import OMAStatements.S_mo_210781

/-!
# Proof of `mo-210781`: Sharp visibility threshold in a prime orchard

The observer sits at `(2, 2)` and looks into the northeast quadrant (`a, b ≥ 0`, `a + b > 0`).
Trees stand at `(p, q)` with `p, q` prime and `(p, q) ≠ (2, 2)`, at relative coordinates
`(x, y) = (p - 2, q - 2)`.

* **Necessity (`→`)**:
  - Any blocking tree has `p ≥ 3` or `q ≥ 3`, so `1 ≤ (p - 2)^2 + (q - 2)^2 ≤ R^2`, giving `1 ≤ R`.
  - If `R^2 < 2`, the only trees inside radius `R` are `(3, 2)` and `(2, 3)`, both at squared
    distance `≥ 1 / 2` from the diagonal ray `(1, 1)`, forcing `1 ≤ 2 * ε^2`.
  - If `2 ≤ R^2`, consider the ray `(2, 1)`. For any primes `p, q` with `(p, q) ≠ (2, 2)`, the
    integer `d = (p - 2) - 2(q - 2)` is nonzero (otherwise `p = 2(q - 1)` forces `p = 2` and
    `q = 2`). Hence `5 * ((x - 2t)^2 + (y - t)^2) = d^2 + (2x + y - 5t)^2 ≥ 1`, forcing
    `1 ≤ 5 * ε^2`.
* **Sufficiency (`←`)**:
  - When `1 ≤ R` and `1 ≤ 2 * ε^2`, every ray is blocked within squared distance `1 / 2` by
    either `(3, 2)` (when `b ≤ a`) or `(2, 3)` (when `a ≤ b`).
  - When `2 ≤ R^2` and `1 ≤ 5 * ε^2`, every ray is blocked within squared distance `1 / 5` by
    `(3, 2)` (when `2b ≤ a`), `(2, 3)` (when `2a ≤ b`), or `(3, 3)` (when `a < 2b` and `b < 2a`,
    since `a^2 + b^2 - 5(a - b)^2 = 2(2b - a)(2a - b) ≥ 0`).
-/

private lemma block_at_32 {R ε a b : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (hpos : 0 < a + b)
    (hb : 0 ≤ b) (hcond : b ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
      ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2 ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
        (((p : ℝ) - 2) - t * a) ^ 2 + (((q : ℝ) - 2) - t * b) ^ 2 ≤ ε ^ 2 := by
  have hden : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_pos_of_pos hpos]
  have hRsq : 1 ≤ R ^ 2 := by nlinarith
  refine ⟨3, 2, by norm_num, by norm_num, Or.inl (by norm_num),
    by calc (((3 : ℕ) : ℝ) - 2) ^ 2 + (((2 : ℕ) : ℝ) - 2) ^ 2 = 1 := by norm_num
          _ ≤ R ^ 2 := hRsq,
    a / (a ^ 2 + b ^ 2), div_nonneg ha hden.le, ?_, ?_⟩
  · have hsq : (a / (a ^ 2 + b ^ 2) * a) ^ 2 + (a / (a ^ 2 + b ^ 2) * b) ^ 2 =
        a ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
    rw [hsq, div_le_iff₀ hden]
    nlinarith [sq_nonneg b, hRsq]
  · have hdist : (((3 : ℕ) : ℝ) - 2 - a / (a ^ 2 + b ^ 2) * a) ^ 2 +
        (((2 : ℕ) : ℝ) - 2 - a / (a ^ 2 + b ^ 2) * b) ^ 2 = b ^ 2 / (a ^ 2 + b ^ 2) := by
      norm_num; field_simp; ring
    rw [hdist, div_le_iff₀ hden]
    exact hcond

private lemma block_at_23 {R ε a b : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (hpos : 0 < a + b)
    (hb : 0 ≤ b) (hcond : a ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
      ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2 ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
        (((p : ℝ) - 2) - t * a) ^ 2 + (((q : ℝ) - 2) - t * b) ^ 2 ≤ ε ^ 2 := by
  have hden : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_pos_of_pos hpos]
  have hRsq : 1 ≤ R ^ 2 := by nlinarith
  refine ⟨2, 3, by norm_num, by norm_num, Or.inr (by norm_num),
    by calc (((2 : ℕ) : ℝ) - 2) ^ 2 + (((3 : ℕ) : ℝ) - 2) ^ 2 = 1 := by norm_num
          _ ≤ R ^ 2 := hRsq,
    b / (a ^ 2 + b ^ 2), div_nonneg hb hden.le, ?_, ?_⟩
  · have hsq : (b / (a ^ 2 + b ^ 2) * a) ^ 2 + (b / (a ^ 2 + b ^ 2) * b) ^ 2 =
        b ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
    rw [hsq, div_le_iff₀ hden]
    nlinarith [sq_nonneg a, hRsq]
  · have hdist : (((2 : ℕ) : ℝ) - 2 - b / (a ^ 2 + b ^ 2) * a) ^ 2 +
        (((3 : ℕ) : ℝ) - 2 - b / (a ^ 2 + b ^ 2) * b) ^ 2 = a ^ 2 / (a ^ 2 + b ^ 2) := by
      norm_num; field_simp; ring
    rw [hdist, div_le_iff₀ hden]
    exact hcond

private lemma block_at_33 {R ε a b : ℝ} (hR2 : 2 ≤ R ^ 2) (ha : 0 ≤ a) (hpos : 0 < a + b)
    (hb : 0 ≤ b) (hcond : (a - b) ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
      ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2 ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
        (((p : ℝ) - 2) - t * a) ^ 2 + (((q : ℝ) - 2) - t * b) ^ 2 ≤ ε ^ 2 := by
  have hden : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b), sq_pos_of_pos hpos]
  refine ⟨3, 3, by norm_num, by norm_num, Or.inl (by norm_num),
    by calc (((3 : ℕ) : ℝ) - 2) ^ 2 + (((3 : ℕ) : ℝ) - 2) ^ 2 = 2 := by norm_num
          _ ≤ R ^ 2 := hR2,
    (a + b) / (a ^ 2 + b ^ 2), div_nonneg (by linarith) hden.le, ?_, ?_⟩
  · have hsq : ((a + b) / (a ^ 2 + b ^ 2) * a) ^ 2 + ((a + b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
        (a + b) ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp
    rw [hsq, div_le_iff₀ hden]
    nlinarith [sq_nonneg (a - b)]
  · have hdist : (((3 : ℕ) : ℝ) - 2 - (a + b) / (a ^ 2 + b ^ 2) * a) ^ 2 +
        (((3 : ℕ) : ℝ) - 2 - (a + b) / (a ^ 2 + b ^ 2) * b) ^ 2 =
        (a - b) ^ 2 / (a ^ 2 + b ^ 2) := by
      norm_num; field_simp; ring
    rw [hdist, div_le_iff₀ hden]
    exact hcond

theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR0 hε0
  constructor
  · intro hB
    have hR1 : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hne, hRpq, _⟩ := hB 1 0 (by norm_num) (by norm_num) (by norm_num)
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have h1 : (1 : ℝ) ≤ ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 := by
        rcases hne with hpne | hqne
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          nlinarith [sq_nonneg ((q : ℝ) - 2)]
        · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
      nlinarith
    refine ⟨hR1, ?_⟩
    split_ifs with hR2
    · obtain ⟨p, q, hp, hq, hne, hRpq, t, _, _, hdist⟩ :=
        hB 1 1 (by norm_num) (by norm_num) (by norm_num)
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hplt4 : p < 4 := by
        by_contra hge
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
        nlinarith [sq_nonneg ((q : ℝ) - 2)]
      have hqlt4 : q < 4 := by
        by_contra hge
        have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 4 ≤ q by omega)
        nlinarith [sq_nonneg ((p : ℝ) - 2)]
      have hcases : (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3) := by
        have hnot33 : ¬ (p = 3 ∧ q = 3) := by
          rintro ⟨rfl, rfl⟩
          norm_num at hRpq
          linarith
        omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num at hdist; nlinarith [sq_nonneg (2 * t - 1)]
      · norm_num at hdist; nlinarith [sq_nonneg (2 * t - 1)]
    · obtain ⟨p, q, hp, hq, hne, _, t, _, _, hdist⟩ :=
        hB 2 1 (by norm_num) (by norm_num) (by norm_num)
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hd_ne : ((p : ℤ) - 2) - 2 * ((q : ℤ) - 2) ≠ 0 := by
        intro hd
        have heq : p = 2 * (q - 1) := by omega
        have h2dvd : 2 ∣ p := ⟨q - 1, heq⟩
        have hp_eq : p = 2 := (((Nat.dvd_prime hp).mp h2dvd).resolve_left (by norm_num)).symm
        omega
      have hd_sq : (1 : ℤ) ≤ (((p : ℤ) - 2) - 2 * ((q : ℤ) - 2)) ^ 2 := by
        have h1 : 1 ≤ ((p : ℤ) - 2) - 2 * ((q : ℤ) - 2) ∨
            ((p : ℤ) - 2) - 2 * ((q : ℤ) - 2) ≤ -1 := by omega
        rcases h1 with h | h <;> nlinarith
      have hd_real : (1 : ℝ) ≤ (((p : ℝ) - 2) - 2 * ((q : ℝ) - 2)) ^ 2 := by
        exact_mod_cast hd_sq
      nlinarith [sq_nonneg (2 * ((p : ℝ) - 2) + ((q : ℝ) - 2) - 5 * t)]
  · rintro ⟨hR1, hε⟩ a b ha hb hpos
    split_ifs at hε with hR2
    · by_cases hba : b ≤ a
      · exact block_at_32 hR1 ha hpos hb (by nlinarith)
      · exact block_at_23 hR1 ha hpos hb (by nlinarith)
    · have hR2' : 2 ≤ R ^ 2 := not_lt.mp hR2
      by_cases h1 : 2 * b ≤ a
      · exact block_at_32 hR1 ha hpos hb (by nlinarith)
      · by_cases h2 : 2 * a ≤ b
        · exact block_at_23 hR1 ha hpos hb (by nlinarith)
        · have h5 : 5 * (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
            have hprod : 0 ≤ (2 * b - a) * (2 * a - b) :=
              mul_nonneg (by linarith) (by linarith)
            nlinarith
          exact block_at_33 hR2' ha hpos hb (by nlinarith)
