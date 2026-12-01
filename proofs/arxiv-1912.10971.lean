import OMAStatements.S_arxiv_1912_10971

open OMA.S_arxiv_1912_10971

private lemma abs_advance_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u w : Trace n} (h : ∀ x, |u x| ≤ w x) (x : Fin (n + 2) × Bool) :
    |advance r u x| ≤ advance r w x := by
  rcases x with ⟨i, second⟩
  by_cases h0 : i.val = 0
  · cases second <;> simp only [advance, h0, ↓reduceIte, Bool.false_eq_true]
    · simp
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1)]
      exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hr1)
  · by_cases h1 : i.val + 1 < n + 2
    · cases second <;> simp only [advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      · calc
          |(1 - r) * u (previous i, true) + r * u (⟨i.val + 1, h1⟩, false)|
              ≤ |(1 - r) * u (previous i, true)| + |r * u (⟨i.val + 1, h1⟩, false)| :=
                abs_add_le _ _
          _ = (1 - r) * |u (previous i, true)| + r * |u (⟨i.val + 1, h1⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_nonneg hr0]
          _ ≤ (1 - r) * w (previous i, true) + r * w (⟨i.val + 1, h1⟩, false) := by
              gcongr <;> exact h _
      · calc
          |r * u (previous i, true) + (1 - r) * u (⟨i.val + 1, h1⟩, false)|
              ≤ |r * u (previous i, true)| + |(1 - r) * u (⟨i.val + 1, h1⟩, false)| :=
                abs_add_le _ _
          _ = r * |u (previous i, true)| + (1 - r) * |u (⟨i.val + 1, h1⟩, false)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.mpr hr1)]
          _ ≤ r * w (previous i, true) + (1 - r) * w (⟨i.val + 1, h1⟩, false) := by
              gcongr <;> exact h _
    · cases second <;> simp only [advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1)]
        exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hr1)
      · simp

private lemma abs_power_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : Trace n} (hv : ∀ x, |v x| ≤ 1) (k : ℕ) (x : Fin (n + 2) × Bool) :
    |power r v k x| ≤ power r (ones n) k x := by
  induction k generalizing x with
  | zero => exact hv x
  | succ k ih => exact abs_advance_le hr0 hr1 ih x

private lemma power_ones_bounds {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) (x : Fin (n + 2) × Bool) :
    0 ≤ power r (ones n) k x ∧ power r (ones n) k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp [power, ones]
  | succ k ih =>
    rcases x with ⟨i, second⟩
    by_cases h0 : i.val = 0
    · cases second <;> simp only [power, advance, h0, ↓reduceIte, Bool.false_eq_true]
      · norm_num
      · have h := ih (⟨1, by omega⟩, false)
        constructor <;> nlinarith
    · by_cases h1 : i.val + 1 < n + 2
      · cases second <;>
            simp only [power, advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
        · have ha := ih (previous i, true)
          have hb := ih (⟨i.val + 1, h1⟩, false)
          constructor <;> nlinarith
        · have ha := ih (previous i, true)
          have hb := ih (⟨i.val + 1, h1⟩, false)
          constructor <;> nlinarith
      · cases second <;>
            simp only [power, advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
        · have h := ih (previous i, true)
          constructor <;> nlinarith
        · norm_num

private lemma power_ones_eq_one_iff {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ (i : Fin (n + 2)) (second : Bool),
      power r (ones n) k (i, second) = 1 ↔ k ≤ i.val ∧ i.val + k ≤ n + 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro i second
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · by_cases h0 : i.val = 0
      · cases second <;> simp only [power, advance, ones, h0, ↓reduceIte, Bool.false_eq_true]
        · constructor
          · intro h
            norm_num at h
          · omega
        · constructor
          · intro h
            linarith
          · omega
      · by_cases h1 : i.val + 1 < n + 2
        · cases second <;>
              simp only [power, advance, ones, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          · constructor
            · intro _
              omega
            · intro _
              ring
          · constructor
            · intro _
              omega
            · intro _
              ring
        · cases second <;>
              simp only [power, advance, ones, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          · constructor
            · intro h
              linarith
            · omega
          · constructor
            · intro h
              norm_num at h
            · omega
    · have hbound := power_ones_bounds (n := n) hr0.le hr1.le k
      by_cases h0 : i.val = 0
      · cases second <;> simp only [power, advance, h0, ↓reduceIte, Bool.false_eq_true]
        · constructor
          · intro h
            norm_num at h
          · omega
        · have hb := hbound (⟨1, by omega⟩, false)
          constructor
          · intro h
            nlinarith
          · omega
      · by_cases h1 : i.val + 1 < n + 2
        · have ha := hbound (previous i, true)
          have hb := hbound (⟨i.val + 1, h1⟩, false)
          have iha := ih hk_pos (previous i) true
          have ihb := ih hk_pos ⟨i.val + 1, h1⟩ false
          cases second <;>
              simp only [power, advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          · have hcomb :
                (1 - r) * power r (ones n) k (previous i, true) +
                  r * power r (ones n) k (⟨i.val + 1, h1⟩, false) = 1 ↔
                power r (ones n) k (previous i, true) = 1 ∧
                  power r (ones n) k (⟨i.val + 1, h1⟩, false) = 1 := by
              constructor
              · intro h
                constructor <;> nlinarith
              · rintro ⟨ha1, hb1⟩
                rw [ha1, hb1]
                ring
            rw [hcomb, iha, ihb]
            simp only [previous]
            omega
          · have hcomb :
                r * power r (ones n) k (previous i, true) +
                  (1 - r) * power r (ones n) k (⟨i.val + 1, h1⟩, false) = 1 ↔
                power r (ones n) k (previous i, true) = 1 ∧
                  power r (ones n) k (⟨i.val + 1, h1⟩, false) = 1 := by
              constructor
              · intro h
                constructor <;> nlinarith
              · rintro ⟨ha1, hb1⟩
                rw [ha1, hb1]
                ring
            rw [hcomb, iha, ihb]
            simp only [previous]
            omega
        · cases second <;>
              simp only [power, advance, h0, h1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
          · have ha := hbound (previous i, true)
            constructor
            · intro h
              nlinarith
            · omega
          · constructor
            · intro h
              norm_num at h
            · omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971.main := by
  intro n r hr0 hr1 k
  have hones_norm : ‖ones n‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    simp [ones]
  have hs_le : ‖power r (ones n) k‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have hb := power_ones_bounds hr0.le hr1.le k x
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  refine ⟨⟨⟨ones n, hones_norm, rfl⟩, ?_⟩, hs_le, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro x
    have hv_all : ∀ y, |v y| ≤ 1 := fun y => by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v y).trans hv
    calc
      ‖power r v k x‖ = |power r v k x| := Real.norm_eq_abs _
      _ ≤ power r (ones n) k x := abs_power_le hr0.le hr1.le hv_all k x
      _ = ‖power r (ones n) k x‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (power_ones_bounds hr0.le hr1.le k x).1]
      _ ≤ ‖power r (ones n) k‖ := norm_le_pi_norm _ x
  · rw [pi_norm_lt_iff zero_lt_one]
    have hlt_iff :
        (∀ x : Fin (n + 2) × Bool, ‖power r (ones n) k x‖ < 1) ↔
        ∀ x : Fin (n + 2) × Bool, power r (ones n) k x ≠ 1 := by
      refine forall_congr' fun x => ?_
      have hb := power_ones_bounds hr0.le hr1.le k x
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hb.2 h⟩
    rw [hlt_iff]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · constructor
      · intro h
        exfalso
        exact h (⟨0, by omega⟩, true) rfl
      · intro h
        omega
    · constructor
      · intro h
        by_contra hlt
        have h2 : k + k ≤ n + 1 := by omega
        have heq := (power_ones_eq_one_iff hr0 hr1 k hk_pos ⟨k, by omega⟩ true).2 ⟨le_rfl, h2⟩
        exact h (⟨k, by omega⟩, true) heq
      · intro hk ⟨i, second⟩ heq
        have hcond := (power_ones_eq_one_iff hr0 hr1 k hk_pos i second).1 heq
        omega
