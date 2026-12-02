import OMAStatements.S_mo_446017
import Mathlib

noncomputable def OMA.W286.bs (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n + 2 => (K * OMA.W286.bs K t n + 2 * OMA.W286.bs K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  set b := OMA.W286.bs K t with hb
  have b0 : b 0 = 1 := rfl
  have b1 : b 1 = t := rfl
  have brec : ∀ n : ℕ, b (n + 2) = (K * b n + 2 * b (n + 1)) / (((n : ℝ) + 3) * (n + 2)) :=
    fun n => rfl
  have bpos2 : ∀ n, 0 < b n ∧ 0 < b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [b0]; norm_num, by rw [b1]; exact ht⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, brec]
      apply div_pos
      · nlinarith [ih.1, ih.2]
      · positivity
  have bpos : ∀ n, 0 < b n := fun n => (bpos2 n).1
  set M := K + 2 * t + 2 with hM
  have hM2 : 2 ≤ M := by rw [hM]; linarith
  have bbd2 : ∀ n, b n ≤ M ^ n / ((n + 1).factorial : ℝ) ∧
      b (n + 1) ≤ M ^ (n + 1) / ((n + 1 + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [b0]; norm_num, ?_⟩
      rw [b1]
      norm_num [Nat.factorial]
      linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h1, h2⟩ := ih
      rw [show n + 1 + 1 = n + 2 by ring, brec]
      have hF : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      set F := ((n + 1).factorial : ℝ) with hFdef
      have e2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * F := by
        rw [hFdef, Nat.factorial_succ (n + 1)]; push_cast; ring
      have e3 : ((n + 2 + 1).factorial : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * F := by
        rw [Nat.factorial_succ (n + 2), Nat.cast_mul, e2]; push_cast; ring
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      rw [e2] at h2
      rw [e3]
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [le_div_iff₀ hF] at h1
      rw [le_div_iff₀ (by positivity)] at h2
      have hb1 : 0 < b (n + 1) := bpos _
      have hb0 : 0 < b n := bpos _
      have hMn : 0 < M ^ n := by positivity
      have key : (K * b n + 2 * b (n + 1)) * F ≤ M ^ (n + 2) := by
        have s1 : K * (b n * F) ≤ K * M ^ n := mul_le_mul_of_nonneg_left h1 hK
        have s2 : 2 * (b (n + 1) * F) ≤ M ^ (n + 1) := by
          have : 2 * (b (n + 1) * F) ≤ ((n : ℝ) + 2) * (b (n + 1) * F) :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
              (by positivity)
          linarith
        have s3 : K * M ^ n + M ^ (n + 1) ≤ M ^ (n + 2) := by
          have : M ^ (n + 2) - M ^ (n + 1) - K * M ^ n = M ^ n * (M * (M - 1) - K) := by ring
          have : 0 ≤ M * (M - 1) - K := by nlinarith
          nlinarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (K * b n + 2 * b (n + 1)) * (((n : ℝ) + 3) * ((n : ℝ) + 2) * F) =
          ((K * b n + 2 * b (n + 1)) * F) * (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right key (by positivity)
  refine ⟨fun n => (-1) ^ n * b n, by simp [b0], by simp [b1], ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only
    rw [brec]
    have hD : ((n : ℝ) + 3) * (n + 2) ≠ 0 := by positivity
    field_simp
    ring
  · intro n
    simp only
    have : (-1 : ℝ) ^ n * ((-1) ^ n * b n) = b n := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [this]; exact bpos n
  · intro n
    simp only
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (bpos n)]
    exact (bbd2 n).1
  · have habs : ∀ n, |(-1 : ℝ) ^ n * b n| = b n := by
      intro n
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (bpos n)]
    simp only [habs]
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (Real.rpow_nonneg (bpos n).le _), ?_⟩
    intro ε hε
    have hT := FloorSemiring.tendsto_pow_div_factorial_atTop (M / ε)
    have hev := (tendsto_order.1 hT).2 1 one_pos
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hbn : b n < ε ^ n := by
      have h1 := (bbd2 n).1
      have hle : M ^ n / ((n + 1).factorial : ℝ) ≤ M ^ n / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hfac
        exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      rw [div_pow, div_div, div_lt_one (by positivity)] at hn
      have h3 : M ^ n / (n.factorial : ℝ) < ε ^ n := by
        rw [div_lt_iff₀ hfac]; linarith
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    calc b n ^ ((n : ℝ)⁻¹) < (ε ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (bpos n).le hbn (inv_pos.mpr (by positivity))
      _ = ε := Real.pow_rpow_inv_natCast hε.le (by exact_mod_cast hn0)
  · simp only
    rw [show (2 : ℕ) = 0 + 2 from rfl, brec, b0, b1]
    have h6 : (K * 1 + 2 * t) / ((((0 : ℕ) : ℝ) + 3) * (((0 : ℕ) : ℝ) + 2)) = (K + 2 * t) / 6 := by
      push_cast; ring
    have : (0 : ℝ) < K + 2 * t := by linarith
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ht]
    rw [h6, abs_of_pos (by positivity)]
    field_simp

