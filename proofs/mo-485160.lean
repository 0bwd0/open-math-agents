import OMAStatements.S_mo_485160
import Mathlib

namespace OMA.S_mo_485160.Sol

lemma key (k : ℕ) : summand (k + 1) = 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
  induction k with
  | zero =>
    simp [summand, hypTerm, dfact, Nat.factorial]
    norm_num
  | succ k ih =>
    rw [hypTerm, ← mul_assoc, ← ih]
    have h1 : 2 * (k + 1 + 1) - 2 = 2 * k + 2 := by omega
    have h2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have h3 : 3 * (k + 1 + 1) = (3 * k + 3) + 3 := by ring
    have h4 : 3 * (k + 1) = 3 * k + 3 := by ring
    simp only [summand, h1, h2, h3, h4]
    rw [dfact, Nat.factorial_succ (3 * k + 3 + 2), Nat.factorial_succ (3 * k + 3 + 1),
      Nat.factorial_succ (3 * k + 3), Nat.factorial_succ (k + 1)]
    have hf : (0 : ℝ) < ((3 * k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hd : (0 : ℝ) < (dfact (2 * k) : ℝ) := by
      have : 0 < dfact (2 * k) := by
        have : ∀ m, 0 < dfact m := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            match m, ihm with
            | 0, _ => simp [dfact]
            | 1, _ => simp [dfact]
            | m + 2, ihm => simp only [dfact]; exact Nat.mul_pos (by omega) (ihm m (by omega))
        exact this _
      exact_mod_cast this
    have hk : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    push_cast
    field_simp
    ring

lemma nonneg (k : ℕ) : 0 ≤ hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
  induction k with
  | zero => simp [hypTerm]
  | succ k ih =>
    rw [hypTerm]
    apply mul_nonneg ih
    positivity

lemma bound (k : ℕ) : hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [hypTerm]
  | succ k ih =>
    rw [hypTerm, pow_succ]
    have hr : ((1 + (k : ℝ)) * (2 + k) * (2 + k) * (1 / 27)) /
        ((4 / 3 + k) * (5 / 3 + k) * ((k : ℝ) + 1)) ≤ 1 / 2 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
    have hr0 : 0 ≤ ((1 + (k : ℝ)) * (2 + k) * (2 + k) * (1 / 27)) /
        ((4 / 3 + k) * (5 / 3 + k) * ((k : ℝ) + 1)) := by positivity
    calc _ ≤ (1 / 2 : ℝ) ^ k * (((1 + (k : ℝ)) * (2 + k) * (2 + k) * (1 / 27)) /
        ((4 / 3 + k) * (5 / 3 + k) * ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_right ih hr0
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end OMA.S_mo_485160.Sol

theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have hs : Summable (OMA.S_mo_485160.hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27)) :=
    Summable.of_nonneg_of_le OMA.S_mo_485160.Sol.nonneg OMA.S_mo_485160.Sol.bound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have := hs.hasSum.mul_left (2 / 3)
  have hf : (fun k : ℕ => OMA.S_mo_485160.summand (k + 1)) =
      fun i => 2 / 3 * OMA.S_mo_485160.hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) i := by
    funext k
    exact OMA.S_mo_485160.Sol.key k
  rw [hf]
  exact this
