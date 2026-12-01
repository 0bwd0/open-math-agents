import OMAStatements.S_mo_496999
import Mathlib
open OMA.S_mo_496999
private lemma rp (n : ℕ) : 0 ≤ R n := by unfold R; positivity
private lemma rm {i n : ℕ} (h : i ≤ n) : R i ≤ R n := by
  unfold R
  apply (sq_le_sq₀ (by positivity) (by positivity)).2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have : (i:ℝ) ≤ n := by exact_mod_cast h
  nlinarith
private lemma hp (n : ℕ) : 0 ≤ H n := by
  induction n with
  | zero => norm_num [H]
  | succ n ih => exact mul_nonneg (rp n) ih
private lemma hu (n : ℕ) : H n ≤ 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [H]
  | succ n ih =>
    rw [H]
    calc
      _ ≤ R n * (1/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left ih (rp n)
      _ ≤ _ := by
        unfold R
        push_cast
        field_simp
        nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
private lemma bu (n : ℕ) : B n ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [B]
  | succ n ih =>
    rw [B]; push_cast
    apply le_trans (add_le_add_left ih _)
    field_simp
    nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
private lemma de (n : ℕ) : D n = H (n+1)*B (n+1) - ∑ i ∈ Finset.range n, H (n-i)*D i := by
  rw [D, Fin.sum_univ_eq_sum_range (fun i => H (n-i)*D i) n]
private lemma dp (n : ℕ) : 0 ≤ D n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [de, H, R, B]
    | succ n =>
      rw [de, Finset.sum_range_succ, show n+1-n = 1 by omega]
      have he := de n
      have hs : (∑ i ∈ Finset.range n, H (n+1-i)*D i) ≤ R (n+1) * ∑ i ∈ Finset.range n, H (n-i)*D i := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show n+1-i = (n-i)+1 by omega, H]
        have h := mul_le_mul_of_nonneg_right (rm (show n-i ≤ n+1 by omega)) (hp (n-i))
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (ih i (by omega))
      have ht : H 1 * D n ≤ R (n+1)*D n := by
        simpa [H] using mul_le_mul_of_nonneg_right (rm (show 0 ≤ n+1 by omega)) (ih n (by omega))
      have hb : B (n+1) ≤ B (n+1+1) := le_add_of_nonneg_right (by change 0 ≤ 1/((2*((n+1:ℕ):ℝ)+2)*(2*((n+1:ℕ):ℝ)+1)); positivity)
      have hv := mul_le_mul_of_nonneg_left hb (hp (n+1+1))
      rw [show H (n+1+1) = R (n+1)*H (n+1) by rfl] at hv ⊢
      nlinarith [mul_le_mul_of_nonneg_left (le_of_eq he) (rp (n+1)), mul_le_mul_of_nonneg_left (le_of_eq he.symm) (rp (n+1))]
private lemma du (n : ℕ) : ((n:ℝ)+1)*D n ≤ 1 := by
  have hs : 0 ≤ ∑ i ∈ Finset.range n, H (n-i)*D i := Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (dp _)
  have hb : B (n+1) ≤ 1 := by have := bu (n+1); linarith [show 0 ≤ 1/(((n+1:ℕ):ℝ)+1) by positivity]
  have h := mul_le_mul_of_nonneg_left hb (hp (n+1))
  have hv := hu (n+1)
  have hh : D n ≤ 1/(((n+1:ℕ):ℝ)+1) := by linarith [de n]
  have := (le_div_iff₀ (by positivity : 0 < (((n+1:ℕ):ℝ)+1))).1 hh
  push_cast at this
  nlinarith [dp n]
private lemma eb (n : ℕ) : 0 ≤ E n ∧ E n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [E]
    | succ n =>
      rw [E]; constructor
      · apply div_nonneg _ (by positivity); apply Finset.sum_nonneg; intro i _
        exact mul_nonneg (mul_nonneg (by positivity) (dp _)) (ih _ i.isLt).1
      · apply (div_le_iff₀ (by positivity)).2
        calc
          _ ≤ ∑ _i : Fin (n+1), (1:ℝ) := by
            apply Finset.sum_le_sum; intro i _
            simpa using mul_le_mul (du (n-i.val)) (ih _ i.isLt).2 (ih _ i.isLt).1 zero_le_one
          _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_496999.main := by
  intro n hn
  unfold a
  split_ifs with h
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (eb _).1)]
    have he := mul_le_mul_of_nonneg_left (eb (n/4)).2 (show (0:ℝ) ≤ 16^(n/4) by positivity)
    have hn' : n = 4*(n/4)+1 := by omega
    calc
      _ ≤ (16:ℝ)^(n/4) := by simpa using he
      _ ≤ 2^n := by nth_rw 2 [hn']; rw [pow_succ, pow_mul]; norm_num
  · simp
