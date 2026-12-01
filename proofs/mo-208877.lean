import OMAStatements.S_mo_208877
import Mathlib

open OMA.S_mo_208877

private def joinB {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) : Fin (a+b) → Bool := Fin.addCases x y

private theorem join_eval {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) (z : ℂ) :
    evalSign (joinB x y) z = evalSign x z + z^a * evalSign y z := by
  simp only [evalSign, Fin.sum_univ_add, joinB, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd, pow_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem neg_eval {a : ℕ} (x : Fin a → Bool) (z : ℂ) :
    evalSign (fun i => !(x i)) z = -evalSign x z := by
  unfold evalSign
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change sign (!(x i)) * z ^ (i : ℕ) = -(sign (x i) * z ^ (i : ℕ))
  cases x i <;> simp [sign]

private theorem dyad (k : ℕ) : ∃ x y : Fin (2^k) → Bool, ∀ z : ℂ, ‖z‖ = 1 →
    ‖evalSign x z‖^2 + ‖evalSign y z‖^2 = 2 * ((2^k : ℕ) : ℝ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => true, fun _ => true, ?_⟩
    intro z _
    norm_num [evalSign, sign, Fin.sum_univ_one]
  | succ k ih =>
    obtain ⟨x,y,h⟩ := ih
    rw [pow_succ, Nat.mul_two]
    refine ⟨joinB x y, joinB x (fun i => !(y i)), ?_⟩
    intro z hz
    rw [join_eval, join_eval, neg_eval, mul_neg, ← sub_eq_add_neg]
    have H := parallelogram_law_with_norm_mul ℂ (evalSign x z) (z^(2^k) * evalSign y z)
    rw [norm_mul, norm_pow, hz, one_pow, one_mul] at H
    push_cast
    have H' := h z hz
    push_cast at H'
    nlinarith

private theorem center (n : ℕ) : ∃ x : Fin n → Bool, ∀ z : ℂ, ‖z‖ = 1 → ‖evalSign x z‖ ≤ 4 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ => true, by simp [evalSign]⟩
    let b := 2 ^ Nat.log 2 n
    let m := n-b
    have hb : 0 < b := pow_pos (by decide) _
    have hbn : b ≤ n := Nat.pow_log_le_self 2 hn
    have hl : n < b*2 := by simpa [b, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hm : m < n := by dsimp [m]; omega
    have hmb : m ≤ b := by dsimp [m]; omega
    have he : b+m=n := by dsimp [m]; omega
    obtain ⟨x,y,hxy⟩ := dyad (Nat.log 2 n)
    obtain ⟨w,hw⟩ := ih m hm
    generalize hn' : n = N
    rw [← hn', ← he]
    refine ⟨joinB x w, ?_⟩
    intro z hz
    rw [join_eval]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    have A : ‖evalSign x z‖^2 + ‖evalSign y z‖^2 = 2 * (b : ℝ) := hxy z hz
    have B := Real.sq_sqrt (Nat.cast_nonneg b)
    have C := Real.sq_sqrt (Nat.cast_nonneg m)
    have D := Real.sq_sqrt (Nat.cast_nonneg (b+m))
    push_cast at D ⊢
    have E : Real.sqrt (m : ℝ) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmb)
    have F : ‖evalSign x z‖ ≤ (3/2 : ℝ)*Real.sqrt b := by nlinarith [sq_nonneg (‖evalSign y z‖), Real.sqrt_nonneg (b : ℝ), norm_nonneg (evalSign x z)]
    have G : Real.sqrt (m : ℝ) * Real.sqrt b ≤ (b : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right E (Real.sqrt_nonneg (b : ℝ))]
    apply (add_le_add F (hw z hz)).trans
    nlinarith [Real.sqrt_nonneg ((b : ℝ)+m), Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (b : ℝ)]

private def flipSign {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then !(x i) else x i

private theorem perturb {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) (z : ℂ) (hz : ‖z‖=1) :
    ‖evalSign (flipSign x s) z - evalSign x z‖ ≤ 2 * s.card := by
  simp only [evalSign, ← Finset.sum_sub_distrib, ← sub_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, (if i ∈ s then (2:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      by_cases hi : i ∈ s <;> cases H : x i <;> norm_num [flipSign, hi, H, sign, ← Complex.ofReal_sub, ← Complex.ofReal_one]
    _ = _ := by simp [Finset.sum_ite_mem, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  classical
  intro n hn r hr
  obtain ⟨x,hx⟩ := center n
  unfold smallBall
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show n.choose r ≤ _ from by
    have eqc : ((Finset.univ : Finset (Fin n)).powersetCard r).card = n.choose r := by simp
    rw [← eqc]
    apply Finset.card_le_card_of_injOn (flipSign x)
    · intro s hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      let z := Complex.exp (-2 * Real.pi * Complex.I / n) ^ (j : ℕ)
      have hz : ‖z‖ = 1 := by simp [z, norm_pow, Complex.norm_exp, Complex.div_re, Complex.mul_re]
      change ‖evalSign (flipSign x s) z‖ ≤ _
      have H := perturb x s z hz
      have hs' := (Finset.mem_powersetCard.mp hs).2
      rw [hs'] at H
      have L := norm_add_le (evalSign (flipSign x s) z - evalSign x z) (evalSign x z)
      rw [sub_add_cancel] at L
      linarith [hx z hz]
    · intro a ha b hb hab
      ext i
      have H := congrFun hab i
      by_cases A : i ∈ a <;> by_cases B : i ∈ b <;> simp_all [flipSign])
