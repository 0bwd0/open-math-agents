import OMAStatements.S_mo_26166
import Mathlib

namespace OMA.P_mo_26166
open OMA.S_mo_26166

theorem exists_lt (n : Nat) (i j : Fin n) (h : i ≠ j) : ∃ r : Ranking n, r i < r j := by
  by_cases hij : i < j
  · exact ⟨1, by simpa using hij⟩
  · refine ⟨Equiv.swap i j, ?_⟩
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact lt_of_le_of_ne (not_lt.1 hij) (fun e => h e.symm)

theorem prob_pos (n : Nat) (w : Weight n) (hw : ∀ r, 0 < w r) (i j : Fin n) : 0 < prob n w i j := by
  unfold prob
  split_ifs with h
  · norm_num
  · obtain ⟨r, hr⟩ := exists_lt n i j h
    exact Finset.sum_pos (fun r _ => hw r) ⟨r, by simp [hr]⟩

theorem prob_le (n : Nat) (w : Weight n) (hw : admissible n w) (i j : Fin n) : prob n w i j ≤ 1 := by
  unfold prob
  split_ifs with h
  · norm_num
  · rw [← hw.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ => (hw.1 r).le)

theorem prob_add (n : Nat) (w : Weight n) (hw : admissible n w) (i j : Fin n) :
    prob n w i j + prob n w j i = 1 := by
  unfold prob
  by_cases h : i = j
  · subst h; simp; norm_num
  · rw [if_neg h, if_neg (Ne.symm h), ← hw.2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Ranking n => r i < r j)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have : r i ≠ r j := fun e => h (r.injective e)
    constructor
    · intro h1; exact h1.le
    · intro h1; exact lt_of_le_of_ne h1 (Ne.symm this)

theorem prob_sum (n : Nat) (w : Weight n) (i j : Fin n) (h : i ≠ j) :
    prob n w i j = Finset.univ.sum (fun r : Ranking n => if r i < r j then w r else 0) := by
  unfold prob
  rw [if_neg h, Finset.sum_filter]

theorem prob_tri (n : Nat) (w : Weight n) (hw : admissible n w) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  rw [prob_sum n w i j hij, prob_sum n w j k hjk, prob_sum n w k i hki,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have key : ∀ r : Ranking n, w r ≤ ((if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
      (if r k < r i then w r else 0)) ∧ ((if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
      (if r k < r i then w r else 0)) ≤ 2 * w r := by
    intro r
    have p := hw.1 r
    have a1 : (r i : ℕ) ≠ r j := fun e => hij (r.injective (Fin.ext e))
    have a2 : (r j : ℕ) ≠ r k := fun e => hjk (r.injective (Fin.ext e))
    have a3 : (r k : ℕ) ≠ r i := fun e => hki (r.injective (Fin.ext e))
    simp only [Fin.lt_def]
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> first
      | (exfalso; omega)
      | (constructor <;> linarith)
  constructor
  · rw [← hw.2]; exact Finset.sum_le_sum (fun r _ => (key r).1)
  · calc _ ≤ Finset.univ.sum (fun r : Ranking n => 2 * w r) := Finset.sum_le_sum (fun r _ => (key r).2)
      _ = 2 := by rw [← Finset.mul_sum, hw.2]; norm_num

theorem logmid (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', show 2 * Real.log ((a + b) / 2) = Real.log (((a + b) / 2) ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.log_le_log (mul_pos ha hb) (by nlinarith [sq_nonneg (a - b)])

theorem logmid_lt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log a + Real.log b < 2 * Real.log ((a + b) / 2) := by
  rw [← Real.log_mul ha.ne' hb.ne', show 2 * Real.log ((a + b) / 2) = Real.log (((a + b) / 2) ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.log_lt_log (mul_pos ha hb) (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hab)])

noncomputable def S (n : Nat) (W : Fin n -> Fin n -> Nat) (x : Weight n) : ℝ :=
  Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
    if i = j then 0 else (W i j : Real) * Real.log (prob n x i j)))

noncomputable def Lg (n : Nat) (x : Weight n) : ℝ := Finset.univ.sum (fun r : Ranking n => Real.log (x r))

theorem loss_eq (n : Nat) (W : Fin n -> Fin n -> Nat) (lambda : Real) (x : Weight n) :
    loss n W lambda x = -S n W x - lambda * Lg n x := rfl

theorem S_nonpos (n : Nat) (W : Fin n -> Fin n -> Nat) (x : Weight n) (hx : admissible n x) : S n W x ≤ 0 := by
  apply Finset.sum_nonpos; intro i _
  apply Finset.sum_nonpos; intro j _
  split_ifs
  · exact le_refl _
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (prob_pos n x hx.1 i j).le (prob_le n x hx i j))

theorem loss_ge (n : Nat) (W : Fin n -> Fin n -> Nat) (lambda : Real) (hl : 0 < lambda) (x : Weight n)
    (hx : admissible n x) (r : Ranking n) : -lambda * Real.log (x r) ≤ loss n W lambda x := by
  rw [loss_eq]
  have h1 := S_nonpos n W x hx
  have hle : ∀ s, x s ≤ 1 := fun s => by
    rw [← hx.2]
    exact Finset.single_le_sum (fun t _ => (hx.1 t).le) (Finset.mem_univ s)
  have h2 : Lg n x ≤ Real.log (x r) := by
    unfold Lg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have : (Finset.univ.erase r).sum (fun s => Real.log (x s)) ≤ 0 :=
      Finset.sum_nonpos (fun s _ => Real.log_nonpos (hx.1 s).le (hle s))
    linarith
  nlinarith

theorem mid_adm (n : Nat) (v w : Weight n) (hv : admissible n v) (hw : admissible n w) :
    admissible n (fun r => (v r + w r) / 2) := by
  refine ⟨fun r => by have := hv.1 r; have := hw.1 r; positivity, ?_⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib, hv.2, hw.2]; norm_num

theorem prob_mid (n : Nat) (v w : Weight n) (i j : Fin n) (h : i ≠ j) :
    prob n (fun r => (v r + w r) / 2) i j = (prob n v i j + prob n w i j) / 2 := by
  unfold prob
  rw [if_neg h, if_neg h, if_neg h, ← Finset.sum_div, Finset.sum_add_distrib]

theorem strict_mid (n : Nat) (W : Fin n -> Fin n -> Nat) (lambda : Real) (hl : 0 < lambda)
    (v w : Weight n) (hv : admissible n v) (hw : admissible n w) (hne : v ≠ w) :
    2 * loss n W lambda (fun r => (v r + w r) / 2) < loss n W lambda v + loss n W lambda w := by
  rw [loss_eq, loss_eq, loss_eq]
  have hS : S n W v + S n W w ≤ 2 * S n W (fun r => (v r + w r) / 2) := by
    unfold S
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_neg h, if_neg h, prob_mid n v w i j h]
      have := logmid (prob n v i j) (prob n w i j) (prob_pos n v hv.1 i j) (prob_pos n w hw.1 i j)
      have hW : (0 : ℝ) ≤ (W i j : ℝ) := by positivity
      nlinarith
  have hL : Lg n v + Lg n w < 2 * Lg n (fun r => (v r + w r) / 2) := by
    unfold Lg
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    obtain ⟨r0, hr0⟩ : ∃ r, v r ≠ w r := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    apply Finset.sum_lt_sum
    · intro r _; exact logmid (v r) (w r) (hv.1 r) (hw.1 r)
    · exact ⟨r0, Finset.mem_univ _, logmid_lt (v r0) (w r0) (hv.1 r0) (hw.1 r0) hr0⟩
  nlinarith

end OMA.P_mo_26166

open OMA.P_mo_26166 OMA.S_mo_26166 in
theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lambda hl
  classical
  have hmpos : (0 : ℝ) < (Fintype.card (Ranking n) : ℝ) := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card (Ranking n) : ℝ) with hm
  let w0 : Weight n := fun _ => 1 / m
  have hw0 : admissible n w0 := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [w0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hm]; field_simp
  set L0 := loss n W lambda w0 with hL0
  set δ := min (1 / m) (Real.exp (-L0 / lambda)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (Real.exp_pos _)
  set K : Set (Weight n) := {v | (∀ r, δ ≤ v r) ∧ Finset.univ.sum v = 1} with hKdef
  have hKeq : K = (⋂ r, {v : Weight n | δ ≤ v r}) ∩ {v | Finset.univ.sum v = 1} := by
    ext v; simp [K]
  have hK : IsCompact K := by
    apply (isCompact_Icc (a := fun _ : Ranking n => δ) (b := fun _ => (1 : ℝ))).of_isClosed_subset
    · rw [hKeq]
      apply IsClosed.inter
      · exact isClosed_iInter (fun r => isClosed_le continuous_const (continuous_apply r))
      · exact isClosed_eq (continuous_finset_sum _ (fun r _ => continuous_apply r)) continuous_const
    · intro v hv
      refine ⟨fun r => hv.1 r, fun r => ?_⟩
      show v r ≤ 1
      rw [← hv.2]
      exact Finset.single_le_sum (fun t _ => le_trans hδ.le (hv.1 t)) (Finset.mem_univ r)
  have hpos : ∀ v ∈ K, ∀ r, 0 < v r := fun v hv r => lt_of_lt_of_le hδ (hv.1 r)
  have hprobc : ∀ i j, Continuous (fun x : Weight n => prob n x i j) := by
    intro i j
    unfold prob
    split_ifs
    · exact continuous_const
    · exact continuous_finset_sum _ (fun r _ => continuous_apply r)
  have hLg : ContinuousOn (Lg n) K :=
    continuousOn_finset_sum _ (fun r _ =>
      ((continuous_apply r).continuousOn).log (fun v hv => (hpos v hv r).ne'))
  have hS : ContinuousOn (S n W) K := by
    apply continuousOn_finset_sum; intro i _
    apply continuousOn_finset_sum; intro j _
    by_cases h : i = j
    · simp only [if_pos h]; exact continuousOn_const
    · simp only [if_neg h]
      exact continuousOn_const.mul (((hprobc i j).continuousOn).log
        (fun v hv => (prob_pos n v (hpos v hv) i j).ne'))
  have hcont : ContinuousOn (loss n W lambda) K := by
    have : loss n W lambda = fun x => -S n W x - lambda * Lg n x := rfl
    rw [this]
    exact hS.neg.sub (continuousOn_const.mul hLg)
  have hw0K : w0 ∈ K := ⟨fun r => min_le_left _ _, hw0.2⟩
  obtain ⟨w, hwK, hmin⟩ := hK.exists_isMinOn ⟨w0, hw0K⟩ hcont
  have hwadm : admissible n w := ⟨fun r => lt_of_lt_of_le hδ (hwK.1 r), hwK.2⟩
  have hglob : ∀ v, admissible n v → loss n W lambda w ≤ loss n W lambda v := by
    intro v hv
    by_cases hvK : ∀ r, δ ≤ v r
    · exact isMinOn_iff.1 hmin v ⟨hvK, hv.2⟩
    · push Not at hvK
      obtain ⟨r, hr⟩ := hvK
      have h1 := loss_ge n W lambda hl v hv r
      have h2 : loss n W lambda w ≤ L0 := isMinOn_iff.1 hmin w0 hw0K
      have hlog : Real.log (v r) < Real.log δ := Real.log_lt_log (hv.1 r) hr
      have hδe : Real.log δ ≤ -L0 / lambda := by
        rw [← Real.log_exp (-L0 / lambda)]
        exact Real.log_le_log hδ (min_le_right _ _)
      have h3 : Real.log (v r) < -L0 / lambda := lt_of_lt_of_le hlog hδe
      rw [lt_div_iff₀ hl] at h3
      nlinarith
  refine ⟨w, hwadm, hglob, ?_, ?_, ?_⟩
  · intro v hv heq
    by_contra hne
    have h1 := strict_mid n W lambda hl v w hv hwadm hne
    have h2 := hglob _ (mid_adm n v w hv hwadm)
    linarith
  · intro i j
    have h1 := prob_add n w hwadm i j
    have h2 := prob_pos n w hwadm.1 j i
    exact ⟨prob_pos n w hwadm.1 i j, by linarith, h1⟩
  · intro i j k hij hjk hki
    exact prob_tri n w hwadm i j k hij hjk hki
