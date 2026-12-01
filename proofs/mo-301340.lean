import OMAStatements.S_mo_301340
import Mathlib

open OMA.S_mo_301340 Filter Topology
namespace CompleteBox
private lemma flux_mono {f g : Box → ℝ} (h : f ≤ g) (s : Box) : flux f s ≤ flux g s :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)
private lemma flux_const (x : ℝ) (s : Box) : flux (fun _ => x) s = active s * x := by
  simp [flux, active, Finset.sum_mul]
private lemma zero_of_win (s : Box) (n : ℕ) (h : size s = n ∧ s.abc = n) : active s = 0 := by
  obtain ⟨h,g⟩ := h
  simp only [size] at h
  have ha : s.a = 0 := by omega
  have hb : s.b = 0 := by omega
  have hc : s.c = 0 := by omega
  simp [active, pairs, ha,hb,hc, Fin.sum_univ_succ]
private lemma tr (n t : ℕ) (s : Box) : trial n (t+1) s = if active s = 0 then win n s else (idle s * trial n t s + flux (trial n t) s) / (idle s + active s : ℝ) := rfl
private lemma bounds (n t : ℕ) (s : Box) : 0 ≤ trial n t s ∧ trial n t s ≤ 1 := by
  induction t generalizing s with
  | zero => simp only [trial,win]; split <;> norm_num
  | succ t ih =>
    rw [tr]; split
    · unfold win; split <;> norm_num
    · rename_i h
      have hp : 0 < (active s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hq : 0 ≤ (idle s : ℝ) := Nat.cast_nonneg _
      have h1 := flux_mono (f := fun _ => (0:ℝ)) (g := trial n t) (fun x => (ih x).1) s
      have h2 := flux_mono (f := trial n t) (g := fun _ => (1:ℝ)) (fun x => (ih x).2) s
      rw [flux_const, mul_zero] at h1
      rw [flux_const, mul_one] at h2
      constructor
      · exact div_nonneg (add_nonneg (mul_nonneg hq (ih s).1) h1) (by positivity)
      · apply (div_le_iff₀ (by positivity)).2
        linarith [mul_le_mul_of_nonneg_left (ih s).2 hq]
private lemma inc (n t : ℕ) (s : Box) : trial n t s ≤ trial n (t+1) s := by
  induction t generalizing s with
  | zero =>
    by_cases h : active s = 0
    · simp [trial,h]
    · have g : ¬(size s = n ∧ s.abc = n) := fun p => h (zero_of_win s n p)
      calc trial n 0 s = 0 := by simp [trial, win,g]
           _ ≤ _ := (bounds n 1 s).1
  | succ t ih =>
    conv_lhs => rw [tr]
    conv_rhs => rw [tr]
    split
    · rfl
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (ih s) (Nat.cast_nonneg _)) (flux_mono ih s)
private noncomputable def limP (n : ℕ) (s : Box) : ℝ := ⨆ t, trial n t s
private lemma conv (n : ℕ) (s : Box) : Tendsto (fun t => trial n t s) atTop (𝓝 (limP n s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => inc n t s)) ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (bounds n t s).2⟩
private lemma fixed (n : ℕ) (s : Box) : limP n s = if active s = 0 then win n s else flux (limP n) s / active s := by
  have hlim := (tendsto_add_atTop_iff_nat 1).2 (conv n s)
  split
  · rename_i h
    apply tendsto_nhds_unique hlim
    simpa only [trial,h,if_true] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => win n s) atTop _)
  · rename_i h
    have hp : 0 < (active s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hd : (idle s : ℝ) + active s ≠ 0 := by positivity
    have hf : Tendsto (fun t => flux (trial n t) s) atTop (𝓝 (flux (limP n) s)) :=
      tendsto_finsetSum _ fun i _ => (conv n (next s i)).const_mul _
    have he : limP n s = (idle s * limP n s + flux (limP n) s) / (idle s + active s : ℝ) := by
      apply tendsto_nhds_unique hlim
      simpa only [trial,h,if_false] using (((conv n s).const_mul (idle s : ℝ)).add hf).div_const (idle s + active s : ℝ)
    apply (eq_div_iff hp.ne').2
    have hh := (eq_div_iff hd).1 he
    linarith only [hh, mul_comm (limP n s) (idle s : ℝ)]
private lemma smaller (s : Box) (i : Fin 6) (h : pairs s i ≠ 0) : size (next s i) < size s := by
  fin_cases i <;> simp [pairs,next,size] at * <;> omega
private lemma eval_limit (n k : ℕ) (s : Box) (hk : size s ≤ k) : limP n s = answer n k s := by
  induction k generalizing s with
  | zero =>
    have ha : s.a = 0 := by unfold size at hk; omega
    have hb : s.b = 0 := by unfold size at hk; omega
    have hc : s.c = 0 := by unfold size at hk; omega
    have hz : active s = 0 := by simp [active,pairs,ha,hb,hc,Fin.sum_univ_succ]
    rw [fixed,if_pos hz,answer]
  | succ k ih =>
    rw [fixed]; simp only [answer]; split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : pairs s i = 0
      · simp [hi]
      · rw [ih (next s i) (by have := smaller s i hi; omega)]
end CompleteBox

theorem OMA.solution : type_of% @OMA.S_mo_301340.main := by
  intro n _
  rw [← CompleteBox.eval_limit n (3*n) (initial n) (by simp [initial,size]; omega)]
  exact CompleteBox.conv n _
