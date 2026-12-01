import OMAStatements.S_mo_411866
import Mathlib
open OMA.S_mo_411866 Finset
private lemma dp (p : Pt) : 0 < den p := by unfold den; positivity
private lemma wp (p : Pt) : 0 ≤ w p := by unfold w; positivity
private lemma ws : Summable w := by
  let f : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)^2
  have h : Summable f := by
    simpa [f] using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2 (Real.summable_one_div_nat_pow.mpr (by decide))
  apply Summable.of_nonneg_of_le wp _ (h.mul_of_nonneg h (fun i => by dsimp [f]; positivity) (fun i => by dsimp [f]; positivity))
  intro p
  dsimp [f,w,den]
  push_cast
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hm : (1:ℝ) ≤ max ((p.1:ℝ)+1) ((p.2:ℝ)+1) := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) p.1] : (1:ℝ) ≤ (p.1:ℝ)+1) (le_max_left _ _)
  exact le_mul_of_one_le_right (by positivity) hm
private lemma ones (s : Finset Pt) : err (fun _ => 1) s = (∑' p, w p) - ∑ p ∈ s, w p := by
  simp only [err,one_mul]
  rw [abs_of_nonneg]
  exact sub_nonneg.mpr (ws.sum_le_tsum s (fun p _ => wp p))
private lemma memR (p : Pt) (M : ℕ) : p ∈ region M ↔ den p ≤ M := by
  simp only [region,mem_filter,mem_product,mem_range]
  have h : max (p.1+1) (p.2+1) ≤ den p := by
    unfold den
    exact Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · exact And.right
  · intro hp
    have ha := (le_max_left (p.1+1) (p.2+1)).trans (h.trans hp)
    have hb := (le_max_right (p.1+1) (p.2+1)).trans (h.trans hp)
    exact ⟨⟨by omega,by omega⟩,hp⟩
theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  classical
  refine ⟨ws, ?_, ?_⟩
  · intro a ha
    have hb (p : Pt) : ‖a p * w p‖ ≤ w p := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wp p)]
      simpa using mul_le_mul_of_nonneg_right (ha p) (wp p)
    have hs := ws.of_norm_bounded hb
    refine ⟨hs, ?_⟩
    intro s
    rw [ones,err, ← hs.sum_add_tsum_compl (s := s), ← ws.sum_add_tsum_compl (s := s),add_sub_cancel_left,add_sub_cancel_left,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hs.norm.subtype _)).trans (Summable.tsum_le_tsum (fun p => hb p) (hs.norm.subtype _) (ws.subtype _))
  · intro M hM s hc
    rw [ones,ones]
    apply sub_le_sub_left
    let u := region M
    change (∑ p ∈ s, w p) ≤ ∑ p ∈ u, w p
    have h1 : ∀ p ∈ s \ u, w p ≤ 1 / (M:ℝ) := by
      intro p hp
      have hd : ¬ den p ≤ M := fun h => (mem_sdiff.mp hp).2 ((memR p M).2 h)
      exact one_div_le_one_div_of_le (by exact_mod_cast hM) (by exact_mod_cast (le_of_lt (lt_of_not_ge hd)))
    have h2 : ∀ p ∈ u \ s, 1 / (M:ℝ) ≤ w p := by
      intro p hp
      exact one_div_le_one_div_of_le (by exact_mod_cast dp p) (by exact_mod_cast (memR p M).1 (mem_sdiff.mp hp).1)
    have hc' : (s \ u).card ≤ (u \ s).card := by
      have a := card_sdiff_add_card_inter s u
      have b := card_sdiff_add_card_inter u s
      rw [inter_comm u s] at b
      change s.card ≤ u.card at hc
      omega
    have cmp : (∑ p ∈ s \ u, w p) ≤ ∑ p ∈ u \ s, w p := calc
      _ ≤ ∑ _p ∈ s \ u, 1 / (M:ℝ) := sum_le_sum h1
      _ ≤ ∑ _p ∈ u \ s, 1 / (M:ℝ) := by simp only [sum_const,nsmul_eq_mul]; gcongr
      _ ≤ _ := sum_le_sum h2
    have x := sum_sdiff (f := w) (inter_subset_left (s₁ := s) (s₂ := u))
    have y := sum_sdiff (f := w) (inter_subset_right (s₁ := s) (s₂ := u))
    have e1 : s \ (s ∩ u) = s \ u := by ext; simp
    have e2 : u \ (s ∩ u) = u \ s := by ext; simp
    rw [e1] at x
    rw [e2] at y
    linarith
