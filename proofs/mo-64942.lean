import OMAStatements.S_mo_64942
import Mathlib

namespace OMA.S_mo_64942

theorem table_comp {n : ℕ} {A B : Type} [LinearOrder A] [LinearOrder B] (f : A → B)
    (hf : StrictMono f) (a : Axis n → A) : table (f ∘ a) = table a := by
  funext i j
  simp only [table, Function.comp, hf.lt_iff_lt]

noncomputable def rank {n : ℕ} (a : Axis n → ℝ) (i : Axis n) : Axis n :=
  ⟨(Finset.univ.filter fun j => a j < a i).card, by
    have h1 : (Finset.univ.filter fun j => a j < a i) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact lt_irrefl _ hj
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    omega⟩

theorem rank_lt {n : ℕ} (a : Axis n → ℝ) (i j : Axis n) : rank a i < rank a j ↔ a i < a j := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ.filter fun k => a k < a j) ⊆ (Finset.univ.filter fun k => a k < a i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hc
    have := Finset.card_le_card hsub
    have h' : (rank a i : ℕ) < rank a j := h
    simp only [rank] at h'
    omega
  · intro h
    have hsub : (Finset.univ.filter fun k => a k < a i) ⊂ (Finset.univ.filter fun k => a k < a j) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [h]
        · simp
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lt_trans hk h
    have := Finset.card_lt_card hsub
    show (rank a i : ℕ) < rank a j
    simp only [rank]
    exact this

theorem table_rank {n : ℕ} (a : Axis n → ℝ) : table (rank a) = table a := by
  funext i j
  simp only [table, rank_lt]

end OMA.S_mo_64942

open OMA.S_mo_64942 in
theorem OMA.solution : type_of% @OMA.S_mo_64942.main := by
  intro n g
  constructor
  · intro p hv hg
    refine ⟨(rank p.1, rank p.2.1, p.2.2), ?_, table_rank _, table_rank _, rfl⟩
    simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [table_rank, table_rank]
    exact ⟨hv, hg⟩
  · intro q hq
    simp only [enumerate, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hv, hg⟩ := hq
    have hx : q.1 low < q.1 high := by
      exact decide_eq_true_iff.mp hv.1
    have hy : q.2.1 low < q.2.1 high := by
      exact decide_eq_true_iff.mp hv.2.1
    let f : Axis n → ℝ := fun t =>
      (((t : ℕ) : ℝ) - ((q.1 low : ℕ) : ℝ)) / (((q.1 high : ℕ) : ℝ) - ((q.1 low : ℕ) : ℝ))
    let h : Axis n → ℝ := fun t =>
      (((t : ℕ) : ℝ) - ((q.2.1 low : ℕ) : ℝ)) / (((q.2.1 high : ℕ) : ℝ) - ((q.2.1 low : ℕ) : ℝ))
    have hxr : ((q.1 low : ℕ) : ℝ) < ((q.1 high : ℕ) : ℝ) := by exact_mod_cast hx
    have hyr : ((q.2.1 low : ℕ) : ℝ) < ((q.2.1 high : ℕ) : ℝ) := by exact_mod_cast hy
    have hf : StrictMono f := by
      intro s t hst
      have : ((s : ℕ) : ℝ) < ((t : ℕ) : ℝ) := by exact_mod_cast hst
      simp only [f]
      apply div_lt_div_of_pos_right _ (by linarith)
      linarith
    have hh : StrictMono h := by
      intro s t hst
      have : ((s : ℕ) : ℝ) < ((t : ℕ) : ℝ) := by exact_mod_cast hst
      simp only [h]
      apply div_lt_div_of_pos_right _ (by linarith)
      linarith
    have t1 : table (f ∘ q.1) = table q.1 := table_comp f hf q.1
    have t2 : table (h ∘ q.2.1) = table q.2.1 := table_comp h hh q.2.1
    refine ⟨(f ∘ q.1, h ∘ q.2.1, q.2.2), ?_, ?_, ?_, ?_, ?_, ?_, t1, t2, rfl⟩
    · simp [f]
    · simp only [Function.comp, f]
      exact div_self (ne_of_gt (sub_pos.mpr hxr))
    · simp [h]
    · simp only [Function.comp, h]
      exact div_self (ne_of_gt (sub_pos.mpr hyr))
    · show Valid (table (f ∘ q.1)) (table (h ∘ q.2.1)) q.2.2
      rw [t1, t2]; exact hv
    · show matchesGraph g (table (f ∘ q.1)) (table (h ∘ q.2.1)) = true
      rw [t1, t2]; exact hg
