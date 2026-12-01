import OMAStatements.S_mo_284251
import Mathlib

open OMA.S_mo_284251

private theorem recur (a j : ℕ) (c : Pos) (h : c.1 ≠ a+1) :
    entry (a,j+1) c = entry (a,j) c + entry (a+1,j) c := by
  rcases c with ⟨b,k⟩
  change b ≠ a+1 at h
  unfold entry
  dsimp only
  by_cases hb : b ≤ a
  · have hb' : b ≤ a+1 := by omega
    simp only [hb, hb', true_and]
    rcases lt_trichotomy (k+b) a with hl | he | hg
    · simp [show ¬ a ≤ k+b by omega, show ¬ a+1 ≤ k+b by omega]
    · simp [he]
    · have ht : k+b-a = (k+b-(a+1))+1 := by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), ht, Nat.choose_succ_succ]
      push_cast
      ring
  · simp [hb, show ¬ b ≤ a+1 by omega]

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  intro n m R C hm hR hC
  classical
  let K := R.filter (fun r => ¬ discard R C r)
  let row : Pos → C → ℚ := fun r c => entry r c.val
  let V := Submodule.span ℚ (row '' (K : Set Pos))
  have memV : ∀ j a, (a,j) ∈ R → row (a,j) ∈ V := by
    intro j
    induction j with
    | zero =>
      intro a ha
      apply Submodule.subset_span
      exact ⟨_, Finset.mem_filter.mpr ⟨ha, fun h => Nat.lt_irrefl 0 h.1⟩, rfl⟩
    | succ j ih =>
      intro a ha
      by_cases hd : discard R C (a,j+1)
      · obtain ⟨_, h₁, h₂, hc⟩ := hd
        have eqn : row (a,j+1) = row (a,j) + row (a+1,j) := by
          funext c
          exact recur a j c.val (hc c.val c.property)
        rw [eqn]
        exact V.add_mem (ih a h₁) (ih (a+1) h₂)
      · apply Submodule.subset_span
        exact ⟨_, Finset.mem_filter.mpr ⟨ha,hd⟩,rfl⟩
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  calc
    _ ≤ Module.finrank ℚ V := Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨r,rfl⟩
      exact memV r.val.2 r.val.1 r.property))
    _ ≤ K.card := by
      dsimp [V]
      apply le_trans (finrank_span_le_card _)
      simpa using (Finset.card_image_le (s := K) (f := row))
