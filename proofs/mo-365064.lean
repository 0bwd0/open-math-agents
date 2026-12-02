import OMAStatements.S_mo_365064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  classical
  intro X Y _ _ adj w wY _ hnn hoff hrow hcol hwY
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective adj).mp
  intro A
  set N : Finset Y := Finset.univ.filter (fun b => ∃ a ∈ A, adj a b) with hN
  have key : ((A.card : ℕ) : ℝ) ≤ ((N.card : ℕ) : ℝ) := by
    calc ((A.card : ℕ) : ℝ) = ∑ x ∈ A, ∑ y, w x y := by
          rw [Finset.sum_congr rfl (fun x _ => hrow x)]; simp
      _ = ∑ x ∈ A, ∑ y ∈ N, w x y := by
          apply Finset.sum_congr rfl
          intro x hx
          symm
          apply Finset.sum_subset (Finset.subset_univ N)
          intro y _ hy
          apply hoff
          intro hxy
          apply hy
          rw [hN, Finset.mem_filter]
          exact ⟨Finset.mem_univ y, x, hx, hxy⟩
      _ = ∑ y ∈ N, ∑ x ∈ A, w x y := Finset.sum_comm
      _ ≤ ∑ y ∈ N, ∑ x, w x y := by
          apply Finset.sum_le_sum
          intro y _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun x _ _ => hnn x y)
      _ = ∑ y ∈ N, wY := Finset.sum_congr rfl (fun y _ => hcol y)
      _ ≤ ∑ y ∈ N, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hwY)
      _ = ((N.card : ℕ) : ℝ) := by simp
  exact_mod_cast key
