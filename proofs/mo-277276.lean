import OMAStatements.S_mo_277276
import Mathlib
open Finset
private theorem addNeighbors {R : Type} [DecidableEq R] (A C : Finset R) : (A ∪ C).card = C.card + (A \ C).card := by
  have h : A ∪ C = C ∪ (A \ C) := by ext; simp; tauto
  rw [h, card_union_of_disjoint]; exact disjoint_sdiff_self_right

theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  intro L R _ _ _ _ N dL dR _ _ _ hl hr S U _
  constructor
  · rw [card_filter, sum_product]
    apply sum_congr rfl
    intro v hv
    rw [card_filter]
    apply sum_congr rfl
    intro u hu
    let C := (S.erase v).biUnion N
    have hs : (S.biUnion N).card = C.card + (N v \ C).card := by
      conv_lhs => rw [← insert_erase hv, biUnion_insert]
      exact addNeighbors _ _
    rw [hs]
    by_cases he : u = v
    · subst u
      simp [C, eq_comm (a := 0)]
    · have hh : (insert u S).erase v = insert u (S.erase v) := by ext; simp; grind
      simp [he, hh, biUnion_insert, addNeighbors, C]
  · let T := S.biUnion N
    calc
      S.card * dL = ∑ x ∈ S, ∑ _y ∈ N x, (1:ℕ) := by simp [hl]
      _ = ∑ y ∈ T, ∑ _x ∈ S.filter (fun x => y ∈ N x), (1:ℕ) := by
        apply sum_comm'
        intro x y
        simp only [mem_filter, T, mem_biUnion]
        grind
      _ ≤ ∑ _y ∈ T, dR := by
        apply sum_le_sum
        intro y _
        simp only [sum_const, smul_eq_mul, mul_one]
        rw [← hr y]
        apply card_le_card
        intro x hx
        simpa using (mem_filter.mp hx).2
      _ = _ := by simp [T]
