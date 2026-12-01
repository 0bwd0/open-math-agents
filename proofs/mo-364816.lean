import OMAStatements.S_mo_364816
import Mathlib
open OMA.S_mo_364816
private theorem pr {n} (xs : List (Table n)) : (∀ t ∈ prune xs, t ∈ xs) ∧ (∀ t ∈ xs, ∃ s ∈ prune xs, Iso t s) ∧ (prune xs).Pairwise (fun s t => ¬ Iso s t) := by
  induction xs with
  | nil => simp [prune]
  | cons x xs ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [prune]
    split
    next h =>
      obtain ⟨s,hs,hi⟩ := List.any_eq_true.mp h
      refine ⟨fun t ht => List.mem_cons_of_mem _ (ha t ht), ?_, hc⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨s,hs,of_decide_eq_true hi⟩
      · exact hb t ht
    next h =>
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_,hc⟩⟩
      · intro t ht
        simpa only [List.mem_cons] using (List.mem_cons.mp ht).imp_right (ha t)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨t,List.mem_cons_self,Equiv.refl _,fun _ _ => Iff.rfl⟩
        · obtain ⟨s,hs,hi⟩ := hb t ht
          exact ⟨s,List.mem_cons_of_mem _ hs,hi⟩
      · intro s hs hi
        exact h (List.any_eq_true.mpr ⟨s,hs,decide_eq_true hi⟩)

theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  classical
  intro n r
  unfold search
  dsimp only
  obtain ⟨ha,hb,hc⟩ := pr (((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)).sublists.map List.toFinset |>.filter fun t => decide (Good r t))
  refine ⟨fun t ht => of_decide_eq_true (List.mem_filter.mp (ha t ht)).2, ?_, hc⟩
  intro t ht
  apply hb
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ht⟩
  let ps := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)
  refine List.mem_map.mpr ⟨ps.filter (fun p => decide (p ∈ t)), List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  ext ⟨a,b⟩
  simp [ps]
