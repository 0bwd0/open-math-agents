import OMAStatements.S_mo_389546
import Mathlib

open OMA.S_mo_389546

private theorem boundColor {V : Type*} (s : Set V) (hs : s.Subsingleton) (f : V → Fin 3) :
    ∃ i : Fin 3, ∀ x ∈ s, f x = i := by
  by_cases h : s.Nonempty
  · obtain ⟨z, hz⟩ := h
    exact ⟨f z, fun x hx => congrArg f (hs hx hz)⟩
  · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩

private theorem spare (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G _ A B L R _ hA hB hLR sep ind hL hR a b ha hb
  obtain ⟨f, hf, hfa⟩ := ha
  obtain ⟨g, hg, hgb⟩ := hb
  have ext (x : V) (hx : x ∉ L ∪ R) : ∃ k : Fin 3,
      (∀ y ∈ L, G.Adj x y → k ≠ f y) ∧ (∀ y ∈ R, G.Adj x y → k ≠ g y) := by
    obtain ⟨i, hi⟩ := boundColor _ (hL x hx) f
    obtain ⟨j, hj⟩ := boundColor _ (hR x hx) g
    obtain ⟨k, hk, hk'⟩ := spare i j
    exact ⟨k, fun y hy he => (hi y ⟨hy, he⟩) ▸ hk, fun y hy he => (hj y ⟨hy, he⟩) ▸ hk'⟩
  let c (x : V) : Fin 3 := if hx : x ∉ L ∪ R then (ext x hx).choose else if x ∈ L then f x else g x
  have left {x} (hx : x ∈ L) : c x = f x := by simp [c, hx]
  have right {x} (hx : x ∈ R) : c x = g x := by
    have hn : x ∉ L := fun hl => Set.disjoint_left.mp hLR hl hx
    simp [c, hn, hx]
  have outside {x y} (hx : x ∉ L ∪ R) (e : G.Adj x y) : c x ≠ c y := by
    by_cases yl : y ∈ L
    · rw [left yl]; simpa only [c, dif_pos hx] using (ext x hx).choose_spec.1 y yl e
    by_cases yr : y ∈ R
    · rw [right yr]; simpa only [c, dif_pos hx] using (ext x hx).choose_spec.2 y yr e
    exact (ind x hx y (by simp [yl, yr]) e).elim
  refine ⟨c, ?_, fun x => (left (hA x.property)).trans (hfa x), fun y => (right (hB y.property)).trans (hgb y)⟩
  intro x y e
  by_cases hx : x ∈ L ∪ R
  · by_cases hy : y ∈ L ∪ R
    · rcases hx with xl | xr <;> rcases hy with yl | yr
      · simpa only [left xl, left yl] using hf e
      · exact (sep x xl y yr e).elim
      · exact (sep y yl x xr e.symm).elim
      · simpa only [right xr, right yr] using hg e
    · exact (outside hy e.symm).symm
  · exact outside hx e
