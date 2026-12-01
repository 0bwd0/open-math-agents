import OMAStatements.S_mo_371218
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  classical
  intro d k M hd hM hsize b hbox
  have henc (t : Fin (k+1)) (j : Fin d) : ∃ z : Fin M,
      (∑ i ∈ range (t : ℕ), b i) j = (z.val : ℝ) := by
    obtain ⟨z, hz, he⟩ := hbox t.val (by omega) j
    exact ⟨⟨z, hz⟩, he⟩
  choose f hf using henc
  have hcard : (univ : Finset (Fin d → Fin M)).card < (univ : Finset (Fin (k+1))).card := by
    simpa using Nat.lt_succ_of_le hsize
  obtain ⟨x, _, y, _, hne, hxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (by simp [Set.MapsTo])
  have he : (∑ i ∈ range x.val, b i) = ∑ i ∈ range y.val, b i := by
    funext j
    rw [hf x j, hf y j, hxy]
  have aux (l r : Fin (k+1)) (hlr : l < r)
      (hh : (∑ i ∈ range l.val, b i) = ∑ i ∈ range r.val, b i) :
      ∃ a c : ℕ, a < c ∧ c ≤ k ∧ (∑ i ∈ Ico a c, b i) = 0 := by
    refine ⟨l.val, r.val, hlr, by omega, ?_⟩
    have hs := sum_range_add_sum_Ico b (show l.val ≤ r.val from Nat.le_of_lt hlr)
    rw [← hh] at hs
    exact (add_eq_left.mp hs)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux x y h he
  · exact aux y x h he.symm
