import OMAReductions.R_Erdos101_erdos_101_R22_H2_R4
import Mathlib

/-!
# Erdős 101 — the coordinate four-point line lemma (`R22.H2.R4.H2`)

`P ⊆ ℝ × ℝ` is a finite set of points with pairwise distinct first coordinates (an
abscissa-injective point set), and `L₄` is a finite family of affine graphs `y = m * x + b`
(each `l : ℝ × ℝ` stands for `y = l.1 * x + l.2`), every one of which carries exactly four
points of `P`.  We prove the two assertions of `H2`:

1. **Two-point determination.** Two members of `L₄` that both pass through two distinct points
   `u ≠ v` of `P` are equal.  On an abscissa-injective set the abscissa map is injective, so
   `u.1 ≠ v.1`, and the difference of the two graph equations gives
   `(l₁.1 - l₂.1) * (u.1 - v.1) = 0`; hence the slopes agree and then the intercepts do too.

2. **Star degree cap.**  Fix `u ∈ P` and let `S = {l ∈ L₄ | u lies on l}`.  For `l ∈ S` put
   `T l = (P ∩ l) \ {u}`; the hypothesis that each member of `L₄` carries four points of `P`
   gives `#(T l) = 4 - 1 = 3`.  Distinct members of `S` are distinct affine graphs meeting in
   the point `u`, hence they meet nowhere else, so the `T l` (`l ∈ S`) are pairwise disjoint.
   They all sit inside `P \ {u}`, therefore

   `3 * #S = #(⋃_{l ∈ S} T l) ≤ #(P \ {u}) = #P - 1`.

No analysis and no choice of coordinates: only `linarith`/`nlinarith` arithmetic on real
numbers and finite-set cardinality bookkeeping.
-/

namespace OMA.R_Erdos101_erdos_101_R22_H2_R4

/-- **Two-point determination.** Two affine graphs `y = a * x + b` through two points with
distinct first coordinates coincide. -/
theorem graph_coeffs_unique {u v l1 l2 : ℝ × ℝ} (huv : u.1 ≠ v.1)
    (hu1 : u.2 = l1.1 * u.1 + l1.2) (hv1 : v.2 = l1.1 * v.1 + l1.2)
    (hu2 : u.2 = l2.1 * u.1 + l2.2) (hv2 : v.2 = l2.1 * v.1 + l2.2) :
    l1 = l2 := by
  have key : (l1.1 - l2.1) * (u.1 - v.1) = 0 := by nlinarith
  rcases mul_eq_zero.mp key with h | h
  · have h1 : l1.1 = l2.1 := by linarith
    have h2 : l1.2 = l2.2 := by
      rw [h1] at hu1
      linarith
    exact Prod.ext h1 h2
  · exact absurd (sub_eq_zero.mp h) huv

/-- **Star degree cap, auxiliary form.**  `S` is any subfamily of the graphs, all of which pass
through `u ∈ P`, and every member of `S` is a graph through four points of `P`.  Then the star
degree of `u` is at most `(#P - 1) / 3`. -/
theorem star_bound_aux {P L₄ S : Finset (ℝ × ℝ)}
    (habsc : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1)
    (hfour : ∀ l ∈ L₄, (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).card = 4)
    (hSL : ∀ l ∈ S, l ∈ L₄)
    {u : ℝ × ℝ} (hu : u ∈ P) (huS : ∀ l ∈ S, u.2 = l.1 * u.1 + l.2) :
    3 * S.card ≤ P.card - 1 := by
  classical
  -- the three points of `P` other than `u` lying on the graph `l`
  set T : ℝ × ℝ → Finset (ℝ × ℝ) :=
    fun l => (P.filter (fun v => v.2 = l.1 * v.1 + l.2)).erase u with hT
  -- each `T l` has exactly three points
  have hTcard : ∀ l ∈ S, (T l).card = 3 := by
    intro l hl
    have hmem : u ∈ P.filter (fun v => v.2 = l.1 * v.1 + l.2) :=
      Finset.mem_filter.mpr ⟨hu, huS l hl⟩
    rw [hT, Finset.card_erase_of_mem hmem, hfour l (hSL l hl)]
  -- distinct graphs through `u` meet only in `u`, so the `T l` are pairwise disjoint
  have hdisj : (S : Set (ℝ × ℝ)).PairwiseDisjoint T := by
    intro l hl l' hl' hne
    change Disjoint (T l) (T l')
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxP : x ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    have hx1 : x.2 = l.1 * x.1 + l.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    have hx2 : x.2 = l'.1 * x.1 + l'.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).2
    exact hne (graph_coeffs_unique (habsc u hu x hxP hxu.symm) (huS l hl) hx1 (huS l' hl') hx2)
  -- the union of the `T l` avoids `u`
  have hsub : S.biUnion T ⊆ P.erase u := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    have hxP : x ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxl)).1
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxl, hxP⟩
  -- count: `3 * #S` points other than `u`
  have hcard : 3 * S.card = (S.biUnion T).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hTcard]
    omega
  calc 3 * S.card = (S.biUnion T).card := hcard
    _ ≤ (P.erase u).card := Finset.card_le_card hsub
    _ = P.card - 1 := Finset.card_erase_of_mem hu

end OMA.R_Erdos101_erdos_101_R22_H2_R4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R4.H2 := by
  intro P L₄ habsc hfour
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv l1 hl1 l2 hl2 hu1 hv1 hu2 hv2
    exact OMA.R_Erdos101_erdos_101_R22_H2_R4.graph_coeffs_unique
      (habsc u hu v hv huv) hu1 hv1 hu2 hv2
  · intro u hu
    exact OMA.R_Erdos101_erdos_101_R22_H2_R4.star_bound_aux habsc hfour
      (fun l hl => (Finset.mem_filter.mp hl).1) hu (fun l hl => (Finset.mem_filter.mp hl).2)
