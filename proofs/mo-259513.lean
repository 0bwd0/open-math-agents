import OMAStatements.S_mo_259513
import Mathlib
open OMA.S_mo_259513

theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  classical
  intro n m hn A b hb
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_ge r
  let S := points A b R
  have hS (z) : inside A b z ↔ z ∈ S := by
    change inside A b z ↔ z ∈ points A b R
    simp only [points, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hz => ⟨?_, hz⟩, fun h => h.2⟩
    have H := hr hz
    change dist (fun i => (z i : ℝ)) 0 ≤ r at H
    rw [dist_zero_right] at H
    have coord (i : Fin n) : -(R : ℝ) ≤ z i ∧ (z i : ℝ) ≤ R := by
      apply abs_le.mp
      exact (norm_le_pi_norm (fun j => (z j : ℝ)) i).trans (H.trans hR)
    constructor
    · intro i
      change -(R : ℤ) ≤ z i
      exact_mod_cast (coord i).1
    · intro i
      change z i ≤ (R : ℤ)
      exact_mod_cast (coord i).2
  refine ⟨R, hS, ?_⟩
  let E := fun u v => inside A b u ∧ inside A b v ∧ step u v
  constructor
  · intro paths T hT hne hproper
    have sub : T ⊆ S := Finset.mem_powerset.mp hT
    by_contra! noedge
    obtain ⟨a, ha⟩ := hne
    apply hproper
    apply Finset.Subset.antisymm sub
    intro z hz
    have path := paths a ((hS a).mpr (sub ha)) z ((hS z).mpr hz)
    induction path with
    | refl => exact ha
    | @tail u v p e ih =>
      have hu := (hS u).mp e.1
      have hv := (hS v).mp e.2.1
      by_contra out
      exact noedge u (ih hu) v hv out e.2.2
  · intro cut a ha z hz
    let T := S.filter (fun u => Relation.ReflTransGen E a u)
    have sub : T ⊆ S := Finset.filter_subset _ _
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨(hS a).mp ha, Relation.ReflTransGen.refl⟩
    have eq : T = S := by
      by_contra h
      obtain ⟨u, hu, v, hv, out, edge⟩ := cut T (Finset.mem_powerset.mpr sub) ⟨a,haT⟩ h
      have pu : Relation.ReflTransGen E a u := (Finset.mem_filter.mp hu).2
      exact out (Finset.mem_filter.mpr ⟨hv, pu.tail ⟨(hS u).mpr (sub hu), (hS v).mpr hv, edge⟩⟩)
    have hzT : z ∈ T := eq.symm ▸ (hS z).mp hz
    exact (Finset.mem_filter.mp hzT).2
