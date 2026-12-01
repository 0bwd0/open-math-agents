import OMAStatements.S_mo_426940
import Mathlib

open OMA.S_mo_426940 Set

private theorem row_bases {α : Type*} (M : Matroid α) (hE : M.E = univ) :
    row {B | M.IsBase B} = {C | M.IsCircuit C} := by
  classical
  have eqv (T : Set α) : (¬ ∃ B ∈ {B | M.IsBase B}, T ⊆ B) ↔ M.Dep T := by
    rw [Matroid.dep_iff]
    simp only [hE, subset_univ, and_true, mem_ofPred_eq]
    exact not_congr ⟨fun ⟨B,hB,h⟩ => hB.indep.subset h, fun h => h.exists_isBase_superset⟩
  unfold row
  rw [show (fun T => ¬ ∃ U ∈ {B | M.IsBase B}, T ⊆ U) = M.Dep from funext fun T => propext (eqv T)]
  rfl

private theorem hyp_iff {α : Type*} (N : Matroid α) (hE : N.E = univ) (C : Set α) :
    N.IsCocircuit C ↔ Maximal (fun T => ¬ N.Spanning T) Cᶜ := by
  rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning]
  simp only [hE, ← compl_eq_univ_sdiff]
  constructor
  · rintro ⟨h,hm⟩
    refine ⟨h, ?_⟩
    intro H hh hsub
    have hs : Hᶜ ⊆ C := by simpa using compl_subset_compl.mpr hsub
    have hc := hm (y := Hᶜ) (by simpa using hh) hs
    simpa using compl_subset_compl.mpr hc
  · rintro ⟨h,hm⟩
    refine ⟨h, ?_⟩
    intro D hd hDC
    have hs := hm hd (compl_subset_compl.mpr hDC)
    simpa using compl_subset_compl.mpr hs

private theorem dual_test {α : Type*} (M : Matroid α) (hE : M.E = univ) (S : Set α) :
    (¬ ∃ C ∈ {C | M.IsCircuit C}, S ⊆ C) ↔ Blocks M✶ S := by
  classical
  have hh (C : Set α) : M.IsCircuit C ↔ Maximal (fun T => ¬ M✶.Spanning T) Cᶜ := by
    simpa [Matroid.IsCocircuit] using hyp_iff M✶ (by simpa using hE) C
  constructor
  · intro h H hH
    by_contra hn
    exact h ⟨Hᶜ, (hh _).2 (by simpa using hH), fun x hx hin => hn ⟨x,hx,hin⟩⟩
  · rintro hb ⟨C,hC,hSC⟩
    obtain ⟨x,hx,hxc⟩ := hb _ ((hh C).1 hC)
    exact hxc (hSC hx)

private theorem twice {α : Type*} (M : Matroid α) (hE : M.E = univ) :
    row (row {B | M.IsBase B}) = {S | Minimal (Blocks M✶) S} := by
  rw [row_bases M hE]
  unfold row
  rw [show (fun T => ¬ ∃ U ∈ {C | M.IsCircuit C}, T ⊆ U) = Blocks M✶ from funext fun T => propext (dual_test M hE T)]

theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro α _ A
  constructor
  · rintro ⟨M,hE,rfl⟩
    exact ⟨M✶, by simpa using hE, twice M hE⟩
  · rintro ⟨N,hE,rfl⟩
    refine ⟨N✶, by simpa using hE, ?_⟩
    simpa using (twice N✶ (by simpa using hE)).symm
