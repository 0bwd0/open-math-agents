import OMAStatements.S_mo_415111
import Mathlib
open OMA.S_mo_415111
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415111.main) := by
  classical
  intro h
  let a : KSets 3 2 := ⟨{0,1}, by decide⟩
  let b : KSets 3 2 := ⟨{0,2}, by decide⟩
  let c : KSets 3 2 := ⟨{1,2}, by decide⟩
  have hu : (Finset.univ : Finset (KSets 3 2)) = {a,b,c} := by decide
  let d : KSets 3 2 → ℝ := fun s => if s = a then -1 else 1
  have hm : Majorizes d d := ⟨rfl, fun s => ⟨s, rfl, le_rfl⟩⟩
  obtain ⟨A, hA, hd, e, he⟩ := (h 3 2 (by omega) (by omega) d d).mpr hm
  have hp := e.prod_comp d
  have ht : (∏ s : KSets 3 2, d s) = -1 := by
    rw [hu]
    norm_num [d, a, b, c]
  have heq : (∏ s : KSets 3 2, ∏ i ∈ s.val, hA.eigenvalues i) = -1 := by
    simpa only [he, ht] using hp
  rw [hu] at heq
  have hab : a ≠ b := by decide
  have hac : a ≠ c := by decide
  have hbc : b ≠ c := by decide
  simp [hab, hac, hbc, a, b, c] at heq
  have hn := sq_nonneg (hA.eigenvalues 0 * hA.eigenvalues 1 * hA.eigenvalues 2)
  nlinarith [heq]
