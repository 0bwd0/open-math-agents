import OMAStatements.S_mo_385948
import Mathlib
open OMA.S_mo_385948
theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  classical
  intro p n hp hp5 hn A B hA hB hz r ⟨s, hs⟩
  choose l m hl hm using hs
  specialize hz l m
  let t := s.trans r
  have hbad (u : Equiv.Perm (Fin n)) (hu : u ≠ t) : ∃ j, r.symm (u j) < s j := by
    by_contra! h
    let v := u.trans r.symm
    have hle : ∀ j ∈ Finset.univ, (s j).val ≤ (v j).val := fun j _ => h j
    have he := (Finset.sum_eq_sum_iff_of_le hle).mp ((Equiv.sum_comp s Fin.val).trans (Equiv.sum_comp v Fin.val).symm)
    apply hu
    apply Equiv.ext
    intro j
    have e : s j = r.symm (u j) := Fin.ext (he j (Finset.mem_univ j))
    change u j = r (s j)
    simp [e]
  simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal] at hz
  rw [Finset.sum_eq_single t] at hz
  · exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hm j)) hz
  · intro u _ hu
    obtain ⟨j, hj⟩ := hbad u hu
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simpa using hl j (r.symm (u j)) hj
  · simp
