import OMAStatements.S_mo_302098
import Mathlib

namespace OMA.S_mo_302098
private def summary {n} (w : List (A n)) : State n :=
  ⟨w.toFinset, fun i j => (project i j w).head?, fun i j => runs (project i j w)⟩

private theorem summary_cons {n} (a : A n) (w : List (A n)) :
    summary (a :: w) = step a (summary w) := by
  simp [summary, step]
  constructor <;> funext i j <;> by_cases h : a = i ∨ a = j <;> simp [project, h, runs]

private theorem transfer_eq {n} (m : ℕ) (F : State n → ℕ) :
    transfer m F (emptyS n) = ∑ f : Fin m → A n, F (summary (List.ofFn f)) := by
  induction m generalizing F with
  | zero => simp [transfer, summary, emptyS, project, runs]
  | succ m ih =>
    rw [transfer, ih, ← (Fin.consEquiv (fun _ : Fin (m+1) => A n)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro f _
    simp [List.ofFn_succ, summary_cons, Fin.consEquiv]
end OMA.S_mo_302098

open OMA.S_mo_302098 in
theorem OMA.solution : type_of% @OMA.S_mo_302098.main := by
  intro n k c
  rw [Finset.card_filter, transfer_eq]
  apply Finset.sum_congr rfl
  intro f _
  have h : (List.ofFn f).toFinset = Finset.univ ↔ ∀ a, ∃ t, f t = a := by
    simp [Finset.eq_univ_iff_forall, List.mem_ofFn]
  simp only [accept, summary, h]
