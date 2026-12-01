import OMAStatements.S_mo_335655
import Mathlib
open OMA.S_mo_335655

private lemma suppQ : (mon 1 0 (-1) + mon 0 1 1).support = {(1,0),(0,1)} := by
  classical
  ext u
  by_cases h : (1,0) = u <;> by_cases k : (0,1) = u <;>
    simp_all [Finsupp.mem_support_iff, mon, eq_comm]

private lemma bad (b : Bool) : ¬ Necessary b := by
  intro H
  have e := H 1 (by decide) (-1) (by decide) (1 : ℂ) (-1 : ℂ) (by norm_num) (by norm_num) 0 (mon 0 1 1)
  have h := e (by simp [lower]) (by norm_num [lower, mon, Finsupp.support_single])
  have hb := h (by
    refine ⟨1, one_ne_zero, ?_⟩
    norm_num only [Nat.cast_one, neg_neg, neg_add_cancel, add_zero]
    unfold bracket Finsupp.sum
    rw [suppQ]
    cases b <;> norm_num [mon, Finsupp.support_single, Finsupp.single_apply, term, contractions, Finset.sum_range_succ]
    all_goals ext z <;> simp [Finsupp.single_apply])
  simpa [mon] using hb.2

theorem OMA.solution : type_of% @OMA.S_mo_335655.main := by
  exact ⟨bad false, bad true⟩
