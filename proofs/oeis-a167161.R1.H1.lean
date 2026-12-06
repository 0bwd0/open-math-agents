import OMAReductions.R_oeis_a167161_R1
import Mathlib

/-!
# oeis-a167161.R1.H1: the catapult sequence is injective

Each step composes the arrangement with an injective reindexing (a cyclic shift of a window), so
every arrangement is injective; positions up to n are frozen from step n on, so a(i) and a(j)
are entries of one injective arrangement.
-/

namespace A167161F

open OMA.S_oeis_a167161

def sig (n c : ℕ) (i : ℕ) : ℕ :=
  if i ≤ n then i
  else if i < n + 1 + c then i + 1
  else if i = n + 1 + c then n + 1
  else i

lemma sig_inj (n c : ℕ) : Function.Injective (sig n c) := by
  intro i j h
  unfold sig at h
  split_ifs at h <;> omega

lemma step_eq (n : ℕ) (f : ℕ → ℕ) : step n f = f ∘ sig n (f n) := by
  funext i
  simp only [step, Function.comp, sig]
  split_ifs <;> rfl

lemma arr_inj : ∀ m, Function.Injective (arr m) := by
  intro m
  induction m with
  | zero => exact Function.injective_id
  | succ m ih =>
    show Function.Injective (step m (arr m))
    rw [step_eq]
    exact ih.comp (sig_inj _ _)

lemma arr_frozen (i n : ℕ) (hi : i ≤ n) : ∀ k, arr (n + k) i = arr n i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (n + k) (arr (n + k)) i = arr n i
    simp only [step, if_pos (show i ≤ n + k by omega)]
    exact ih

lemma a_eq (i M : ℕ) (h : i ≤ M) : a i = arr M i := by
  have := arr_frozen i i le_rfl (M - i)
  rw [Nat.add_sub_cancel' h] at this
  exact this.symm

end A167161F

open A167161F in
theorem OMA.solution : OMA.R_oeis_a167161_R1.H1 := by
  intro i j h
  rw [a_eq i (max i j) (le_max_left _ _), a_eq j (max i j) (le_max_right _ _)] at h
  exact arr_inj _ h
