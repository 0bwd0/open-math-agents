import OMAReductions.R_oeis_a303462_R1
import Mathlib

-- Step oeis-a303462.R1.H1: every greedy prefix is extendable.

/-!
The repunits `1, 11, 111, ...` form a valid sequence (their digit string is `111...`). An extendable
prefix `l` with witness `f` extends to `l ++ [f l.length]`, so the set in each greedy `sInf` is
nonempty and `Nat.sInf_mem` applies.
-/

namespace OMA.P_oeis_a303462_R1_H1

open OMA.S_oeis_a303462

/-- `rep j` is the repunit with `j` ones. -/
def rep : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1 + 10 * rep j

lemma digits_rep (j : ℕ) : Nat.digits 10 (rep j) = List.replicate j 1 := by
  induction j with
  | zero => simp [rep]
  | succ j ih =>
    rw [Nat.digits_def' (by norm_num) (by simp [rep]), List.replicate_succ]
    have h1 : rep (j + 1) % 10 = 1 := by simp [rep] <;> omega
    have h2 : rep (j + 1) / 10 = rep j := by simp [rep] <;> omega
    rw [h1, h2, ih]

lemma rep_strictMono : StrictMono rep :=
  strictMono_nat_of_lt_succ fun j => by simp [rep] <;> omega

/-- The repunit sequence `f i = rep (i + 1)`. -/
def f0 (i : ℕ) : ℕ := rep (i + 1)

lemma digitStr_all_one (N : ℕ) : ∀ x ∈ digitStr f0 N, x = 1 := by
  intro x hx
  simp only [digitStr, List.mem_flatten, List.mem_map, List.mem_range] at hx
  obtain ⟨l, ⟨i, _, rfl⟩, hl⟩ := hx
  rw [f0, digits_rep, List.reverse_replicate] at hl
  exact List.eq_of_mem_replicate hl

lemma getD_one {D : List ℕ} (hD : ∀ x ∈ D, x = 1) {i : ℕ} (hi : i < D.length) :
    D.getD i 0 = 1 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hD _ (List.getElem_mem hi)

lemma valid_f0 : Valid f0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have := rep_strictMono.injective h
    omega
  · intro i
    simp [f0, rep]
  · intro N i hi
    have hD := digitStr_all_one N
    rw [getD_one hD hi, getD_one hD (by omega)]

theorem main : OMA.R_oeis_a303462_R1.H1 := by
  intro k
  induction k with
  | zero => exact ⟨f0, valid_f0, fun i hi => by simp [terms] at hi⟩
  | succ k ih =>
    obtain ⟨f, hv, hf⟩ := ih
    have hlen : (terms k).length = k := OMA.R_oeis_a303462_R1.terms_length k
    have hmem : f k ∈ {m : ℕ | Extendable (terms k ++ [m])} := by
      refine ⟨f, hv, fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton, hlen] at hi
      rcases Nat.lt_or_ge i k with h | h
      · rw [List.getD_append _ _ _ _ (by omega), hf i (by omega)]
      · have : i = k := by omega
        subst this
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen]
    exact Nat.sInf_mem ⟨_, hmem⟩

end OMA.P_oeis_a303462_R1_H1

theorem OMA.solution : OMA.R_oeis_a303462_R1.H1 := OMA.P_oeis_a303462_R1_H1.main
