import OMAStatements.S_mo_156921
import Mathlib

open Finset
open OMA.S_mo_156921

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f _ hmass hdep hind b z
  have hf : f 0 = f 1 := by
    by_contra hn
    have hi : Function.Injective f := by
      intro a b he
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hn he).elim
      · exact (hn he.symm).elim
      · rfl
    obtain ⟨a,c,hc⟩ := hdep
    have hfilter : Finset.univ.filter (fun i => f i = f c) = {c} := by
      ext i
      simp [hi.eq_iff]
    have h := hind a (f c)
    rw [hfilter, sum_singleton, sum_singleton] at h
    exact hc h
  have hc (i : Fin 2) : f i = f 0 := by
    fin_cases i
    · rfl
    · exact hf.symm
  have htot : ∑ i, pY p i = 1 := by
    unfold pY
    rw [Finset.sum_comm]
    exact hmass
  by_cases hz : f 0 = z
  · simp [hc, hz, htot]
  · simp [hc, hz]
