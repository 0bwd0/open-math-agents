import OMAStatements.S_mo_378857
import Mathlib
open Matrix OMA.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  constructor
  · intro ι R _ _ _ U
    classical
    unfold Matrix.permanent matchings
    symm
    apply Finset.sum_filter_of_ne
    intro σ _ hn j hj
    exact hn (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · let U : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![2, 2; 2, 5]
    refine ⟨U, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · have h : ∀ i j, U i j ≠ 0 := by
        intro i j
        fin_cases i <;> fin_cases j <;> decide
      have hm : matchings U = Finset.univ := by
        classical
        ext σ
        simp [matchings, h]
      rw [hm, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    · decide +kernel