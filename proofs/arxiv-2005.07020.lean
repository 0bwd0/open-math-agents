import OMAStatements.S_arxiv_2005_07020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have key : 7 * OMA.S_arxiv_2005_07020.twiceSize (OMA.S_arxiv_2005_07020.runners a b r k) + 28
      = 2 * OMA.S_arxiv_2005_07020.squares a b r k := by
    fin_cases k <;>
    simp [OMA.S_arxiv_2005_07020.twiceSize, OMA.S_arxiv_2005_07020.runners,
      OMA.S_arxiv_2005_07020.squares, Fin.sum_univ_succ] <;> ring
  constructor <;> intro h <;> linarith

