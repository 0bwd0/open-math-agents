import OMAStatements.S_mo_408345
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D instC instD F G adj A X X' Y Y' B i j p q h k
  have hi : (adj.homEquiv A B).symm (i ≫ p ≫ G.map h) =
      F.map i ≫ (adj.homEquiv X Y).symm p ≫ h := by
    calc
      (adj.homEquiv A B).symm (i ≫ p ≫ G.map h) =
          F.map i ≫ (adj.homEquiv X B).symm (p ≫ G.map h) :=
        adj.homEquiv_naturality_left_symm i (p ≫ G.map h)
      _ = F.map i ≫ ((adj.homEquiv X Y).symm p ≫ h) := by
        rw [adj.homEquiv_naturality_right_symm]
      _ = F.map i ≫ (adj.homEquiv X Y).symm p ≫ h := by simp
  have hj : (adj.homEquiv A B).symm (j ≫ q ≫ G.map k) =
      F.map j ≫ (adj.homEquiv X' Y').symm q ≫ k := by
    calc
      (adj.homEquiv A B).symm (j ≫ q ≫ G.map k) =
          F.map j ≫ (adj.homEquiv X' B).symm (q ≫ G.map k) :=
        adj.homEquiv_naturality_left_symm j (q ≫ G.map k)
      _ = F.map j ≫ ((adj.homEquiv X' Y').symm q ≫ k) := by
        rw [adj.homEquiv_naturality_right_symm]
      _ = F.map j ≫ (adj.homEquiv X' Y').symm q ≫ k := by simp
  constructor
  · intro e
    rw [← hi, ← hj, e]
  · intro e
    apply (adj.homEquiv A B).symm.injective
    rw [hi, hj, e]
