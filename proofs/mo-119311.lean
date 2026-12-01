import OMAStatements.S_mo_119311
import Mathlib

open FirstOrder OMA.S_mo_119311

private def Lang : FirstOrder.Language where
  Functions _ := Unit
  Relations _ := Unit

private def c : Lang.Term (Fin 1) :=
  .func (l := 0) () (fun i => nomatch i)
private def phi : Lang.Formula (Fin 1) := ((Language.Term.var 0).equal c).not
private def mdl (n : ℕ) : Lang.Structure ℕ where
  funMap _ _ := n+1
  RelMap _ := fun _ => False

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119311.main) := by
  intro h
  obtain ⟨E, m, _, hall⟩ := h Lang ℕ (Equiv.refl _) phi mdl (by
    intro n i hi
    change i ≠ n+1
    exact Nat.ne_of_lt (Nat.lt_succ_of_le hi))
  letI := m
  let d : E := m.funMap (n := 0) () (fun i => nomatch i)
  have hd := hall d
  simp [Holds, phi, c] at hd
  apply hd
  apply congrArg (m.funMap (n := 0) ())
  exact Subsingleton.elim _ _
