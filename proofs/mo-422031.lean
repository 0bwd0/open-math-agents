import OMAStatements.S_mo_422031
import Mathlib

open OMA.S_mo_422031 Matrix

private abbrev F := ZMod 2
private abbrev R := TrivSqZeroExt F F
private def v : R := ⟨1, 1⟩
private theorem vv : v * v = 1 := by apply TrivSqZeroExt.ext <;> decide
private def u : Rˣ := ⟨v, v, vv, vv⟩
private def p : Mat 2 F := !![0, 1; 1, 0]
private def g : (Mat 2 F)ˣ := ⟨p, p, by decide, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422031.main) := by
  intro h
  have hg : g ∈ pointCentralizer 2 F := by
    intro t
    have ht (i : Fin 2) : (t i : F) = 1 := by
      have hall : ∀ x : Fˣ, (x : F) = 1 := by decide
      exact hall (t i)
    simp_rw [ht]
    simpa [Matrix.diagonal_one] using (Commute.one_right (↑g : Mat 2 F))
  rw [← h F 2 (by decide)] at hg
  have he := (hg R ![u, 1]).eq
  have e := congrArg (fun a : Mat 2 R => (a 0 1).snd) he
  change (0 : F) = 1 at e
  exact zero_ne_one e
