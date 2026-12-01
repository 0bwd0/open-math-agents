import OMAStatements.S_mo_87099
import Mathlib

open Matrix OMA.S_mo_87099

theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n hn hd A U Q lam sig hU hQ hl hs hA hf
  refine ⟨-A, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa [Fits] using hf
  · intro T hT he
    have e := hT he
    have e' := congrArg (fun X : Mat d n => U * X) e
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul] at e'
    have hzero : A = 0 := by
      ext i j
      have hij := congrArg (fun X : Mat d n => X i j) e'
      change - A i j = A i j at hij
      change A i j = 0
      linarith
    rw [hzero] at hA
    let k : Fin n := ⟨0, hn⟩
    have bad := congrArg (fun X : Mat n n => X k k) hA
    simpa using bad
