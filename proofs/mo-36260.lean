import OMAStatements.S_mo_36260
import Mathlib

/-!
For a fixed `x`, orthogonality of the additive characters of `ZMod p` gives
`∑ a, ψ (a * Q x) = p` if `Q x = 0` and `0` otherwise. Summing over `x` counts the zeros of `Q`
with weight `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m _ Q
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ x : Fin (n + m) → ZMod p,
      ∑ a : ZMod p, (ZMod.stdAddChar (a * Q x) : ℂ) = if Q x = 0 then (p : ℂ) else 0 := by
    intro x
    rw [AddChar.sum_mulShift (Q x) (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
      Nat.cast_zero]
  rw [Finset.sum_comm, eq_div_iff hp]
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_subtype]
