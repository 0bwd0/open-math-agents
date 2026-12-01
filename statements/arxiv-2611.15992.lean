import Mathlib

/-!
# A six-gate three-bit multiplier

Source: https://arxiv.org/abs/2611.15992, Section 3.
Authors: Bshara Alhodali and Gregory Morse.

The displayed six AND gates compute the three low bits of the product,
given by their algebraic normal forms. XOR is Boolean addition and AND
is Boolean multiplication. This verifies the circuit, not the lower bound
on the number of gates.
-/

namespace OMA.S_arxiv_2611_15992

theorem main : ∀ (a0 a1 a2 b0 b1 b2 : Bool),
    let g0 := a0 && b0
    let g1 := a0 && b1
    let g2 := a1 && b0
    let g3 := a0 && b2
    let g4 := a2 && b0
    let g5 := (Bool.xor g1 a1) && (Bool.xor g2 b1)
    g0 = (a0 && b0) ∧
    Bool.xor g1 g2 = Bool.xor (a0 && b1) (a1 && b0) ∧
    Bool.xor (Bool.xor (Bool.xor (Bool.xor g5 g1) g2) g3) g4 =
      Bool.xor (Bool.xor (Bool.xor (a0 && b2) (a1 && b1)) (a2 && b0))
        (a0 && a1 && b0 && b1) := by
  sorry

end OMA.S_arxiv_2611_15992