import OMAStatements.S_mo_463808
import Mathlib
open Matrix OMA.S_mo_463808

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n hn A B C hA hB hr hC ⟨X, hb, hx, hs⟩
  let I := (1 : Matrix (Fin n) (Fin n) ℂ)
  let P := fromBlocks I 0 X I
  let Q := fromBlocks I 0 (-X) I
  let N := fromBlocks A B C (-A.conjTranspose)
  let H := fromBlocks A B (herm C) (-A.conjTranspose)
  have hp : Q * P = 1 := by simp [P,Q,I,fromBlocks_multiply,fromBlocks_one]
  have hq : P * Q = 1 := by simp [P,Q,I,fromBlocks_multiply,fromBlocks_one]
  have hi : P * N = H * P := by
    simp only [P,I,N,H,fromBlocks_multiply,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,hb,hx,neg_mul,fromBlocks_inj]
    refine ⟨True.intro, True.intro, ?_, True.intro⟩
    linear_combination (norm := abel) hs
  change N.charpoly = H.charpoly
  calc
    N.charpoly = ((Q * H) * P).charpoly := by rw [mul_assoc, ← hi, ← mul_assoc, hp, one_mul]
    _ = (P * (Q * H)).charpoly := charpoly_mul_comm _ _
    _ = H.charpoly := by rw [← mul_assoc, hq, one_mul]
