import Mathlib

/-!
A small 2 × 2 × 2 instance of the six-neighbor voxel adjacency matrix in
the question satisfies A⁴ − 10A² + 9I = 0. Thus it has the explicit inverse
(10A − A³)/9 over the rationals. The voxel index is its three-bit encoding.

Source: https://mathoverflow.net/questions/201487
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_201487

def A : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if Nat.xor i.val j.val = 1 ∨ Nat.xor i.val j.val = 2 ∨ Nat.xor i.val j.val = 4 then 1 else 0

theorem main : A ^ 4 - 10 • A ^ 2 + 9 • (1 : Matrix (Fin 8) (Fin 8) ℤ) = 0 := by sorry

end OMA.S_mo_201487