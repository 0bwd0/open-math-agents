import Mathlib
/-! # Weighted triangle Laplacian minors
For the three-cycle, the determinant of the Laplacian minor is the sum of
pairwise products of its edge weights. For weights in {1,2}, the four
possible determinants have multiplicities 1, 3, 3, 1 respectively.
Source: https://mathoverflow.net/questions/180976
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_180976
def value (v : Fin 3 → Fin 2) : ℕ :=
  let a := v 0 |>.val.succ
  let b := v 1 |>.val.succ
  let c := v 2 |>.val.succ
  a*b+a*c+b*c
theorem main :
  (∀ a b c : ℤ, Matrix.det (!![a+b, -a; -a, a+c] : Matrix (Fin 2) (Fin 2) ℤ) = a*b+a*c+b*c) ∧
  (Finset.univ.filter (fun v : Fin 3 → Fin 2 => value v = 3)).card = 1 ∧
  (Finset.univ.filter (fun v : Fin 3 → Fin 2 => value v = 5)).card = 3 ∧
  (Finset.univ.filter (fun v : Fin 3 → Fin 2 => value v = 8)).card = 3 ∧
  (Finset.univ.filter (fun v : Fin 3 → Fin 2 => value v = 12)).card = 1 := by sorry
end OMA.S_mo_180976