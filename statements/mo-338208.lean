import Mathlib
/-! # Row-based iterative algorithms for computing the kernel of a matrix
https://mathoverflow.net/questions/338208 -/
namespace OMA.S_mo_338208
open Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}
abbrev Vec (K : Type) (n : ℕ) := Fin n → K
/-- Eliminate one row from the current family of generators using a pivot. -/
def step (v : Fin n → Vec K n) (a : Vec K n) : Fin n → Vec K n :=
  let b := fun j => a ⬝ᵥ v j
  match (List.finRange n).find? (fun j => decide (b j ≠ 0)) with
  | none => v
  | some p => fun j => v j - (b j / b p) • v p

def generators (rows : List (Vec K n)) : Fin n → Vec K n :=
  rows.foldl step (fun j => Pi.single j 1)

theorem main : ∀ {K : Type} [Field K] [DecidableEq K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K),
    Submodule.span K (Set.range (generators (List.ofFn A))) = LinearMap.ker A.mulVecLin := by sorry
end OMA.S_mo_338208
