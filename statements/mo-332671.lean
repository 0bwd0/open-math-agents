import Mathlib
/-! # Finding the integral orthogonal group of a positive definite chain form
https://mathoverflow.net/questions/332671
-/
namespace OMA.S_mo_332671
open Matrix
/-- First differences, with the two boundary values set to zero. -/
def D (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℤ := fun k i => (if k.val = i.val then 1 else 0) - (if k.val = i.val+1 then 1 else 0)
/-- DᵀD has diagonal 2 and adjacent entries -1. -/
def M {n : ℕ} (x : Fin n → ℕ) := (D n)ᵀ * D n + Matrix.diagonal (fun i => (x i : ℤ)-2)
def groupList {n : ℕ} (x : Fin n → ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  let b := n * ∑ i, x i
  ((Finset.univ : Finset (Fin n → Fin n → Fin (2*b+1))).image (fun f => Matrix.of (fun i j => ((f i j).val : ℤ) - b))).filter (fun A => Aᵀ * M x * A = M x)
theorem main : ∀ (n : ℕ) (x : Fin n → ℕ), (∀ i, 2 ≤ x i) → (∃ i, x i ≠ 2) → ∀ A : Matrix (Fin n) (Fin n) ℤ, A ∈ groupList x ↔ Aᵀ * M x * A = M x := by sorry
end OMA.S_mo_332671
