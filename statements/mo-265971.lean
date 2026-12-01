import Mathlib
/-! # Finite test for a minimal splitting basis of a Euclidean lattice
https://mathoverflow.net/questions/265971 -/
namespace OMA.S_mo_265971
open Matrix
abbrev I (n : ℕ) := Fin n ⊕ Fin n
abbrev Mat (n : ℕ) (S : Type) := Matrix (I n) (I n) S
noncomputable def gram {n} (B : Mat n ℝ) := Bᵀ * B
noncomputable def moved {n} (B : Mat n ℝ) (W : Mat n ℤ) := gram (B * W.map (Int.cast : ℤ → ℝ))
noncomputable def shape {n} (μ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Mat n ℝ :=
  fromBlocks (μ • 1) (Real.sqrt (μ^2-1) • R) (Real.sqrt (μ^2-1) • Rᵀ) (μ • 1)
noncomputable def bound {n} (B : Mat n ℝ) (μ : ℝ) : ℕ :=
  ⌈(∑ i, ∑ j, |B⁻¹ i j|) * Real.sqrt μ⌉₊
noncomputable def candidate {n} (K : Mat n ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if Real.sqrt (μ^2-1) = 0 then 1 else (Real.sqrt (μ^2-1))⁻¹ • K.submatrix Sum.inl Sum.inr
def decode {n N : ℕ} (F : Mat n (Fin (2*N+1))) : Mat n ℤ := fun i j => (F i j).val - (N : ℤ)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (B : Mat n ℝ), (gram B).det = 1 → ∀ μ : ℝ,
    IsLeast {r : ℝ | ∃ z : I n → ℤ, z ≠ 0 ∧ r = ∑ i, ((B *ᵥ (fun j => (z j : ℝ))) i)^2} μ →
    ((∃ (W : Mat n ℤ) (R : Matrix (Fin n) (Fin n) ℝ), IsUnit W.det ∧ Rᵀ * R = 1 ∧ moved B W = shape μ R) ↔
    ∃ F : Mat n (Fin (2 * bound B μ + 1)), let W := decode F; let K := moved B W; let R := candidate K μ;
      IsUnit W.det ∧ Rᵀ * R = 1 ∧ K = shape μ R) := by sorry
end OMA.S_mo_265971
