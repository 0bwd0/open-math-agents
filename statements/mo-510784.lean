import Mathlib

/-! # On the entry-wise bounds for the Moore-Penrose inverse of scaled matrices
https://mathoverflow.net/questions/510784 -/
namespace OMA.S_mo_510784
open Matrix

variable {m n : Type} [Fintype m] [Fintype n]

def Penrose (A : Matrix m n ℝ) (P : Matrix n m ℝ) : Prop :=
  A * P * A = A ∧ P * A * P = P ∧ (A * P).transpose = A * P ∧ (P * A).transpose = P * A

def sqNorm (v : n → ℝ) : ℝ := ∑ i, v i ^ 2

def Lower (B : Matrix m n ℝ) (r : ℝ) : Prop := ∀ x : m → ℝ,
  r * sqNorm x ≤ x ⬝ᵥ ((B * B.transpose) *ᵥ x)

/-- Transfer of the standard uniform entry bound for the comparison solution to the minimum-norm solution. -/
def UniformClaim : Prop := ∀ (m n : ℕ), 0 < m → m < n →
  ∀ (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ), (∀ i, 0 < d i) →
  ∀ r K : ℝ, 0 < r → Lower B r → 0 < K → (∀ i j, |(d i)⁻¹ * B j i| ≤ K) →
  ∀ (P C : Matrix (Fin n) (Fin m) ℝ), Penrose B C → Penrose (B * diagonal d) P →
  ∀ b : Fin m → ℝ, let U := K * Real.sqrt m * Real.sqrt (sqNorm b) / r;
    (∀ i, |(d i)⁻¹ * (C *ᵥ b) i| ≤ U) → ∀ i, |(P *ᵥ b) i| ≤ U

theorem main : (∀ (m n : ℕ), 0 < m → m < n →
  ∀ (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ), (∀ i, 0 < d i) →
  ∀ (P C : Matrix (Fin n) (Fin m) ℝ), let A := B * diagonal d;
    Penrose A P → Penrose B C → B * C = 1 → ∀ b : Fin m → ℝ,
    let y := diagonal (fun i => (d i)⁻¹) *ᵥ (C *ᵥ b);
    let x := P *ᵥ b;
    sqNorm (x - y) = sqNorm y - sqNorm x ∧
    ∀ i, (x i - y i)^2 ≤ sqNorm y - sqNorm x) ∧ ¬ UniformClaim := by sorry

end OMA.S_mo_510784
