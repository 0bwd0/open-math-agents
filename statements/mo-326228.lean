import Mathlib

/-! # Gram-Schmidt map as a Riemannian submersion
https://mathoverflow.net/questions/326228

We use global positive-diagonal QR coordinates on GL(n,ℝ): (Q,R) represents Q*R,
and column Gram-Schmidt is the first projection. Left trivialize the O(n) tangent
coordinate, so a tangent (K,U) represents Q*K*R + Q*U, with K skew and U upper.
-/
namespace OMA.S_mo_326228
noncomputable section
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def frob {n} (a b : M n) : ℝ := ∑ i, ∑ j, a i j * b i j
def skew {n} (a : M n) : Prop := ∀ i j, a i j = -a j i
def upper {n} (a : M n) : Prop := ∀ i j, j < i → a i j = 0
def qr {n} (q r : M n) : Prop := q.transpose * q = 1 ∧ upper r ∧ ∀ i, 0 < r i i
abbrev T (n : ℕ) := M n × M n
def tangent {n} (v : T n) : Prop := skew v.1 ∧ upper v.2
/-- Left translate the actual matrix velocity back to the identity of GL. -/
def velocity {n} (q r : M n) (v : T n) : M n := (q*r)⁻¹ * (q*v.1*r + q*v.2)
def original {n} (q r : M n) (v w : T n) : ℝ := frob (velocity q r v) (velocity q r w)
/-- Smooth product metric in the global QR coordinates. -/
def productMetric {n} (_q _r : M n) (v w : T n) : ℝ := frob v.1 w.1 + frob v.2 w.2
/-- Surjectivity and horizontal isometry for the derivative of the first projection. -/
def subAt {n} (g : T n → T n → ℝ) : Prop :=
  (∀ k : M n, skew k → ∃ v : T n, tangent v ∧ v.1 = k) ∧
  (∀ v : T n, tangent v → (∀ z : T n, tangent z → z.1 = 0 → g v z = 0) → g v v = frob v.1 v.1)

theorem main : (∀ n : ℕ, ¬ subAt (original (1 : M (n+2)) 1)) ∧
    (∀ (n : ℕ) (_ : 0 < n) (q r : M n), qr q r → subAt (productMetric q r)) := by sorry
end
end OMA.S_mo_326228
