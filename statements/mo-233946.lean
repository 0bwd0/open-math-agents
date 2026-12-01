import Mathlib

/-! # Determining convexity of a polygon from its Fourier coefficients
https://mathoverflow.net/questions/233946 -/
namespace OMA.S_mo_233946

abbrev Idx (n : ℕ) := ZMod n

/-- Parameterization using a half-open interval for each directed edge, so a joint is counted only once. -/
noncomputable def tracePoint {n : ℕ} (x : Idx n → ℂ) (p : Idx n × Set.Ico (0 : ℝ) 1) : ℂ :=
  x p.1 + (p.2.val : ℂ) * (x (p.1 + 1) - x p.1)

def SimpleLoop {n : ℕ} (x : Idx n → ℂ) := Function.Injective (tracePoint x)

def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- Simple convex polygon convention: the boundary is traversed once and each directed edge
supports the vertices on the same oriented side (either orientation, collinearity allowed). -/
def ConvexLoop {n : ℕ} (x : Idx n → ℂ) := SimpleLoop x ∧
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, 0 ≤ s * area (x (i+1) - x i) (x j - x i)

/-- Linear form in the spectrum, with the constant mode canceled in its kernel. -/
noncomputable def chord {n : ℕ} [NeZero n] (X : Idx n → ℂ) (i j : Idx n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k, (ZMod.stdAddChar (k*j) - ZMod.stdAddChar (k*i)) * X k

/-- No root of the affine collision equation on the half-open parameter square,
except identical parameters of the same edge. -/
def spectralSimple {n : ℕ} [NeZero n] (X : Idx n → ℂ) :=
  ∀ i j (t u : ℝ), t ∈ Set.Ico 0 1 → u ∈ Set.Ico 0 1 →
    chord X j i + (t : ℂ) * chord X i (i+1) - (u : ℂ) * chord X j (j+1) = 0 → i = j ∧ t = u

theorem main : ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Idx n → ℂ,
  let X := ZMod.dft x
  (SimpleLoop x ↔ spectralSimple X) ∧
  (ConvexLoop x ↔ spectralSimple X ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ i j, 0 ≤ s * area (chord X i (i+1)) (chord X i j)) := by sorry
end OMA.S_mo_233946
