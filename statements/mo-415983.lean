import Mathlib
/-! # Maximal number of vertices of the intersection of a flat and a hypercube
https://mathoverflow.net/questions/415983 -/
namespace OMA.S_mo_415983
open Set
abbrev cube (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1
theorem main : ∀ (n m : ℕ), 1 ≤ m → m ≤ n → ∀ L : AffineSubspace ℝ (Fin n → ℝ),
    Module.finrank ℝ L.direction = m → (0 : Fin n → ℝ) ∈ L → (1 : Fin n → ℝ) ∈ L →
    let V := ((L : Set (Fin n → ℝ)) ∩ cube n).extremePoints ℝ
    V.Finite ∧ V.ncard ≤ 2 + n.choose m * (2 ^ m - 2) := by sorry
end OMA.S_mo_415983
