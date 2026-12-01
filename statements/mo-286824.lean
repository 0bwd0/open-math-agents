import Mathlib

/-! # Proving that a certain function (related to a volume of a region) has a bounded derivative
https://mathoverflow.net/questions/286824 -/
namespace OMA.S_mo_286824
open Set MeasureTheory MvPolynomial
abbrev Form (k : ℕ) := MvPolynomial (Fin (k+1)) ℤ
noncomputable def valF {k : ℕ} (F : Form k) (x : Fin (k+1) → ℝ) : ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x F

def slice {k : ℕ} (F : Form k) (a b : ℝ) (l r : Fin k → ℝ) (m : ℝ) :=
  {u ∈ Icc l r | ∃ t ∈ Icc a b, valF F (Fin.cons t u) = m}

noncomputable def root {k : ℕ} (F : Form k) (a b m : ℝ) (u : Fin k → ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Icc a b, valF F (Fin.cons t u) = m then h.choose else a

noncomputable def G {k : ℕ} (F : Form k) (a b : ℝ) (l r : Fin k → ℝ) (m : ℝ) : ℝ :=
  ∫ u in slice F a b l r m, (valF (pderiv 0 F) (Fin.cons (root F a b m u) u))⁻¹

theorem main : ∀ (k d : ℕ) (F : Form k), 0 < d → F.IsHomogeneous d →
    ∀ (a b : ℝ) (l r : Fin k → ℝ), a < b → (∀ i, l i < r i) →
    (∀ t ∈ Icc a b, ∀ u ∈ Icc l r, valF (pderiv 0 F) (Fin.cons t u) ≠ 0) →
    ∃ C : ℝ, ∀ m : ℝ, ∃ v : ℝ, HasDerivAt (G F a b l r) v m ∧ |v| ≤ C := by sorry
end OMA.S_mo_286824
