import Mathlib

/-! # Conservative dependence on the initial data for an autonomous ODE

Source: https://mathoverflow.net/questions/449400

One sufficient condition is decoupling in Cartesian coordinates. The conclusion
expresses conservativity by a global potential: its differential is the Euclidean
dot product with the time slice, hence its integral on every closed piecewise
smooth curve vanishes.
-/
namespace OMA.S_mo_449400

abbrev V (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ), 0 < n → ∀ (F : V n → V n) (y : ℝ → V n → V n),
    ContDiff ℝ ⊤ F →
    ContDiffOn ℝ ⊤ (fun p : ℝ × V n => y p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) →
    (∀ x, y 0 x = x) →
    (∀ x t, 0 ≤ t → HasDerivWithinAt (fun s => y s x) (F (y t x)) (Set.Ici 0) t) →
    (∀ (x : V n) (z : ℝ → V n), z 0 = x →
      (∀ t, 0 ≤ t → HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
      Set.EqOn z (fun s => y s x) (Set.Ici 0)) →
    (∃ f : Fin n → ℝ → ℝ, ∀ x i, F x i = f i (x i)) →
    ∀ t, 0 ≤ t → ∃ P : V n → ℝ, ∀ x,
      HasFDerivAt P (∑ i, (y t x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by sorry

end OMA.S_mo_449400
