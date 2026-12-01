import Mathlib

/-! # 'Contraction-like' inequality: how to deal with the boundary term?
https://mathoverflow.net/questions/393297

Scalar counterexample on a rectangle with D = K = 1 and B = G = 0
(so every positive smallness bound on G holds). For smooth functions on
this compact rectangle, the supremum of the slice norms is the essential supremum.
-/
namespace OMA.S_mo_393297
open scoped ContDiff

noncomputable def bulk (u : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun t => Real.sqrt (∫ x in (0:ℝ)..1, (u t x)^2)) '' Set.Ioo 0 3)

noncomputable def traceNorm (u : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0:ℝ)..3, (u t 1)^2)

theorem main : ∃ y v : ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (Function.uncurry y) ∧ ContDiff ℝ ∞ (Function.uncurry v) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 3, ∀ x ∈ Set.Ioo (0:ℝ) 1,
      deriv (fun s => y s x) t + deriv (y t) x = 0) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 3, y t 0 = v t 1) ∧
    (∀ x ∈ Set.Ioo (0:ℝ) 1, y 0 x = 0) ∧
    ∀ M : ℝ, 0 < M → (1/2:ℝ) * (bulk v + M * traceNorm v) <
      bulk y + M * traceNorm y := by sorry

end OMA.S_mo_393297
