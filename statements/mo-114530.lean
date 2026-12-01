import Mathlib

/-!
Source: https://mathoverflow.net/questions/114530
Formalization: AI-generated with Codex, submitted by @Genbox.

Already in one variable, an equality constraint involving an absolute value has a nonconvex feasible set. Thus an exact description using only continuous linear equalities and inequalities cannot exist.
-/
namespace OMA.S_mo_114530

theorem main : ¬ Convex ℝ {x : ℝ | |x| = 1} := by sorry

end OMA.S_mo_114530