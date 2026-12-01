import Mathlib

/-! # Hamiltonians of compatible Poisson tensors
https://mathoverflow.net/questions/72584
A pair of smooth compatible Poisson tensors on the additive Lie group of the plane
can have noncommuting Hamiltonian vector fields for the same smooth function. -/
namespace OMA.S_mo_72584

abbrev Plane := ℝ × ℝ

noncomputable def basis (i : Fin 2) : Plane :=
  if i = 0 then (1, 0) else (0, 1)

noncomputable def bivector (a : Plane → ℝ) (p : Plane) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then a p else if i = 1 ∧ j = 0 then -(a p) else 0

noncomputable def dbivector (a : Plane → ℝ) (p : Plane) (l i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then fderiv ℝ a p (basis l)
  else if i = 1 ∧ j = 0 then -(fderiv ℝ a p (basis l)) else 0

noncomputable def schouten (a b : Plane → ℝ) (p : Plane) (i j k : Fin 2) : ℝ :=
  ∑ l : Fin 2,
    (bivector a p l i * dbivector b p l j k +
      bivector a p l j * dbivector b p l k i +
      bivector a p l k * dbivector b p l i j +
      bivector b p l i * dbivector a p l j k +
      bivector b p l j * dbivector a p l k i +
      bivector b p l k * dbivector a p l i j)

def Compatible (a b : Plane → ℝ) : Prop :=
  ∀ p i j k, schouten a b p i j k = 0

def Poisson (a : Plane → ℝ) : Prop := ContDiff ℝ ⊤ a ∧ Compatible a a

noncomputable def hamiltonian (a f : Plane → ℝ) (p : Plane) : Plane :=
  (a p * fderiv ℝ f p (basis 1), -(a p * fderiv ℝ f p (basis 0)))

noncomputable def lieBracket (X Y : Plane → Plane) (p : Plane) : Plane :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

theorem main :
    ∃ (a b f : Plane → ℝ),
      Poisson a ∧ Poisson b ∧ Compatible a b ∧ ContDiff ℝ ⊤ f ∧
      lieBracket (hamiltonian a f) (hamiltonian b f) (1, 0) ≠ (0, 0) := by
  sorry
end OMA.S_mo_72584
