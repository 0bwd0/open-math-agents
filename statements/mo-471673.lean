import Mathlib

/-! # Least number of circles required to cover a continuous function on [a,b]
https://mathoverflow.net/questions/471673

An obstruction to an exact algorithm, with continuous input presented by uniformly
accurate rational polynomials. Even the fixed interval [0,2] and unit radius suffice.
A terminating oracle computation can inspect only a finite prefix of each input name.
-/
namespace OMA.S_mo_471673

abbrev Name := ℕ → Polynomial ℚ

def Names (p : Name) (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 2,
    |(p n).eval₂ (Rat.castHom ℝ) x - f x| ≤ 1 / ((n : ℝ) + 1)

def Covers (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : Fin n → ℝ × ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 2, ∃ i,
    (x - (c i).1)^2 + (f x - (c i).2)^2 ≤ 1

def Optimal (n : ℕ) (f : ℝ → ℝ) : Prop :=
  Covers n f ∧ ∀ m, Covers m f → n ≤ m

theorem main : ¬ ∃ A : Name → ℕ,
    (∀ p f, ContinuousOn f (Set.Icc 0 2) → Names p f → Optimal (A p) f) ∧
    (∀ p f, ContinuousOn f (Set.Icc 0 2) → Names p f → ∃ N : ℕ,
      ∀ q g, ContinuousOn g (Set.Icc 0 2) → Names q g →
        (∀ i < N, p i = q i) → A p = A q) := by sorry

end OMA.S_mo_471673
