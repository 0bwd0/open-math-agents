import Mathlib
/-! # Lattice paths in polytopes
https://mathoverflow.net/questions/259513

A finite cut criterion for the standard coordinate lattice, using oriented closed facet inequalities.
-/
namespace OMA.S_mo_259513

def region {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, (∑ i, A j i * x i) ≤ b j}

def inside {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (z : Fin n → ℤ) : Prop :=
  (fun i => (z i : ℝ)) ∈ region A b

def step {n : ℕ} (x y : Fin n → ℤ) : Prop :=
  ∃ i, (y i = x i + 1 ∨ x i = y i + 1) ∧ ∀ j, j ≠ i → x j = y j

noncomputable def points {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (R : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact (Finset.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))).filter (inside A b)

theorem main : ∀ (n m : ℕ) (_ : 0 < n) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    Bornology.IsBounded (region A b) → ∃ R : ℕ,
    (∀ z, inside A b z ↔ z ∈ points A b R) ∧
    ((∀ x, inside A b x → ∀ y, inside A b y →
      Relation.ReflTransGen (fun u v => inside A b u ∧ inside A b v ∧ step u v) x y) ↔
     (∀ T ∈ (points A b R).powerset, T.Nonempty → T ≠ points A b R →
       ∃ x ∈ T, ∃ y ∈ points A b R, y ∉ T ∧ step x y)) := by sorry
end OMA.S_mo_259513
