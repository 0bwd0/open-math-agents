import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict minimax gap for reversible Dirichlet Rayleigh quotients

Source: https://mathoverflow.net/questions/347894

A nonnegative integrable test with mean zero vanishes almost everywhere,
so the original test condition gives an empty domain for a Rayleigh quotient.
Dropping the sign restriction produces the usual signed mean-zero quotient.
In a three-state example, the kernel is symmetric and sub-Markov, with
affine dependence on the weights in the simplex. The maximin is two, the
pure minimax is three, and a uniform mixture of three tests recovers two.
For any finite state space, centering converts a lower bound on the signed
quotient into nonnegativity of a quadratic form on all test vectors, the
semidefinite formulation of the corrected maximin.
-/

namespace OMA.S_mo_347894

open MeasureTheory
open scoped BigOperators

def admissible (w : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

def centered (f : Fin 3 → ℝ) : Prop :=
  (∑ i, f i) = 0 ∧ f ≠ 0

def kernel (w : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (![( ![0,w 0,w 1] : Fin 3 → ℝ), ![w 0,0,w 2], ![w 1,w 2,0]] :
    Fin 3 → Fin 3 → ℝ) i j

def squaredMass (f : Fin 3 → ℝ) : ℝ :=
  ∑ i, (f i)^2

def difference (f : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  match e.val with
  | 0 => f 0-f 1
  | 1 => f 0-f 2
  | _ => f 1-f 2

noncomputable def quotient (w f : Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ j, (1/3:ℝ)*kernel w i j*(f i-f j)^2)/((1/3:ℝ)*squaredMass f)

noncomputable def uniform : Fin 3 → ℝ := fun _ => 1/3

def witness (e j : Fin 3) : ℝ :=
  if e.val+j.val=2 then -2 else 1

def lowerValues : Set ℝ :=
  {t | ∃ w, admissible w ∧ ∀ f, centered f → t ≤ quotient w f}

def upperValues : Set ℝ :=
  {t | ∃ f, centered f ∧ ∀ w, admissible w → quotient w f ≤ t}

def average {I : Type} [Fintype I] (μ f : I → ℝ) : ℝ := ∑ i, μ i*f i

def weightedSquare {I : Type} [Fintype I] (μ f : I → ℝ) : ℝ := ∑ i, μ i*(f i)^2

def dirichlet {I : Type} [Fintype I] (J : I → I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j*(f i-f j)^2

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ),
      Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) → (∫ x, f x ∂μ) = 0 → f =ᵐ[μ] 0) ∧
    (∀ w, admissible w →
      (∀ i j, 0 ≤ kernel w i j ∧ kernel w i j = kernel w j i) ∧
      (∀ i, (∑ j, kernel w i j) ≤ 1) ∧ squaredMass w ≤ 1) ∧
    IsGreatest lowerValues 2 ∧ IsLeast upperValues 3 ∧
    (admissible uniform ∧ ∀ f, centered f → quotient uniform f = 2) ∧
    ((∀ e, centered (witness e)) ∧
      ∀ w, admissible w → (∑ e, quotient w (witness e))/3 = 2) ∧
    (¬ (∃ w f, admissible w ∧ centered f ∧
      (∀ v, admissible v → quotient v f ≤ quotient w f) ∧
      (∀ g, centered g → quotient w f ≤ quotient w g))) ∧
    (∀ (I : Type) [Fintype I] (μ : I → ℝ) (J : I → I → ℝ) (t : ℝ), (∑ i, μ i) = 1 →
      ((∀ f, average μ f = 0 → t*weightedSquare μ f ≤ dirichlet J f) ↔
        (∀ f, t*(weightedSquare μ f-(average μ f)^2) ≤ dirichlet J f))) := by
  sorry

end OMA.S_mo_347894
