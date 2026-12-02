import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted bipartite assignment with red and blue quotas

Source: https://mathoverflow.net/questions/385349

Encode red and blue edges by `some true` and `some false`. The third
choice `none` completes a partial matching to a permutation by pairing
unused rows and columns, with weight zero in that case. Each edge
choice, including those used in the completion, receives its own
indeterminate. The determinant support then records the exact
achievable color counts and integer weight, without sign cancellation.

The same result gives an approximation scheme for large nonnegative
weights. Integer rounding introduces a controlled loss while
preserving the exact quotas. A 2-by-2 example also exhibits a gap in
both the standard assignment relaxation with quota constraints and
the relaxation that prices the red quota by a scalar multiplier.

The determinant method for exact matching goes back to Mulmuley and
Vazirani and Vazirani, https://doi.org/10.1145/28395.383347.
For related weighted cases in operations research, see Hochbaum, Levin,
and Rao, Section 5 of https://doi.org/10.1287/opre.2022.2286.
-/

namespace OMA.S_mo_385349

open scoped BigOperators

abbrev Choice (ι : Type*) := ι × ι × Option Bool
abbrev Var (ι : Type*) := Choice ι ⊕ Option Bool
abbrev Plan (ι : Type*) := Equiv.Perm ι × (ι → Option Bool)

def uses (c : Option Bool) (color : Bool) : ℕ :=
  if c = some color then 1 else 0

def count {ι : Type*} [Fintype ι] (m : Plan ι) (color : Bool) : ℕ :=
  ∑ i, uses (m.2 i) color

def edgeWeight {ι : Type*} (w : ι → ι → Bool → ℕ)
    (i j : ι) (c : Option Bool) : ℕ :=
  c.elim 0 (w i j)

def weight {ι : Type*} [Fintype ι] (w : ι → ι → Bool → ℕ) (m : Plan ι) : ℕ :=
  ∑ i, edgeWeight w i (m.1 i) (m.2 i)

noncomputable def edgeExp {ι : Type*} (w : ι → ι → Bool → ℕ) (i j : ι) (c : Option Bool) :
    Var ι →₀ ℕ :=
  Finsupp.single (Sum.inl (i,j,c)) 1 +
  Finsupp.single (Sum.inr (some true)) (uses c true) +
  Finsupp.single (Sum.inr (some false)) (uses c false) +
  Finsupp.single (Sum.inr none) (edgeWeight w i j c)

noncomputable def exponent {ι : Type*} [Fintype ι] (w : ι → ι → Bool → ℕ) (m : Plan ι) :
    Var ι →₀ ℕ :=
  ∑ i, edgeExp w i (m.1 i) (m.2 i)

def permitted {ι : Type*} (allowed : ι → ι → Option Bool → Bool) (m : Plan ι) : Prop :=
  ∀ i, allowed i (m.1 i) (m.2 i) = true

noncomputable def taggedMatrix {ι R : Type*} [CommRing R]
    (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ) :
    Matrix ι ι (MvPolynomial (Var ι) R) :=
  fun j i => ∑ c : Option Bool,
    MvPolynomial.monomial (edgeExp w i j c) (if allowed i j c then 1 else 0)

def gapWeight (i j : Fin 2) (c : Bool) : ℕ :=
  if (i = j ∧ c = true) ∨ (i ≠ j ∧ c = false) then 1 else 0

def quotaRelaxation (f : Fin 2 → Fin 2 → Bool → ℚ) : Prop :=
  (∀ i j c, 0 ≤ f i j c) ∧
  (∀ i, ∑ j, ∑ c, f i j c = 1) ∧
  (∀ j, ∑ i, ∑ c, f i j c = 1) ∧
  (∀ c, ∑ i, ∑ j, f i j c = 1)

def relaxationValue (f : Fin 2 → Fin 2 → Bool → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ c, f i j c * gapWeight i j c

theorem main :
    (∀ {ι : Type*} [Fintype ι] (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
      (e : Subtype p ≃ Subtype q) (color : Subtype p → Bool),
      ∃ m : Plan ι,
        (∀ i : Subtype p, m.1 i = (e i : ι) ∧ m.2 i = some (color i)) ∧
        (∀ i, ¬p i → m.2 i = none)) ∧
    (∀ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R]
      (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ),
      (∀ m : Plan ι, permitted allowed m →
        MvPolynomial.coeff (exponent w m) (taggedMatrix (R := R) allowed w).det =
          ((Equiv.Perm.sign m.1 : ℤ) : R)) ∧
      ∀ r b s : ℕ,
        (∃ m : Plan ι, permitted allowed m ∧
          count m true = r ∧ count m false = b ∧ weight w m = s) ↔
        (∃ e ∈ (taggedMatrix (R := R) allowed w).det.support,
          e (Sum.inr (some true)) = r ∧ e (Sum.inr (some false)) = b ∧ e (Sum.inr none) = s)) ∧
    (∀ {ι : Type*} [Fintype ι] (w : ι → ι → Bool → ℕ)
      (factor unit : ℕ), 0 < unit → ∀ m n : Plan ι,
      weight (fun i j c => factor * w i j c / unit) m ≤
        weight (fun i j c => factor * w i j c / unit) n →
      factor * weight w m ≤ factor * weight w n + Fintype.card ι * (unit - 1)) ∧
    ((∃ m : Plan (Fin 2), count m true = 1 ∧ count m false = 1 ∧ weight gapWeight m = 1) ∧
      (∀ m : Plan (Fin 2), count m true = 1 → count m false = 1 → weight gapWeight m = 1) ∧
      (∃ f, quotaRelaxation f ∧ relaxationValue f = 2) ∧
      (∀ f, quotaRelaxation f → relaxationValue f ≤ 2) ∧
      ∀ penalty : ℚ, ∃ m : Plan (Fin 2),
        (weight gapWeight m : ℚ) - penalty * ((count m true : ℚ) - 1) ≥ 2) := by
  sorry

end OMA.S_mo_385349
