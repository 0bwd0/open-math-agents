import Mathlib

/-!
# When the set of initial forms is already an ideal
[Source](https://mathoverflow.net/questions/510062)
-/

namespace OMA.S_mo_510062

noncomputable section

/-- The finite value group of an additive valuation `v : AddValuation K (WithTop ℝ)`. -/
def valGroup {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) : Set ℝ :=
  {r : ℝ | ∃ x : K, v x = (r : WithTop ℝ)}

/-- Weighted degree `w · α` of a monomial exponent `α : Fin n →₀ ℕ`. -/
def dotWeight {n : ℕ} (w : Fin n → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  ∑ i : Fin n, (α i : ℝ) * w i

/-- The weighted Gauss valuation `V(F) = min_{α ∈ supp F} (v(c_α) + w · α)`. -/
noncomputable def gaussVal {K : Type*} [Field K] {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) (F : MvPolynomial (Fin n) K) : WithTop ℝ :=
  F.support.inf (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ))

open Classical in
/-- Residue map from `K` to the residue field of `v`, sending elements outside `O_v` to `0`. -/
noncomputable def toResidue {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) (x : K) :
    IsLocalRing.ResidueField v.toValuation.valuationSubring :=
  if hx : x ∈ v.toValuation.valuationSubring then
    IsLocalRing.residue v.toValuation.valuationSubring ⟨x, hx⟩
  else 0

open Classical in
/-- The initial form `in_w(F)` with respect to weight `w` and splitting `s`. -/
noncomputable def initialForm {K : Type*} [Field K] {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K) (w : Fin n → ℝ)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring) :=
  ∑ α ∈ F.support.filter (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F),
    MvPolynomial.monomial α (toResidue v (s (-(v (F.coeff α)).untopD 0) * F.coeff α))

end

theorem main :
    ∀ (K : Type*) [Field K] (v : AddValuation K (WithTop ℝ)) (s : ℝ → K),
      s 0 = 1 →
      (∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ)) →
      (∀ r ∈ valGroup v, ∀ r' ∈ valGroup v, s (r + r') = s r * s r') →
      ∀ (n : ℕ) (w : Fin n → ℝ),
        (∀ i, w i ∈ valGroup v) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          ((Ideal.span (initialForm v s w '' (I : Set (MvPolynomial (Fin n) K))) :
            Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring))) :
            Set (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring))) =
          initialForm v s w '' (I : Set (MvPolynomial (Fin n) K)) := by
  sorry

end OMA.S_mo_510062
