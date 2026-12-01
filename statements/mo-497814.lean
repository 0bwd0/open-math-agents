import Mathlib

/-!
# Is the last index in the “length $k$” part of the Adem expansion of $Sq^nSq^I$ with $|I| = k$ greater or equal than $i_k$?
[Source](https://mathoverflow.net/questions/497814)
-/

namespace OMA.S_mo_497814

/-- An admissible sequence of positive indices `I = (i₁, ..., iₖ)` satisfies
`iᵣ ≥ 2 * iᵣ₊₁` for all `1 ≤ r < k`, and `iₖ > 0`. -/
def IsAdmissible : List ℕ → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: rest => 2 * b ≤ a ∧ IsAdmissible (b :: rest)

/-- Defining relations of the mod-2 Steenrod algebra on `FreeAlgebra (ZMod 2) ℕ`:
`Sq⁰ = 1` and the Adem relations for `0 < a < 2 * b`. -/
inductive AdemRel : FreeAlgebra (ZMod 2) ℕ → FreeAlgebra (ZMod 2) ℕ → Prop
  | sq_zero : AdemRel (FreeAlgebra.ι (ZMod 2) 0) 1
  | adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
      AdemRel
        (FreeAlgebra.ι (ZMod 2) a * FreeAlgebra.ι (ZMod 2) b)
        (∑ c ∈ Finset.range (a / 2 + 1),
          ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
            (FreeAlgebra.ι (ZMod 2) (a + b - c) * FreeAlgebra.ι (ZMod 2) c))

/-- The mod-2 Steenrod algebra `𝒜₂`, defined as the quotient of the free `ZMod 2`-algebra
on `{Sqⁿ | n ∈ ℕ}` by `Sq⁰ = 1` and the Adem relations. -/
abbrev SteenrodAlgebra := RingQuot AdemRel

/-- The Steenrod square `Sqⁿ` in `𝒜₂`. -/
noncomputable def sq (n : ℕ) : SteenrodAlgebra :=
  RingQuot.mkAlgHom (ZMod 2) AdemRel (FreeAlgebra.ι (ZMod 2) n)

/-- The monomial `Sq^I = Sq^{i₁} ⋯ Sq^{iₖ}` in `𝒜₂`. -/
noncomputable def sqSeq (I : List ℕ) : SteenrodAlgebra :=
  (I.map sq).prod

theorem main :
    ∀ (n : ℕ) (I : List ℕ),
      IsAdmissible I →
      (hne : I ≠ []) →
      ∃ S : Finset (List ℕ),
        (∀ J ∈ S, IsAdmissible J) ∧
        sq n * sqSeq I = ∑ J ∈ S, sqSeq J ∧
        (∀ J ∈ S, J.length = I.length ∨ J.length = I.length + 1) ∧
        (∀ J ∈ S, J.length = I.length →
          ∀ (hJ : J ≠ []), I.getLast hne ≤ J.getLast hJ) := by
  sorry

end OMA.S_mo_497814
