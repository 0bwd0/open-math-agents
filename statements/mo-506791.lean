import Mathlib
/-! # When does a localization functor respect coproducts?
https://mathoverflow.net/questions/506791
-/
namespace OMA.S_mo_506791
open CategoryTheory CategoryTheory.Limits
/-- Counterexample to the proposed sufficient condition, with locally small localization. -/
theorem main : ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
    (_ : HasCoproducts.{0} C) (W : MorphismProperty C) (L : C ⥤ D),
    W.ContainsIdentities ∧ (∀ (I : Type) (X Y : I → C) (f : ∀ i, X i ⟶ Y i),
      (∀ i, W (f i)) → W (Limits.Sigma.map f)) ∧ L.IsLocalization W ∧
      ¬ PreservesColimitsOfShape (Discrete ℕ) L := by sorry
end OMA.S_mo_506791
