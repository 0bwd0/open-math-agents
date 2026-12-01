import Mathlib
/-! # Are semi-Abelian categories in the sense of Palamodov regular?
https://mathoverflow.net/questions/272537 -/
namespace OMA.S_mo_272537
open CategoryTheory CategoryTheory.Limits
universe v u
theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasKernels C] [HasCokernels C],
    (∀ {A B : C} (f : A ⟶ B), Mono (Abelian.coimageImageComparison f) ∧
      Epi (Abelian.coimageImageComparison f)) →
    (∀ {A B D : C} (e : A ⟶ D) (g : B ⟶ D), StrongEpi e → HasPullback e g) ∧
    (∀ {A B : C} (f : A ⟶ B), ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B),
      IsRegularEpi e ∧ Mono m ∧ e ≫ m = f) := by sorry
end OMA.S_mo_272537
