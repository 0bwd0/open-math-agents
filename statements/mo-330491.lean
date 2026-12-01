import Mathlib
/-! # Special monomorphism to encode the inclusion of topological submonoids
https://mathoverflow.net/questions/330491

Use the discrete free monoid on one generator as a probe. Test right lifting
against arrows which are surjective on morphisms out of this probe.
Additive notation does not impose commutativity.
-/
namespace OMA.S_mo_330491

structure Arrow (A B : Type) [AddMonoid A] [AddMonoid B] [TopologicalSpace A] [TopologicalSpace B] extends A →+ B where
  cont : Continuous toFun

namespace Arrow
variable {A B C : Type} [AddMonoid A] [AddMonoid B] [AddMonoid C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
def comp (g : Arrow B C) (f : Arrow A B) : Arrow A C :=
  ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, g.cont.comp f.cont⟩
end Arrow

variable {A B : Type} [AddMonoid A] [AddMonoid B] [TopologicalSpace A] [TopologicalSpace B]
def ProbeCover (e : Arrow A B) : Prop := Function.Surjective (fun h : Arrow ℕ A => e.comp h)

def IsMono (m : Arrow A B) : Prop := ∀ (T : Type) [AddMonoid T] [TopologicalSpace T] [ContinuousAdd T], Function.Injective (fun h : Arrow T A => m.comp h)

def LiftingMono (m : Arrow A B) : Prop := IsMono m ∧
  ∀ (X Y : Type) [AddMonoid X] [AddMonoid Y] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousAdd X] [ContinuousAdd Y]
    (e : Arrow X Y), ProbeCover e → ∀ (a : Arrow X A) (b : Arrow Y B), m.comp a = b.comp e → ∃ d : Arrow Y A, d.comp e = a ∧ m.comp d = b

def D := NNReal
noncomputable instance : AddMonoid D := inferInstanceAs (AddMonoid NNReal)
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
noncomputable def i : Arrow NNReal ℝ := ⟨⟨⟨NNReal.toReal, rfl⟩, fun _ _ => rfl⟩, NNReal.continuous_coe⟩
noncomputable def j : Arrow D ℝ := ⟨i.toAddMonoidHom, continuous_of_discreteTopology⟩

theorem main : LiftingMono i ∧ IsMono j ∧ ¬ LiftingMono j := by sorry
end OMA.S_mo_330491
