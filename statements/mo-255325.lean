import Mathlib

/-!
# Is coker (ker f) → ker (coker f) an isomorphism in pointed protomodular categories?

Source: https://mathoverflow.net/questions/255325

The question (first of its three numbered questions, the one the other two build on) asks:
"Does `Coker ker f ≅ Ker coker f` even hold in (finitely complete) pointed protomodular
categories?"  Here the arrow is the canonical comparison map from the cokernel of the kernel of
`f` (the abelian coimage) to the kernel of the cokernel of `f` (the abelian image), the one whose
invertibility is an axiom of abelian categories.  `main` is the affirmative claim: in every
finitely complete pointed protomodular category with cokernels, this comparison map is an
isomorphism for every morphism `f`.  (The second and third questions, about an equivalence with
"monic iff zero kernel" and about a characterisation, are not formalized: this first question is
the precise yes/no claim.)

Conventions and reading choices.
* Pointed: the category has a zero object (`HasZeroObject`).  The zero morphisms are taken as a
  `HasZeroMorphisms` instance; this structure is unique when it exists (it is a subsingleton), so
  it carries no extra choice.
* Finitely complete: `HasFiniteLimits`.
* The comparison map needs cokernels of `f` and of `ker f` to exist; the question presupposes
  them, and we assume `HasCokernels` (all cokernels exist).  The map itself is Mathlib's
  `CategoryTheory.Abelian.coimageImageComparison f : cokernel (kernel.ι f) ⟶ kernel (cokernel.π f)`,
  and "holds" means that it is an isomorphism (`IsIso`).
* Protomodular (Bourn) is not in Mathlib; it is defined below as `Protomodular` in its standard
  elementary form for categories with pullbacks: for every pullback of a split epimorphism `p`
  (with section `s`) along an arbitrary morphism `g`, the projection `g'` of the pullback to the
  domain of `p` and the section `s` are jointly extremal-epimorphic, i.e. every monomorphism
  through which both factor is an isomorphism.  (In a finitely complete category extremal and
  strong epimorphic families coincide, and this is equivalent to the change-of-base functors of
  the fibration of points reflecting isomorphisms.)
* Universes: objects in `Type 1`, morphisms in `Type` (the size of the usual large categories of
  small structures, e.g. groups); the question does not mention sizes.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_255325

/-- A category is protomodular (elementary form, for categories with pullbacks) when for every
pullback square
```
A' --g'--> A
|p'        |p
B' --g---> B
```
in which `p` is a split epimorphism with section `s` (`s ≫ p = 𝟙 B`), the pair `(g', s)` is jointly
extremal-epimorphic: every monomorphism `m : M ⟶ A` through which both `g'` and `s` factor is an
isomorphism. -/
def Protomodular (C : Type 1) [Category.{0} C] : Prop :=
  ∀ ⦃A B A' B' : C⦄ (p : A ⟶ B) (s : B ⟶ A) (g : B' ⟶ B) (g' : A' ⟶ A) (p' : A' ⟶ B'),
    s ≫ p = 𝟙 B → IsPullback g' p' p g →
    ∀ ⦃M : C⦄ (m : M ⟶ A), Mono m → (∃ a : A' ⟶ M, a ≫ m = g') → (∃ b : B ⟶ M, b ≫ m = s) →
      IsIso m

theorem main : ∀ (C : Type 1) [Category.{0} C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasFiniteLimits C] [HasCokernels C], Protomodular C →
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by sorry

end OMA.S_mo_255325
