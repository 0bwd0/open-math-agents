import Mathlib

/-! # Asymmetric universal property for tensor products
https://mathoverflow.net/questions/343787

For the two components of an oplax splitting, the quotient represents additive
families compatible with splitting. This needs no coherence axioms on the
binary maps and hence applies in particular to every oplax monoidal family.
-/
namespace OMA.S_mo_343787
universe u v w
variable {A : Type u} [AddCommGroup A] [DecidableEq A]
variable (B : A → Type v) [∀ a, AddCommGroup (B a)]
variable (l : ∀ a b : A, B (a+b) →+ B a) (r : ∀ a b : A, B (a+b) →+ B b)

def relations : Set (DirectSum A B) :=
  {z | ∃ a b : A, ∃ x : B (a+b), z = DirectSum.of B (a+b) x -
    (DirectSum.of B a (l a b x) + DirectSum.of B b (r a b x))}

abbrev Tensor := (DirectSum A B) ⧸ AddSubgroup.closure (relations B l r)

noncomputable def incl (a : A) : B a →+ Tensor B l r :=
  (QuotientAddGroup.mk' _).comp (DirectSum.of B a)

theorem main : ∀ (C : Type w) [AddCommGroup C] (g : ∀ a : A, B a →+ C),
    (∀ a b (x : B (a+b)), g (a+b) x = g a (l a b x) + g b (r a b x)) ↔
    ∃! h : Tensor B l r →+ C, ∀ a x, h (incl B l r a x) = g a x := by sorry
end OMA.S_mo_343787
