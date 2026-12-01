import Mathlib

/-! # Logical content of Gauss's Lemma (arithmetic)
https://mathoverflow.net/questions/462317

In the divisibility preorder the product is an additional multiplicative
connective (not the lattice conjunction). Entailing a product admits a
splitting rule. When the antecedent and the first factor have bottom meet,
the first piece can contribute only bottom, the unit of the product.
-/
namespace OMA.S_mo_462317

def Entails (a b : ℤ) : Prop := a ∣ b

def Incompatible (a b : ℤ) : Prop :=
  ∀ d : ℤ, Entails d a → Entails d b → Entails d 1

theorem main :
    (∀ a b : ℤ, Incompatible a b ↔ Int.gcd a b = 1) ∧
    (∀ a b c : ℤ, Entails a (b * c) ↔
      ∃ x y : ℤ, a = x * y ∧ Entails x b ∧ Entails y c) ∧
    (∀ a b c : ℤ, Entails a (b * c) → Incompatible a b → Entails a c) := by sorry

end OMA.S_mo_462317
