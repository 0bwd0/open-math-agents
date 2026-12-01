import Mathlib
/-! # Cohomologically trivial modules over finite p-groups
https://mathoverflow.net/questions/477539

First question, with the witness group fixed to C₂. A linear involution is the
module action of its generator. The cyclic complete resolution alternates
1+g and g-1; the trivial subgroup has zero Tate cohomology automatically.
A direct torsion summand is equivalently the image of an equivariant retraction.
-/
namespace OMA.S_mo_477539
abbrev R := ℤ_[2]
def Tor {A : Type} [AddCommGroup A] (a : A) : Prop := ∃ n : ℕ, (2^n : ℕ) • a = 0
theorem main : ∃ (A : Type) (_ : AddCommGroup A) (_ : Module R A),
    Module.Finite R A ∧ ∃ g : A →ₗ[R] A,
      (∀ a, g (g a) = a) ∧
      (∀ a, g a = a ↔ ∃ b, b + g b = a) ∧
      (∀ a, a + g a = 0 ↔ ∃ b, g b - b = a) ∧
      ¬ ∃ e : A →ₗ[R] A, (∀ a, Tor (e a)) ∧ (∀ a, Tor a → e a = a) ∧
        (∀ a, e (g a) = g (e a)) := by sorry
end OMA.S_mo_477539
