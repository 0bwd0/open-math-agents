import Mathlib
/-! # Dedekind complete quotients of Riesz spaces
https://mathoverflow.net/questions/228786

A sufficient condition: the ideal is the kernel of a nonzero real-valued Riesz homomorphism. The quotient preorder below compares representatives modulo an ideal element.
-/
namespace OMA.S_mo_228786
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
def qLE (J : Submodule ℝ E) (a b : E ⧸ J) : Prop :=
  ∃ x y : E, J.mkQ x = a ∧ J.mkQ y = b ∧ x ≤ y

theorem main : ∀ (J : Submodule ℝ E),
    (∀ x y : E, y ∈ J → |x| ≤ |y| → x ∈ J) →
    (f : E →ₗ[ℝ] ℝ) → f ≠ 0 →
    (∀ x y, f (x ⊔ y) = f x ⊔ f y) → J = f.ker →
    ∀ S : Set (E ⧸ J), S.Nonempty → (∃ b, ∀ a ∈ S, qLE J a b) →
    ∃ c, (∀ a ∈ S, qLE J a c) ∧ ∀ b, (∀ a ∈ S, qLE J a b) → qLE J c b := by sorry
end OMA.S_mo_228786
