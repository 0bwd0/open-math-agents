import Mathlib
/-! # Commutator of a group element on a vector space
https://mathoverflow.net/questions/460268

Realize vectors as translations and group elements as linear permutations.
-/
namespace OMA.S_mo_460268
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
def translation (v : V) : Equiv.Perm V where
  toFun x := v + x
  invFun x := -v + x
  left_inv x := by simp [← add_assoc]
  right_inv x := by simp [← add_assoc]

def permComm (a b : Equiv.Perm V) : Equiv.Perm V := a * b * a⁻¹ * b⁻¹

theorem main : ∀ (π : G →* V ≃ₗ[K] V) (g : G),
    (∀ v : V, permComm (π g).toEquiv (translation v) = translation (π g v - v)) ∧
    {w : V | ∃ v : V, permComm (π g).toEquiv (translation v) = translation w} =
      (Submodule.span K (Set.range (fun v : V => π g v - v)) : Set V) := by sorry
end OMA.S_mo_460268
