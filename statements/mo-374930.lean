import Mathlib

/-! # On exactness of associating smooth representation-functor
https://mathoverflow.net/questions/374930

A sufficient condition on a short exact sequence: the middle action is unitary
on a Hilbert space and the kernel is closed. No continuity in the group
variable is assumed. -/
namespace OMA.S_mo_374930

def Smooth {G E : Type*} [Group G] [TopologicalSpace G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (v : E) : Prop :=
  ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ K, ρ g v = v

theorem main : ∀ (G A B C : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] [AddCommGroup C] [Module ℂ C]
    (α : Representation ℂ G A) (β : Representation ℂ G B) (γ : Representation ℂ G C)
    (i : A →ₗ[ℂ] B) (p : B →ₗ[ℂ] C),
    (∀ g x, i (α g x) = β g (i x)) → (∀ g x, p (β g x) = γ g (p x)) →
    Function.Injective i → LinearMap.range i = LinearMap.ker p → Function.Surjective p →
    (∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y) → IsClosed (LinearMap.ker p : Set B) →
    Function.Injective (fun x : {a // Smooth α a} => i x.val) ∧
    (∀ b, Smooth β b → (p b = 0 ↔ ∃ a, Smooth α a ∧ i a = b)) ∧
    (∀ c, Smooth γ c → ∃ b, Smooth β b ∧ p b = c) := by sorry

end OMA.S_mo_374930
