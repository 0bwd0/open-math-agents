import Mathlib
/-! # Epimorphisms in Kleisli categories
https://mathoverflow.net/questions/455320

For the writer monad of a group G on sets, the unit is b ↦ (1,b) and
multiplication multiplies the two labels. -/
namespace OMA.S_mo_455320
universe u

def bindMap {G A B D : Type u} [Group G] (r : A → G × B) (s : B → G × D) (a : A) : G × D :=
  ((r a).1 * (s (r a).2).1, (s (r a).2).2)

def WriterEpi {G A B : Type u} [Group G] (r : A → G × B) : Prop :=
  ∀ (D : Type u) (s t : B → G × D), bindMap r s = bindMap r t → s = t

/-- Second projection of the set-theoretic pullback of r along the unit. -/
def unitProjection {G A B : Type u} [Group G] (r : A → G × B) :
    {p : A × B // r p.1 = (1, p.2)} → B := fun p => p.val.2

theorem main : ∀ (G : Type u) [Group G],
    (∀ (A B : Type u) (r : A → G × B), WriterEpi r ↔ Function.Surjective (fun a => (r a).2)) ∧
    (∀ (g : G), g ≠ 1 → ∀ (B : Type u) [Nonempty B],
      WriterEpi (fun b : B => (g,b)) ∧ ¬ Function.Surjective (unitProjection (fun b : B => (g,b)))) := by sorry
end OMA.S_mo_455320
