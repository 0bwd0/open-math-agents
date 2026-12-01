import Mathlib
/-! # Group extension with finite abelian group
https://mathoverflow.net/questions/273748

A finite multiplication-table formula for the number up to abstract isomorphism.
The search uses fibre coordinates on N × A; only the first coordinate of
(1,a)(m,b) has to be enumerated. Duplicate tables are removed by taking the
set of all relabellings (not just relabellings of exact sequences).
-/
namespace OMA.S_mo_273748
variable {N A : Type*} [CommGroup N] [CommGroup A]
def table (u : A → N → A → N) (x y : N × A) : N × A :=
  (x.1 * u x.2 y.1 y.2, x.2 * y.2)
def good (u : A → N → A → N) : Prop :=
  (∀ m b, u 1 m b = m) ∧ (∀ a, u a 1 1 = 1) ∧
  (∀ x y z, table u (table u x y) z = table u x (table u y z)) ∧
  (∀ x, ∃ y, table u y x = 1)
variable {X : Type*}
def relabel (e : Equiv.Perm X) (t : X → X → X) (x y : X) : X :=
  e (t (e.symm x) (e.symm y))
noncomputable def code [Fintype X] (t : X → X → X) : Finset (X → X → X) := by
  classical
  exact Finset.univ.image (fun e => relabel e t)
noncomputable def codes (N A : Type*) [CommGroup N] [CommGroup A] [Fintype N] [Fintype A] : Finset (Finset ((N × A) → (N × A) → N × A)) := by
  classical
  exact (Finset.univ.filter (@good N A _ _)).image (fun u => code (table u))
def extension (N A G : Type*) [Group N] [Group A] [Group G] : Prop :=
  ∃ (i : N →* G) (p : G →* A), Function.Injective i ∧ Function.Surjective p ∧ i.range = p.ker

theorem main : ∀ (N A : Type) [CommGroup N] [CommGroup A] [Fintype N] [Fintype A],
    ∃ (R : Fin (codes N A).card → Type) (grp : ∀ j, Group (R j)),
      (∀ j, extension N A (R j)) ∧
      (∀ (G : Type) [Group G], extension N A G ↔ ∃! j, Nonempty (G ≃* R j)) := by sorry
end OMA.S_mo_273748
