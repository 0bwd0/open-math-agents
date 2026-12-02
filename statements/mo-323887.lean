import Mathlib

/-!
# A relative version of Ore's theorem on distributive subgroup lattices

Source: https://mathoverflow.net/questions/323887
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Sebastien Palcoux, MathOverflow 323887, 2019). Ore's theorem: a group `G` is locally
cyclic iff its subgroup lattice is distributive. Let `G` be a group and `H` a subgroup. `G` is called
`H`-cyclic if there is `g ∈ G` such that `⟨H, g⟩ = G`, and locally `H`-cyclic if for any finite
subset `S ⊆ G` the subgroup `⟨H ∪ S⟩` is `H`-cyclic. Assume that the interval `[H, G]` of the
subgroup lattice is distributive. Question 1: is `G` locally `H`-cyclic?

The source also asks (Question 2) whether `G` is `H`-cyclic when `[H, G]` satisfies in addition a
finiteness condition (maximal condition, finite upper intervals, finite indices, or distinct indices);
a positive answer to Question 1 gives positive answers to those. All of them have a positive answer
when `[H, G]` is finite, and the case `H = ⊥` is Ore's theorem.

`main` states the affirmative answer to Question 1. A disproof is a group `G`, a subgroup `H` such
that `[H, G]` is distributive, and a finite set `S ⊆ G` such that `⟨H, g⟩ ≠ ⟨H ∪ S⟩` for every
`g ∈ G`.

Conventions:
* `G` is an arbitrary group, in any universe, and `H : Subgroup G`.
* The interval `[H, G]` is the set of subgroups of `G` containing `H`. It is closed under `⊓` and
  `⊔` of `Subgroup G`, so as a lattice it is distributive exactly when
  `A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)` for all `A, B, C` containing `H`.
* `⟨H ∪ S⟩ = H ⊔ Subgroup.closure S` and `⟨H, g⟩ = H ⊔ Subgroup.zpowers g`. An element `g` with
  `⟨H, g⟩ = ⟨H ∪ S⟩` automatically lies in `⟨H ∪ S⟩`.
-/

namespace OMA.S_mo_323887

universe u

/-- The interval `[H, G]` of the subgroup lattice of `G` is distributive. -/
def IntervalDistributive {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ A B C : Subgroup G, H ≤ A → H ≤ B → H ≤ C → A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)

/-- `G` is locally `H`-cyclic: for every finite `S ⊆ G` there is `g` with `⟨H, g⟩ = ⟨H ∪ S⟩`. -/
def LocallyRelCyclic {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ S : Finset G, ∃ g : G, H ⊔ Subgroup.zpowers g = H ⊔ Subgroup.closure (S : Set G)

/-- If the interval `[H, G]` is distributive, then `G` is locally `H`-cyclic. -/
theorem main :
    ∀ (G : Type u) [Group G] (H : Subgroup G), IntervalDistributive H → LocallyRelCyclic H := by
  sorry

end OMA.S_mo_323887
