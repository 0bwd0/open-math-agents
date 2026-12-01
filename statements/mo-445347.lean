import Mathlib

/-!
# Which cellular embeddings of Eulerian graphs have bipartite duals?
https://mathoverflow.net/questions/445347

We use orientable combinatorial maps: the vertex discs are the rotation cycles,
the edge bands pair reverse darts, and the boundary walks are capped by face
discs. The test uses only primal darts: double the dart set, making each
rotation step and each edge reversal switch sheets, and test reachability.
-/
namespace OMA.S_mo_445347

def Move {D : Type} (r s : Equiv.Perm D) (x y : D) : Prop := y = r x ∨ y = s x

def LiftMove {D : Type} (r s : Equiv.Perm D) (x y : D × Bool) : Prop :=
  Move r s x.1 y.1 ∧ y.2 = !x.2

/-- A map constant around each face cycle is a colouring of the faces themselves.
The two darts of each edge represent its two incident faces, including multiplicity. -/
def BipartiteDual {D : Type} (r s : Equiv.Perm D) : Prop :=
  ∃ c : D → Bool, (∀ x, c (s (r x)) = c x) ∧ (∀ x, c (r x) ≠ c x)

theorem main : ∀ {D : Type} [Fintype D] (r s : Equiv.Perm D),
    Function.Involutive r → (∀ d, r d ≠ d) →
    (∀ x y, Relation.EqvGen (Move r s) x y) →
    (∀ d, Even (Function.minimalPeriod s d)) → ∀ base : D,
    BipartiteDual r s ↔ ¬ Relation.EqvGen (LiftMove r s) (base, false) (base, true) := by sorry

end OMA.S_mo_445347
