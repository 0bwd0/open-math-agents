import Mathlib

/-!
Source: https://mathoverflow.net/questions/427522

The concrete converse in this question asks whether a symmetry of the
ordinary character table of a finite group lifts to an outer automorphism
whenever it matches conjugacy classes with isomorphic centralizers.
We encode an irreducible character by the character of a finite-dimensional
complex representation whose character inner product with itself is one.
The displayed sum multiplies this inner product by the group order.

The column permutation is represented on group elements and must preserve and
reflect conjugacy. Corresponding classes with isomorphic centralizers have
the same size, so their bijections can always be represented this way.
A simultaneous permutation of the rows must preserve every entry.
Lifting means that a group automorphism has the indicated effect on classes. The
inner automorphisms act trivially on all columns, and distinct character rows
are distinct functions on the columns. The formal claim concerns the proposed
centralizer criterion in the broader question about the kernel and image.
Already answered at the source in substance, by a comment: there is no posted
answer, but a comment notes that the Galois group of the cyclotomic field acts
by symmetries of the character table that usually do not come from
automorphisms. Such a symmetry sends the class of g to the class of a power of
g coprime to its order, which has the same centralizer, so the comment already
points to a negative answer, though it names no specific group. This pair
checks one explicit counterexample. A second comment notes that the map from
outer automorphisms need not be injective; that part is not formalized here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_427522

def Row (G : Type) [Group G] [Fintype G] :=
  {χ : G → ℂ // (∃ V : FDRep.{0} ℂ G, V.character = χ) ∧
    ∑ g : G, χ g * χ g⁻¹ = (Fintype.card G : ℂ)}

def TableSymmetry {G : Type} [Group G] [Fintype G] (p : Equiv.Perm G) : Prop :=
  (∀ g h, IsConj (p g) (p h) ↔ IsConj g h) ∧
  ∃ r : Equiv.Perm (Row G), ∀ χ g, (r χ).val (p g) = χ.val g

theorem main : ∀ (G : Type) [Group G] [Fintype G] (p : Equiv.Perm G),
    TableSymmetry p →
    (∀ g : G, Nonempty (Subgroup.centralizer ({g} : Set G) ≃*
      Subgroup.centralizer ({p g} : Set G))) →
    ∃ a : MulAut G, ∀ g, IsConj (a g) (p g) := by
  sorry

end OMA.S_mo_427522

