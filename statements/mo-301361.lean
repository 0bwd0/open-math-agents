import Mathlib

namespace OMA.S_mo_301361

open scoped BigOperators

variable {V : Type*}

abbrev Simplex (K : AbstractSimplicialComplex V) (n : ℕ) :=
  {s : Finset V // s ∈ K.faces ∧ s.card = n + 1}

noncomputable instance [Fintype V] (K : AbstractSimplicialComplex V) (n : ℕ) :
    Fintype (Simplex K n) := by
  classical
  unfold Simplex
  exact Fintype.ofFinite _

def oneSkeleton [DecidableEq V] (K : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ K.faces
  symm := ⟨by
    intro u v h
    refine ⟨Ne.symm h.1, ?_⟩
    rw [Finset.pair_comm v u]
    exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def spanningTreeCount (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

def boundary [LinearOrder V] (K : AbstractSimplicialComplex V) (n : ℕ) :
    Matrix (Simplex K n) (Simplex K (n + 1)) ℤ :=
  fun t s =>
    ∑ v ∈ s.val, if s.val.erase v = t.val then
      (-1 : ℤ) ^ (s.val.filter (fun w => w < v)).card
    else 0

noncomputable def oneCycles [Fintype V] [LinearOrder V] (K : AbstractSimplicialComplex V) :
    Submodule ℤ (Simplex K 1 → ℤ) :=
  LinearMap.ker (boundary K 0).mulVecLin

noncomputable abbrev reducedHomologyOne [Fintype V] [LinearOrder V]
    (K : AbstractSimplicialComplex V) :=
  (oneCycles K) ⧸
    (LinearMap.range (boundary K 1).mulVecLin).comap (oneCycles K).subtype

/--
Beverlie, https://mathoverflow.net/questions/301361.

For a finite connected graph G that is the one-skeleton of a two-dimensional simplicial
complex K with zero second reduced homology and first reduced homology cyclic of order m,
the determinant of the transpose of the second boundary matrix times that matrix is
m squared times the number of spanning trees of G.

* The opening sentence gives a finite connected graph. It is a simple graph on a finite
  vertex type, as required of the one-skeleton in the next sentence.
* The second sentence gives K of dimension two with one-skeleton G. K is an abstract
  simplicial complex on the same vertex type. Dimension two means that some face has
  three vertices and every face has at most three. The one-skeleton has an edge for
  each two-element face.
* The second sentence gives the homology groups and the following paragraph specifies
  reduced simplicial homology. The coefficients are integers, and in degrees one
  and two reduction gives the ordinary simplicial homology groups. With no 3-simplices,
  the second homology is the kernel of the second boundary map. The first homology is
  the group of 1-cycles modulo the image of the second boundary map, pulled back along
  the inclusion of cycles. The cyclic group Z_m is the additive group of ZMod m for
  positive m, in agreement with the use of torsion in the answer.
* The requested determinant uses simplex bases. A linear order on the vertices fixes
  the orientations for these bases. Deleting a vertex has sign (-1) to the power of
  the number of earlier vertices in its simplex. Every finite vertex set can be ordered,
  and reversing a simplex orientation preserves the Gram determinant.
* The paragraph defining k(G) counts spanning trees. They are connected acyclic
  subgraphs with the same vertex type as G.

Numerical controls used exact integer boundary matrices and enumerated spanning trees.
The boundary matrices composed to zero, and the absolute determinant on the rows outside
one spanning tree gave the first homology order. For a filled triangle, two triangles
sharing an edge, and the six-vertex triangulation of the real projective plane, the
pairs (m, tree count) were (1, 3), (1, 8), and (2, 1296). The Gram determinants were
3, 8, and 5184, respectively, agreeing with m squared times the tree count.
-/
theorem main :
    ∀ (V : Type*) [Fintype V] [LinearOrder V]
      (G : SimpleGraph V) (K : AbstractSimplicialComplex V) (m : ℕ),
      0 < m → G.Connected → oneSkeleton K = G →
      (∀ s ∈ K.faces, s.card ≤ 3) → Nonempty (Simplex K 2) →
      LinearMap.ker (boundary K 1).mulVecLin = ⊥ →
      Nonempty (reducedHomologyOne K ≃+ ZMod m) →
      ((boundary K 1).transpose * boundary K 1).det =
        (m : ℤ) ^ 2 * (spanningTreeCount G : ℤ) := by
  sorry

end OMA.S_mo_301361
