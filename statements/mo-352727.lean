import Mathlib

/-!
# Set of orthogonal complements to open set in $Gr(k,\mathbb{C}^n)$ open in $Gr(n-k,\mathbb{C}^n)$?
[Source](https://mathoverflow.net/questions/352727)

We formalize the complex Grassmannian `Gr n k` of `k`-dimensional subspaces of
`ℂⁿ = EuclideanSpace ℂ (Fin n)` with its Zariski topology induced by the Plücker embedding
(vanishing loci of families of homogeneous polynomials in the `k × k` Plücker coordinates),
and show that the Hermitian orthogonal complement map `u ↦ uᗮ` sends every Zariski open
dense subset of `Gr(k, ℂⁿ)` to a Zariski open dense subset of `Gr(n - k, ℂⁿ)`.
-/

namespace OMA.S_mo_352727

noncomputable section

/-- The Grassmannian of `k`-dimensional complex subspaces of `ℂⁿ`. -/
abbrev Gr (n k : ℕ) :=
  { u : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ u = k }

/-- Index type for the `C(n, k)` Plücker coordinates of `Gr(k, ℂⁿ)`. -/
abbrev PluckerIdx (n k : ℕ) :=
  { s : Finset (Fin n) // s.card = k }

/-- Matrix whose columns are the vectors of a basis `b` of `u`. -/
def basisMatrix {n k : ℕ} (u : Gr n k) (b : Module.Basis (Fin k) ℂ u.1) :
    Matrix (Fin n) (Fin k) ℂ :=
  Matrix.of fun i j => (b j : EuclideanSpace ℂ (Fin n)) i

/-- Plücker coordinates of `u ∈ Gr(k, ℂⁿ)` (well-defined up to a nonzero scalar). -/
def plucker {n k : ℕ} (u : Gr n k) (I : PluckerIdx n k) : ℂ :=
  ((basisMatrix u (Module.finBasisOfFinrankEq ℂ u.1 u.2)).submatrix
    (I.1.orderEmbOfFin I.2) id).det

/-- A subset of `Gr(k, ℂⁿ)` is Zariski closed if it is the common vanishing locus of a set
of homogeneous polynomials in the Plücker coordinates. -/
def IsZariskiClosed {n k : ℕ} (Z : Set (Gr n k)) : Prop :=
  ∃ S : Set (Σ d : ℕ, { f : MvPolynomial (PluckerIdx n k) ℂ // f.IsHomogeneous d }),
    ∀ u : Gr n k, u ∈ Z ↔ ∀ p ∈ S, MvPolynomial.eval (plucker u) p.2.1 = 0

/-- The Zariski topology on `Gr(k, ℂⁿ)`. -/
def zariskiTopology (n k : ℕ) : TopologicalSpace (Gr n k) :=
  TopologicalSpace.ofClosed { Z | IsZariskiClosed Z }
    ⟨{⟨0, ⟨1, MvPolynomial.isHomogeneous_one (PluckerIdx n k) ℂ⟩⟩}, by intro u; simp⟩
    (by
      intro A hA
      choose S hS using fun Z (hZ : Z ∈ A) => hA hZ
      refine ⟨⋃ Z, ⋃ hZ : Z ∈ A, S Z hZ, fun u => ?_⟩
      simp only [Set.mem_sInter, Set.mem_iUnion, forall_exists_index]
      constructor
      · intro hu p Z hZ hp
        exact (hS Z hZ u).mp (hu Z hZ) p hp
      · intro hu Z hZ
        exact (hS Z hZ u).mpr fun p hp => hu p Z hZ hp)
    (by
      rintro A ⟨S₁, hS₁⟩ B ⟨S₂, hS₂⟩
      refine ⟨{ r | ∃ p ∈ S₁, ∃ q ∈ S₂,
        r = ⟨p.1 + q.1, ⟨p.2.1 * q.2.1, p.2.2.mul q.2.2⟩⟩ }, fun u => ?_⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, hS₁, hS₂]
      constructor
      · rintro (hA | hB) _ ⟨p, hp, q, hq, rfl⟩
        · simp [hA p hp]
        · simp [hB q hq]
      · intro h
        by_contra hAB
        push Not at hAB
        obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hAB
        have := h _ ⟨p, hp, q, hq, rfl⟩
        simp [hp0, hq0] at this)

/-- The Hermitian orthogonal complement map `Gr(k, ℂⁿ) → Gr(n - k, ℂⁿ)`. -/
def orthoCompl (n k : ℕ) (hk : k ≤ n) (u : Gr n k) : Gr n (n - k) :=
  ⟨u.1ᗮ, by
    have h := Submodule.finrank_add_finrank_orthogonal u.1
    rw [u.2, finrank_euclideanSpace, Fintype.card_fin] at h
    omega⟩

end

theorem main : ∀ (n k : ℕ) (hk : k ≤ n) (U : Set (Gr n k)),
    @IsOpen (Gr n k) (zariskiTopology n k) U →
    @Dense (Gr n k) (zariskiTopology n k) U →
    @IsOpen (Gr n (n - k)) (zariskiTopology n (n - k)) (orthoCompl n k hk '' U) ∧
    @Dense (Gr n (n - k)) (zariskiTopology n (n - k)) (orthoCompl n k hk '' U) := by
  sorry

end OMA.S_mo_352727
