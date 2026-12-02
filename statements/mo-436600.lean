import Mathlib

namespace OMA.S_mo_436600

universe u v

abbrev Variables (n m : ℕ) := Fin (n + 1) ⊕ Fin (m + 1)

abbrev BigradedRing (k : Type u) [Field k] (n m : ℕ) :=
  MvPolynomial (Variables n m) k

def monomialBidegree {n m : ℕ} (e : Variables n m →₀ ℕ) : ℤ × ℤ :=
  (∑ i : Fin (n + 1), (e (Sum.inl i) : ℤ),
   ∑ j : Fin (m + 1), (e (Sum.inr j) : ℤ))

structure Bigrading {k : Type u} [Field k] {n m : ℕ}
    (M : Type v) [AddCommGroup M] [Module (BigradedRing k n m) M] where
  piece : ℤ × ℤ → AddSubmonoid M
  internal : DirectSum.IsInternal piece
  monomial_smul :
    ∀ (e : Variables n m →₀ ℕ) (c : k) (d : ℤ × ℤ) (x : M),
      x ∈ piece d → MvPolynomial.monomial e c • x ∈ piece (monomialBidegree e + d)

def PreservesBidegree {k : Type u} [Field k] {n m : ℕ} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    [Module (BigradedRing k n m) M] [Module (BigradedRing k n m) N]
    (G : Bigrading (k := k) (n := n) (m := m) M)
    (H : Bigrading (k := k) (n := n) (m := m) N)
    (f : M →ₗ[BigradedRing k n m] N) : Prop :=
  ∀ d x, x ∈ G.piece d → f x ∈ H.piece d

def HasFiniteHomogeneousBasis {k : Type u} [Field k] {n m : ℕ} {M : Type v}
    [AddCommGroup M] [Module (BigradedRing k n m) M]
    (G : Bigrading (k := k) (n := n) (m := m) M) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Fin r) (BigradedRing k n m) M),
    ∀ i, ∃ d, b i ∈ G.piece d

/--
Carnby asked about Hilbert's syzygy theorem in the bigraded case.
https://mathoverflow.net/questions/436600

Every finitely generated bigraded module over the indicated polynomial ring over a field
has a free resolution of length at most n + m + 2, with a finite bihomogeneous basis
in each term and with all maps of bidegree (0,0).

The opening sentence lists X₀ through Xₙ and Y₀ through Yₘ. These are the two summands of
the variable type, so n and m are nonnegative integers. Its usual bigraded structure
assigns degrees (1,0) and (0,1) to the X and Y blocks respectively. The same paragraph
uses integer degrees a and b for the pieces of M, so the module is an internal direct
sum over ℤ × ℤ. Compatibility is expressed for monomials with coefficients, including
constant monomials. Additivity then gives compatibility for all homogeneous polynomials.

The displayed sequence has L₀ through Lₙ₊ₘ₊₁ followed on the left by K. The closing
question asks for a resolution of this sort with a bihomogeneous basis in every free
term. This puts the last possible free term in degree n + m + 2. Terms beyond it are
zero, so exactness at that last term expresses injectivity of the leftmost map.
The sentence describing the maps requires them to have bidegree (0,0), which is
expressed by preserving each piece, including for the map onto M.

Not stated here: existence of the Hilbert polynomial motivates the question, and the
extension to multigradings is a separate part beyond the bigraded theorem in the title.

Numerical controls used the Koszul resolution of the residue field over 𝔽₂. For
(n,m) = (0,0) with the residue field in bidegree (0,0), and for (n,m) = (1,1) with
the residue field in bidegree (-1,2), the checks compared the rank of each incoming
map with the dimension of the term minus the rank of the outgoing map in all
36 bidegrees in [-2,3] × [-2,3]. They also checked surjectivity onto the residue field.
-/
theorem main :
    ∀ (k : Type u) [Field k] (n m : ℕ)
    (M : Type v) [AddCommGroup M] [Module (BigradedRing k n m) M]
    [Module.Finite (BigradedRing k n m) M]
    (G : Bigrading (k := k) (n := n) (m := m) M),
    ∃ (F : ℕ → ModuleCat.{u} (BigradedRing k n m))
      (grading : ∀ i, Bigrading (k := k) (n := n) (m := m) (F i))
      (d : ∀ i, F (i + 1) →ₗ[BigradedRing k n m] F i)
      (ε : F 0 →ₗ[BigradedRing k n m] M),
      (∀ i, HasFiniteHomogeneousBasis (grading i)) ∧
      (∀ i, n + m + 2 < i → Subsingleton (F i)) ∧
      (∀ i, PreservesBidegree (grading (i + 1)) (grading i) (d i)) ∧
      PreservesBidegree (grading 0) G ε ∧
      (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
      Function.Exact (d 0) ε ∧ Function.Surjective ε := by
  sorry

end OMA.S_mo_436600
