import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.AsSubring

/-!
# I have a question on the definition of good primes in the paper of Cohen and Martinet

Source: https://mathoverflow.net/questions/370739

Let $R = \mathbb{Z}_{(p)}$, $A = \mathbb{Q}[\Gamma]$, and $B = R[\Gamma]$.
For each irreducible central idempotent $c$ below the given central idempotent $e$,
the ring $cB$ is an $R$-order in $cA$, whose identity is $c$. Its rational
scalar extension is $cA$. Its rational dimension is strictly less than
$|\Gamma|$ exactly when $c \ne 1$, and it is an order in $A$ exactly when $c = 1$.

The second condition in Definition 6.1 asks for maximality of this order in $cA$.
This holds exactly when no order of $A$ containing $B$ enlarges the $c$-component.
Equivalently, $cB$ equals the $c$-component of any given maximal order of $A$
containing $B$. The first condition in the definition is $c \in B$.
The characterization of the second condition holds independently of the first.
-/

namespace OMA.S_mo_370739

open scoped TensorProduct

/-- The elements of `ℤ` outside the prime ideal `(p)`. -/
def primeDenominators (p : ℕ) [Fact p.Prime] : Submonoid ℤ :=
  letI : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp Fact.out)
  (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl

/-- The localization `ℤ_(p)` embedded in `ℚ`. -/
noncomputable abbrev localIntegers (p : ℕ) [Fact p.Prime] : Subalgebra ℤ ℚ :=
  Localization.subalgebra ℚ (primeDenominators p) (by
    intro n hn
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    subst n
    exact hn (Ideal.zero_mem _))

/-- The localized group ring as the span of the canonical group basis over `ℤ_(p)`. -/
noncomputable def localizedGroupRing (p : ℕ) [Fact p.Prime] (Γ : Type*) [Group Γ] :
    Submodule (localIntegers p) (MonoidAlgebra ℚ Γ) :=
  Submodule.span (localIntegers p) (Set.range fun g : Γ => MonoidAlgebra.single g (1 : ℚ))

def IsCentralIdempotent {A : Type*} [Ring A] (c : A) : Prop :=
  IsIdempotentElem c ∧ ∀ a : A, Commute c a

/-- A primitive central idempotent occurring in the central idempotent `e`. -/
def IsIrreducibleComponent {A : Type*} [Ring A] (e c : A) : Prop :=
  c ≠ 0 ∧ IsCentralIdempotent c ∧ e * c = c ∧
    ∀ d : A, IsCentralIdempotent d → c * d = d → d = 0 ∨ d = c

/-- The rational subspace `cA`, with multiplication inherited from `A` and unit `c`. -/
def component {A : Type*} [Ring A] [Algebra ℚ A] (c : A) : Submodule ℚ A :=
  LinearMap.range (LinearMap.mulLeft ℚ c)

/-- The image of a lattice under left multiplication by `c`. -/
def project {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : A) (L : Submodule R A) : Submodule R A :=
  L.map (LinearMap.mulLeft R c)

/-- An order is a finite lattice spanning `cA), containing its identity and closed under
multiplication. In the usage below `R` is a domain with fraction field `ℚ`. -/
structure IsOrderIn {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra ℚ A]
    (c : A) (L : Submodule R A) : Prop where
  unit_mem : c ∈ L
  mul_mem : ∀ {x y : A}, x ∈ L → y ∈ L → x * y ∈ L
  fg : L.FG
  span_eq : Submodule.span ℚ (L : Set A) = component c

/-- Maximality among orders of the same algebra `cA`. -/
def IsMaximalOrderIn {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra ℚ A]
    (c : A) (L : Submodule R A) : Prop :=
  IsOrderIn c L ∧ ∀ M : Submodule R A, IsOrderIn c M → L ≤ M → M ≤ L

theorem main :
    ∀ (Γ : Type*) [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime]
      (e c : MonoidAlgebra ℚ Γ), IsCentralIdempotent e → IsIrreducibleComponent e c →
      let R := ↥(localIntegers p)
      let B := localizedGroupRing p Γ
      let L := project c B
      IsOrderIn c L ∧
      Nonempty ((ℚ ⊗[R] ↥L) ≃ₗ[ℚ] ↥(component c)) ∧
      (Module.finrank ℚ (ℚ ⊗[R] ↥L) < Nat.card Γ ↔ c ≠ 1) ∧
      (IsOrderIn (1 : MonoidAlgebra ℚ Γ) L ↔ c = 1) ∧
      (IsMaximalOrderIn c L ↔
        ∀ D : Submodule R (MonoidAlgebra ℚ Γ),
          IsOrderIn (1 : MonoidAlgebra ℚ Γ) D → B ≤ D → project c D ≤ L) ∧
      ∀ D : Submodule R (MonoidAlgebra ℚ Γ),
        IsMaximalOrderIn (1 : MonoidAlgebra ℚ Γ) D → B ≤ D →
        (IsMaximalOrderIn c L ↔ L = project c D) := by sorry

end OMA.S_mo_370739
