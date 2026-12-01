import Mathlib

/-!
# What is final uniformity in general?
[Source](https://mathoverflow.net/questions/471104)
-/

namespace OMA.S_mo_471104

universe u v w z

/-- Explicit characterization of entourages of the final uniformity on `X` induced by a family
of maps `f i : Y i → X` from uniform spaces `(Y i, uY i)`: a subset `U ⊆ X × X` is an entourage
of the final uniformity iff there is a sequence of reflexive, symmetric relations `seq n` with
`seq 0 ⊆ U`, `seq (n + 1) ○ seq (n + 1) ⊆ seq n`, and `(f i × f i)⁻¹(seq n)` an entourage of `Y i`
for all `n` and `i`. -/
def IsFinalEntourage {ι : Type u} {Y : ι → Type v} {X : Type w}
    (uY : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) (U : Set (X × X)) : Prop :=
  ∃ seq : ℕ → Set (X × X),
    seq 0 ⊆ U ∧
    (∀ n x, (x, x) ∈ seq n) ∧
    (∀ n x y, (x, y) ∈ seq n → (y, x) ∈ seq n) ∧
    (∀ n x y z, (x, y) ∈ seq (n + 1) → (y, z) ∈ seq (n + 1) → (x, z) ∈ seq n) ∧
    (∀ n i, Prod.map (f i) (f i) ⁻¹' seq n ∈ @uniformity (Y i) (uY i))

theorem main :
    ∀ (ι : Type u) (Y : ι → Type v) (X : Type w)
      (uY : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X),
      ∃ u : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (uY i) u (f i)) ∧
        (∀ v : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (uY i) v (f i)) → u ≤ v) ∧
        (∀ (Z : Type z) (uZ : UniformSpace Z) (g : X → Z),
          @UniformContinuous X Z u uZ g ↔ ∀ i, @UniformContinuous (Y i) Z (uY i) uZ (g ∘ f i)) ∧
        (∀ U : Set (X × X), U ∈ @uniformity X u ↔ IsFinalEntourage uY f U) := by
  sorry

end OMA.S_mo_471104
