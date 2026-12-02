import Mathlib

namespace OMA.S_mo_162367

open MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A common trivializing cover, with a chosen member containing each point. -/
structure TrivializingCover (X : Type*) [TopologicalSpace X] where
  domain : X → Set X
  isOpen_domain : ∀ a, IsOpen (domain a)
  mem_domain : ∀ a, a ∈ domain a

/-- Holomorphic line bundle coordinates. The transition from frame b to frame a
multiplies the scalar coordinate by transition a b. -/
structure HolomorphicLineBundle (U : TrivializingCover X) where
  transition : X → X → X → ℂ
  holomorphic : ∀ a b,
    MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (transition a b) (U.domain a ∩ U.domain b)
  identity : ∀ a x, x ∈ U.domain a → transition a a x = 1
  cocycle : ∀ a b c x, x ∈ U.domain a → x ∈ U.domain b → x ∈ U.domain c →
    transition a b x * transition b c x = transition a c x

/-- A global section is given by its holomorphic scalar coordinates on the cover.
The functions are extended by zero off their respective domains. -/
def globalSections (U : TrivializingCover X) (g : X → X → X → ℂ) :
    Submodule ℂ (X → X → ℂ) where
  carrier := {f |
    (∀ a, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (f a) (U.domain a)) ∧
    (∀ a x, x ∉ U.domain a → f a x = 0) ∧
    (∀ a b x, x ∈ U.domain a → x ∈ U.domain b → f a x = g a b x * f b x)}
  zero_mem' := ⟨fun _ => mdifferentiableOn_const, by simp, by simp⟩
  add_mem' := by
    rintro f h ⟨hf, hfzero, hfglue⟩ ⟨hh, hhzero, hhglue⟩
    refine ⟨fun a => (hf a).add (hh a), ?_, ?_⟩
    · intro a x hx
      change f a x + h a x = 0
      rw [hfzero a x hx, hhzero a x hx, add_zero]
    · intro a b x ha hb
      change f a x + h a x = g a b x * (f b x + h b x)
      rw [hfglue a b x ha hb, hhglue a b x ha hb, mul_add]
  smul_mem' := by
    rintro c f ⟨hf, hfzero, hfglue⟩
    refine ⟨fun a => (hf a).const_smul c, ?_, ?_⟩
    · intro a x hx
      change c * f a x = 0
      rw [hfzero a x hx, mul_zero]
    · intro a b x ha hb
      change c * f a x = g a b x * (c * f b x)
      rw [hfglue a b x ha hb, mul_left_comm]

/-- Ampleness via a globally generated positive tensor power whose projective
section map separates points and has injective differential. The cross products
test equality of projective points. The ratios compute the differential in an
affine projective chart, using the frame at x throughout the neighborhood. -/
def IsAmple {U : TrivializingCover X} (L : HolomorphicLineBundle (d := d) U) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ (q : ℕ)
    (a : Fin q → globalSections (d := d) U (fun i j x => L.transition i j x ^ n)),
    (∀ x, ∃ i, (a i).val x x ≠ 0) ∧
    (∀ x y, (∀ i j, (a i).val x x * (a j).val y y = (a j).val x x * (a i).val y y) →
      x = y) ∧
    (∀ x i, (a i).val x x ≠ 0 →
      Function.Injective
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin q → ℂ)
          (fun y j => (a j).val x y / (a i).val x y) x))

/-- The positive measure of a smooth volume form, expressed by its smooth,
strictly positive density relative to Lebesgue measure in each complex chart. -/
def IsVolumeFormMeasure [MeasurableSpace X] (Ω : Measure X) : Prop :=
  ∀ x : X, let chart := chartAt (Fin d → ℂ) x
    ∃ ρ : (Fin d → ℂ) → ℝ,
      ContDiffOn ℝ ∞ ρ chart.target ∧
      (∀ z ∈ chart.target, 0 < ρ z) ∧
      Measure.map chart (Ω.restrict chart.source) =
        (volume.restrict chart.target).withDensity (fun z => ENNReal.ofReal (ρ z))

/--
# Asymptotic comparison of L² sections versus generating sections

Source and asker: https://mathoverflow.net/questions/162367, user2529.
Credit: @evnsnclr

For each sufficiently large m and each basis of H⁰(X,L^m), the last paragraph
asks whether a global section t of L^m ⊗ E with finite weighted integral is
a complex linear combination of the products of the basis sections with s_j.

The compact algebraic manifold in the first paragraph is represented by its
compact Hausdorff complex manifold, with complex dimension d. The ample
bundle of the second paragraph has a very ample power, which embeds X into
complex projective space. Chow's theorem gives the algebraic structure on
the image. Complex differentiability on the open sets expresses holomorphy.
A common cover carries the holomorphic transition functions of both bundles.
Products and powers of the transition functions represent the tensor products
and powers in the second and third paragraphs. Compatibility on overlaps
makes equality in all local frames equality of sections.

The volume form from the first paragraph is used through its positive smooth
density measure in complex charts with their real Lebesgue measure. The sums
in the second paragraph use local scalar norm squares. Any Hermitian metrics
for E and L, with the induced tensor product metric, cancel from the quotient.
At each point the frame chosen by the cover is used. Extended nonnegative
division gives 0 for 0/0 and ∞ for a positive numerator over zero. This is
the convention of integrating the weighted squared norm of the section.

For m large in the second paragraph means some natural threshold depending
on the fixed data, before quantifying over m, its basis, and t. Fin k and
Fin p index the displayed families, with positive k as in s₁, …, sₖ.

Not stated here: the forward bound in the second paragraph, which the question
gives as motivation for the converse.

Controls used L = O(1), E = O(2), s = (X², Y²), and t = XYZ^m on the
projective plane. For m = 1, 2, 3 the exponent of xy was absent from the
product monomials on Z = 1. At 49 rational points on that chart per m the
quotient for the degree-m monomial basis was at most 1/2. Two rescalings of
the local frames for L and E preserved the computed values.
-/
theorem main :
    ∀ (d : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X]
    [MeasurableSpace X] [BorelSpace X]
    (Ω : Measure X) (hΩ : IsVolumeFormMeasure (d := d) Ω)
    (U : TrivializingCover X)
    (L E : HolomorphicLineBundle (d := d) U) (hL : IsAmple L)
    (k : ℕ) (hk : 0 < k)
    (s : Fin k → globalSections (d := d) U E.transition)
    (_hs : LinearIndependent ℂ s),
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∀ (p : ℕ)
        (e : Module.Basis (Fin p) ℂ
          (globalSections (d := d) U (fun a b x => L.transition a b x ^ m)))
        (t : globalSections (d := d) U
          (fun a b x => L.transition a b x ^ m * E.transition a b x)),
        (∫⁻ x, ENNReal.ofReal (Complex.normSq (t.val x x)) /
          (ENNReal.ofReal (∑ i, Complex.normSq ((e i).val x x)) *
           ENNReal.ofReal (∑ j, Complex.normSq ((s j).val x x))) ∂Ω) < ⊤ →
        ∃ coefficients : Fin p → Fin k → ℂ, ∀ a x,
          t.val a x = ∑ i, ∑ j, coefficients i j * (e i).val a x * (s j).val a x := by
  sorry

end OMA.S_mo_162367
