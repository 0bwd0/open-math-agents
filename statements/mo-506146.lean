import Mathlib

/-!
# Representative selection for rational inner interpolation of unordered flags

Question by CleverlyFoolish: https://mathoverflow.net/questions/506146
LSpice's comment and the author's reply identify the right-acting group as the
full monomial unitary group. Its orbit of a unitary two-frame is equivalently
the unordered pair of its rank-one column projectors. We write w = z⁻¹.

The loss below is the smaller of the two squared Frobenius projector sums.
Taking its square root does not change zero error or the incompatibility of the
optima. A matrix fraction on the circle is represented by G(w)D(w)=N(w) with
D(w) invertible. We assume exact interpolation only for ordered triples coming
from affine inner functions, a special case of the author's premise.
-/

open Complex Matrix
open scoped ComplexConjugate ENNReal
noncomputable section
namespace OMA.S_mo_506146

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Frame := ℂ → Mat
abbrev Samples := Fin 3 → Sym2 Mat
abbrev Representatives := Fin 3 → Mat

def node : Fin 3 → ℂ := ![1, -1, Complex.I]
def projector (A : Mat) (j : Fin 2) : Mat := fun r s => A r j * conj (A s j)
def flag (A : Mat) : Sym2 Mat := s(projector A 0, projector A 1)
def samples (W : Frame) : Samples := fun k => flag (W (node k))
def swapCols (A : Mat) : Mat := fun r j => A r (1-j)
def orderedSq (A B : Mat) : ℝ :=
  ∑ j, ∑ r, ∑ s, Complex.normSq (projector A j r s - projector B j r s)
def flagSq (A B : Mat) : ℝ := min (orderedSq A B) (orderedSq A (swapCols B))
def uniformLoss (W X : Frame) : ℝ≥0∞ :=
  ⨆ w : {w : ℂ // Complex.normSq w = 1}, ENNReal.ofReal (flagSq (W w) (X w))

def uniformOrderedLoss (W X : Frame) : ℝ≥0∞ :=
  ⨆ w : {w : ℂ // Complex.normSq w = 1}, ENNReal.ofReal (orderedSq (W w) (X w))

def affine (A B : Mat) (w : ℂ) : Mat := A + w • B
def affineInner (W : Frame) : Prop :=
  (∃ A B : Mat, W = affine A B) ∧ ∀ w : ℂ, Complex.normSq w = 1 → (W w)ᴴ * W w = 1
def rationalOrderOne (G : Frame) : Prop :=
  ∃ N₀ N₁ D₀ D₁ : Mat, ∀ w : ℂ, Complex.normSq w = 1 →
    IsUnit (affine D₀ D₁ w) ∧ G w * affine D₀ D₁ w = affine N₀ N₁ w

theorem main :
    (flag (1 : Mat) = flag (swapCols 1) ∧
      orderedSq 1 1 = 0 ∧ orderedSq 1 (swapCols 1) = 4) ∧
    (∃ U V : Frame, affineInner U ∧ affineInner V ∧ samples U = samples V ∧
      ∃ w : ℂ, Complex.normSq w = 1 ∧ 0 < flagSq (U w) (V w)) ∧
    (∀ M : Representatives → Frame,
      (∀ A : Representatives, (∃ W, affineInner W ∧ ∀ k, W (node k) = A k) →
        rationalOrderOne (M A) ∧ ∀ k, M A (node k) = A k) →
      ∀ loss : Frame → Frame → ℝ≥0∞, loss = uniformLoss ∨ loss = uniformOrderedLoss →
      ¬ ∃ select : Samples → Representatives, ∀ W, affineInner W →
        (∀ k, flag (select (samples W) k) = samples W k) ∧
        ∀ A : Representatives, (∀ k, flag (A k) = samples W k) →
          loss (M (select (samples W))) W ≤ loss (M A) W) := by
  sorry

end OMA.S_mo_506146
