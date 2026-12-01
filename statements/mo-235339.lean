import Mathlib
/-! # Defining smooth manifolds without homeomorphisms
https://mathoverflow.net/questions/235339 -/
namespace OMA.S_mo_235339
open Set
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
structure Atlas (n : ℕ) (M I : Type*) where
  U : I → Set (E n)
  op : ∀ i, IsOpen (U i)
  p : I → E n → M
  inj : ∀ i, InjOn (p i) (U i)
  cover : ∀ m, ∃ i, m ∈ p i '' U i
  change : I → I → E n → E n
  overlapOpen : ∀ i j, IsOpen (U i ∩ p i ⁻¹' (p j '' U j))
  smooth : ∀ i j, ContDiffOn ℝ ∞ (change i j) (U i ∩ p i ⁻¹' (p j '' U j))
  coords : ∀ i j x, x ∈ U i ∩ p i ⁻¹' (p j '' U j) → change i j x ∈ U j ∧ p j (change i j x) = p i x

def Atlas.top {n M I} (a : Atlas n M I) : TopologicalSpace M where
  IsOpen s := ∀ i, IsOpen (a.U i ∩ a.p i ⁻¹' s)
  isOpen_univ := by simpa using a.op
  isOpen_inter := by intro s t h k i; convert (h i).inter (k i) using 1; ext; simp; tauto
  isOpen_sUnion := by
    intro S h i
    have eqn : a.U i ∩ a.p i ⁻¹' ⋃₀ S = ⋃ s : S, (a.U i ∩ a.p i ⁻¹' s.val) := by ext; simp
    rw [eqn]; exact isOpen_iUnion fun s => h s s.property i

theorem main : ∀ (n : ℕ) (_ : 0 < n) (M I : Type*) [Nonempty M] (a : Atlas n M I),
    @T2Space M a.top ↔ ∀ i j, IsOpen {z : E n × E n | z.1 ∈ a.U i ∧ z.2 ∈ a.U j ∧ a.p i z.1 ≠ a.p j z.2} := by sorry
end OMA.S_mo_235339
