import Mathlib

/-!
# Empirical Rademacher complexity and which design supplies the entropy
Source: https://mathoverflow.net/questions/306747 by gradstudent, CC BY-SA 3.0.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The functions are zero and the indicator of true on the two-point domain.
Both expectation operators average uniformly over all Boolean vectors. The
entropy design is sampled with replacement, independently of the fixed design
used in the Rademacher average. The second example uses the coordinate
indicators on a fixed sample to distinguish empirical L1 and supremum metrics.
-/
namespace OMA.S_mo_306747
open Finset
noncomputable section
def mean {α : Type*} [Fintype α] (g : α → ℝ) := (∑ a, g a) / Fintype.card α
def sign (e : Bool) : ℝ := if e then 1 else -1
def val (f x : Bool) : ℝ := if f && x then 1 else 0
def complexity {n} (x : Fin n → Bool) := mean (fun e : Fin n → Bool =>
  max |(∑ i, sign (e i)*val false (x i)) / n| |(∑ i, sign (e i)*val true (x i)) / n|)
def empirical {n} (x : Fin n → Bool) (f g : Bool) := (∑ i, |val f (x i)-val g (x i)|) / n
def cover {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (r : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset ι, C.card=k ∧ ∀ i, ∃ j∈C, d i j ≤ r}

def indicator {n} (j i : Fin n) : ℝ := if i=j then 1 else 0
def coordinateRad {n} (h : 0<n) := mean (fun e : Fin n → Bool =>
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,h⟩⟩)
    (fun j : Fin n => |(∑ i, sign (e i)*indicator j i)/n|))
def supDist {n} (h : 0<n) (j k : Fin n) :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0,h⟩⟩)
    (fun i : Fin n => |indicator j i-indicator k i|)

theorem main : ∀ (n : ℕ) (hn : 2≤n),
    complexity (fun _ : Fin n => false) = 0 ∧
    (Real.sqrt (Real.log 2/n))/(2^n) ≤
      mean (fun x : Fin n → Bool => Real.sqrt (Real.log (cover (empirical x) (1/2))/n)) ∧
    0 < mean (fun x : Fin n → Bool => Real.sqrt (Real.log (cover (empirical x) (1/2))/n)) ∧
    coordinateRad (by omega : 0<n) = 1/n ∧
      cover (supDist (by omega : 0<n)) (1/2)=n := by
  sorry
end
end OMA.S_mo_306747
