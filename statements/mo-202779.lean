import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Comparing the average distance and average squared distance of a planar partition

Source: https://mathoverflow.net/questions/202779/dividing-a-convex-region-to-minimize-average-distances

The region is compact, convex, and normalized to have unit area. Coordinates
are taken with a diameter in the horizontal direction. The region's diameter
is therefore the width of its horizontal projection.

For any fixed nonempty finite set of centers in the region, consider two
measurable assignments. The first does at least as well as the second when
assessed by average Euclidean distance. The second does at least as well as
the first when assessed by average squared Euclidean distance. Switching
objectives in this way costs at most the displayed factors. In particular the
bounds apply to any two minimizers over the same class of equal-area
partitions when such minimizers exist. The bounds do not require equal areas.
-/

open MeasureTheory Set

noncomputable section

namespace PartitionDistance

def planarDistance (x y : ℝ × ℝ) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

def assignedDistance {n : ℕ} (centers : Fin n → ℝ × ℝ) (assign : ℝ × ℝ → Fin n)
    (x : ℝ × ℝ) : ℝ := planarDistance x (centers (assign x))

end PartitionDistance

namespace OMA.S_mo_202779

open PartitionDistance

theorem main : ∀ {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hcv : Convex ℝ K)
    (l r : ℝ) (hlr : l < r) (project : Prod.fst '' K = Icc l r)
    (area : volume K = 1)
    (diameter : ∀ x ∈ K, ∀ y ∈ K, planarDistance x y ≤ r-l)
    (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ × ℝ) (inside : ∀ i, centers i ∈ K)
    (first second : ℝ × ℝ → Fin n) (mf : Measurable first) (ms : Measurable second)
    (optimalFirst : (∫ x in K, assignedDistance centers first x) ≤
      ∫ x in K, assignedDistance centers second x)
    (optimalSecond : (∫ x in K, (assignedDistance centers second x)^2) ≤
      ∫ x in K, (assignedDistance centers first x)^2),
    (∫ x in K, assignedDistance centers second x) ≤
        Real.sqrt (8*(n : ℝ))*(∫ x in K, assignedDistance centers first x) ∧
      (∫ x in K, (assignedDistance centers first x)^2) ≤
        8*(n : ℝ)*(∫ x in K, (assignedDistance centers second x)^2) := by
  sorry

end OMA.S_mo_202779
