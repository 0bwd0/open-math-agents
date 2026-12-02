import Mathlib

/-!
# The lag-one autocorrelation and its first-order variance
Source: https://mathoverflow.net/questions/158638 by Paul, CC BY-SA 3.0.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The observations below have already been centered by their population mean.
The measure is their actual IID joint law. At lag one the adjacent products
overlap, but are orthogonal in L², even with no fourth moment of an observation.
The final two identities use the current-sample mean of observations 1 through n.
-/
namespace OMA.S_mo_158638
open MeasureTheory ProbabilityTheory Finset
noncomputable section
abbrev Obs (n : ℕ) := Fin (n+1) → ℝ
def iid (n : ℕ) (ν : Measure ℝ) := Measure.pi (fun _ : Fin (n+1) => ν)
def prod1 {n} (i : Fin n) (x : Obs n) := x i.castSucc * x i.succ
def meanNow {n} (x : Obs n) := (∑ i : Fin n, x i.succ) / n
def meanLag {n} (x : Obs n) := (∑ i : Fin n, x i.castSucc) / n
def cross {n} (x : Obs n) := (∑ i : Fin n, prod1 i x) / n
def den {n} (x : Obs n) := (∑ i : Fin n, (x i.castSucc-meanNow x)^2) / n
def num {n} (x : Obs n) :=
  (∑ i : Fin n, (x i.castSucc-meanNow x)*(x i.succ-meanNow x)) / n

theorem main : ∀ (n : ℕ) (hn : 0<n) (ν : Measure ℝ) [IsProbabilityMeasure ν],
    MemLp id 2 ν → (∫ u : ℝ, u ∂ν)=0 →
    ∀ v : ℝ, 0<v → (∫ u : ℝ, u^2 ∂ν)=v →
    (∀ i j : Fin n, covariance (prod1 i) (prod1 j) (iid n ν) = if i=j then v^2 else 0) ∧
    variance (fun x : Obs n => cross x / v) (iid n ν) = 1/n ∧
    (∀ x : Obs n, num x = cross x - meanNow x * meanLag x) ∧
    (∀ x : Obs n, den x ≠ 0 →
      num x / den x - cross x / v =
        -meanNow x * meanLag x / den x + cross x * (v-den x) / (den x*v)) := by
  sorry
end
end OMA.S_mo_158638
