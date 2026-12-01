import Mathlib
/-! # Concentration inequalities for a specific type of random variables
https://mathoverflow.net/questions/509579
-/
namespace OMA.S_mo_509579
open MeasureTheory Set
structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hab : a < b
  hc : 0 ≤ c
  hcd : c < d

def Box.region (R : Box) := Ico R.a R.b ×ˢ Ioc R.c R.d
noncomputable def Box.mass (R : Box) := (R.b-R.a)*(Real.exp (-R.c)-Real.exp (-R.d))

/-- Rectangle count characterization of the simple marked Poisson process. -/
def Marked {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set (ℝ × ℝ)) : Prop :=
  (∀ ω, X ω ⊆ Ici 0 ×ˢ Ioi 0) ∧
  (∀ ω (n : ℕ), {p ∈ X ω | p.1 ≤ n}.Finite) ∧
  ∀ (ι : Type) [Fintype ι] (R : ι → Box),
    Pairwise (fun i j => Disjoint (R i).region (R j).region) → ∀ q : ι → ℕ,
    P.real {ω | ∀ i, ((X ω) ∩ (R i).region).ncard = q i} =
      ∏ i, Real.exp (-(R i).mass) * (R i).mass ^ (q i) / (q i).factorial

noncomputable def M (S : Set (ℝ × ℝ)) (n : ℕ) (ε : ℝ) :=
  {p ∈ S | p.1 ∈ Icc 0 (n : ℝ) ∧ ∃ q ∈ S, p.1 - ε < q.1 + q.2 ∧ q.1 + q.2 ≤ p.1}.ncard

/-- The proposed stronger superexponential estimate at the reciprocal-log threshold fails. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Set (ℝ × ℝ)), Marked P X →
    ¬ (∀ C : ℝ, 0 < C → ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ N : ℕ, ∀ n ≥ N, P.real {ω | (n : ℝ) / Real.log (1/ε) < M (X ω) n ε} ≤ Real.exp (-C * n)) := by sorry
end OMA.S_mo_509579
