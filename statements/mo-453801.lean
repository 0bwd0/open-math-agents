import Mathlib
/-! # Maximal entropy distribution on three variables knowing its marginals on any two
https://mathoverflow.net/questions/453801 -/
namespace OMA.S_mo_453801
abbrev B := Fin 2
abbrev PairMass := B → B → ℝ
abbrev Cube := B → B → B → ℝ
def prob (p : PairMass) := (∀ i j, 0 ≤ p i j) ∧ (∑ i, ∑ j, p i j) = 1
def fits (p q r : PairMass) (d : Cube) := (∀ i j k, 0 ≤ d i j k) ∧ (∀ i j, ∑ k, d i j k = p i j) ∧ (∀ i k, ∑ j, d i j k = q i k) ∧ (∀ j k, ∑ i, d i j k = r j k)
def consistent (p q r : PairMass) := (∀ i, ∑ j, p i j = ∑ k, q i k) ∧ (∀ j, ∑ i, p i j = ∑ k, r j k) ∧ (∀ k, ∑ i, q i k = ∑ j, r j k)
noncomputable def base (p q r : PairMass) : Cube := ![![![0, p 0 0], ![q 0 0, p 0 1 - q 0 0]], ![![r 0 0, p 1 0 - r 0 0], ![q 1 0 - r 0 0, p 1 1 - q 1 0 + r 0 0]]]
noncomputable def table (p q r : PairMass) (t : ℝ) : Cube := fun i j k => base p q r i j k + (if (i.val+j.val+k.val)%2 = 0 then t else -t)
noncomputable def lo (a : Cube) := max (max (-a 0 0 0) (-a 0 1 1)) (max (-a 1 0 1) (-a 1 1 0))
noncomputable def hi (a : Cube) := min (min (a 0 0 1) (a 0 1 0)) (min (a 1 0 0) (a 1 1 1))
noncomputable def evenProd (a : Cube) := a 0 0 0 * a 0 1 1 * a 1 0 1 * a 1 1 0
noncomputable def oddProd (a : Cube) := a 0 0 1 * a 0 1 0 * a 1 0 0 * a 1 1 1
noncomputable def entropy (a : Cube) := ∑ i, ∑ j, ∑ k, -(a i j k * Real.log (a i j k))
theorem main : ∀ p q r : PairMass, prob p → prob q → prob r →
 ((∃ d, fits p q r d) ↔ consistent p q r ∧ lo (base p q r) ≤ hi (base p q r)) ∧
 (consistent p q r → lo (base p q r) ≤ hi (base p q r) →
 ∃ t ∈ Set.Icc (lo (base p q r)) (hi (base p q r)), let d := table p q r t; evenProd d = oddProd d ∧ fits p q r d ∧ ∀ e, fits p q r e → entropy e ≤ entropy d) := by sorry
end OMA.S_mo_453801
