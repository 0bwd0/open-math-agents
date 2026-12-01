import Mathlib

/-! # When deRham curve is bijection?
https://mathoverflow.net/questions/14321
-/
namespace OMA.S_mo_14321

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Square := I × I

def Below (u v : Square) : Prop := u.1 < v.1 ∧ u.2 < v.2

noncomputable def sqDist (u v : Square) : ℝ :=
  ((u.1 : ℝ) - v.1)^2 + ((u.2 : ℝ) - v.2)^2

def Shrinks (d : Square → Square) : Prop := ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
  ∀ u v, sqDist (d u) (d v) ≤ k^2 * sqDist u v

/-- The continuous de Rham parametrization, written using the two binary prefix identities.
Only the restriction of `c` to the closed interval matters. -/
def Curve (d e : Square → Square) (c : ℝ → Square) : Prop :=
  ContinuousOn c I ∧ ∀ x ∈ I, c (x/2) = d (c x) ∧ c ((x+1)/2) = e (c x)

/-- Ordered branches in opposite corner rectangles, meeting at an interior join. -/
theorem main : ∀ (d e : Square → Square) (q : Square) (c : ℝ → Square),
  Shrinks d → Shrinks e → Curve d e c → c 0 = (0,0) → c 1 = (1,1) →
  Below (0,0) q → Below q (1,1) →
  (∀ p, d p ≤ q ∧ q ≤ e p) →
  (∀ u v, Below u v → Below (d u) (d v)) →
  (∀ u v, Below u v → Below (e u) (e v)) →
  ∃ f : I → I, Function.Bijective f ∧ c '' I = Set.range (fun x => (x, f x)) := by sorry
end OMA.S_mo_14321
