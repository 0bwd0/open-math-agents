import Mathlib
/-! # The Alexander-Conway polynomial: from knots to braids?
https://mathoverflow.net/questions/163354
-/
namespace OMA.S_mo_163354
-- Artin presentation on n generators (n+1 strands).
def rels (n : ℕ) : Set (FreeGroup (Fin n)) := {r | ∃ i j : Fin n,
  let a := FreeGroup.of i
  let b := FreeGroup.of j
  (i.val + 1 < j.val ∧ r = a*b*(b*a)⁻¹) ∨
  (i.val + 1 = j.val ∧ r = a*b*a*(b*a*b)⁻¹)}
abbrev B (n : ℕ) := PresentedGroup (rels n)
def gen {n : ℕ} (i : Fin n) : B n := PresentedGroup.of i

theorem main : ∀ n : ℕ, ∃! f : B n → Polynomial ℝ, f 1 = 1 ∧
  ∀ (u v : B n) (i : Fin n), f (u*v) = Polynomial.X *
    (f (u * gen i * v) - f (u * (gen i)⁻¹ * v)) := by sorry
end OMA.S_mo_163354
