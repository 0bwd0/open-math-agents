import Mathlib
/-! # The points of Spa ℤ_p
https://mathoverflow.net/questions/442909 -/
namespace OMA.S_mo_442909
variable (p : ℕ) [Fact p.Prime]
def point {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℤ_[p] G) := (∀ x, v x ≤ 1) ∧ ∀ g : G, g ≠ 0 → IsOpen {x | v x < g}
noncomputable def generic : Valuation ℤ_[p] NNReal where
 toFun := nnnorm
 map_zero' := nnnorm_zero
 map_one' := nnnorm_one
 map_mul' := nnnorm_mul
 map_add_le_max' := PadicInt.nonarchimedean
open Classical in
noncomputable def trivial (R : Type*) [Ring R] [IsDomain R] : Valuation R NNReal where
 toFun x := if x = 0 then 0 else 1
 map_zero' := by simp
 map_one' := by simp
 map_mul' := by intro a b; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [*, mul_eq_zero]
 map_add_le_max' := by intro a b; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [*]; split <;> simp
noncomputable def special : Valuation ℤ_[p] NNReal := (trivial (ZMod p)).comap PadicInt.toZMod
theorem main : point p (generic p) ∧ point p (special p) ∧ ¬ (generic p).IsEquiv (special p) ∧ ¬ point p (trivial ℤ_[p]) ∧ ∀ (G : Type*) [LinearOrderedCommGroupWithZero G] (v : Valuation ℤ_[p] G), point p v → v.IsEquiv (generic p) ∨ v.IsEquiv (special p) := by sorry
end OMA.S_mo_442909
