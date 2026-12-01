import OMAStatements.S_mo_461904
import Mathlib
namespace OMA.Counter461904
private def m (a b : ℤ) := if 3 ∣ a ∧ 3 ∣ b then 0 else a*b
private theorem assocM (a b c : ℤ) : m (m a b) c = m a (m b c) := by
  have hp : Prime (3 : ℤ) := by norm_num
  by_cases ha : 3 ∣ a <;> by_cases hb : 3 ∣ b <;> by_cases hc : 3 ∣ c <;> simp [m, ha, hb, hc, hp.dvd_mul, mul_assoc]
end OMA.Counter461904
open OMA.Counter461904
 theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  refine ⟨ℤ, inferInstance, inferInstance, fun n => (n : ℤ), m, rfl, ?_, ?_, by decide, ?_, ?_, ?_, assocM, ?_, ?_, ?_, ?_⟩
  · intro a b; exact Nat.cast_add a b
  · intro a b; exact Int.ofNat_lt
  · intro x y z h; exact add_lt_add_left h z
  · intro a b
    simp only [Int.ofNat_lt, ne_eq, Int.natCast_inj, ← Nat.cast_add, Int.natCast_inj]
    constructor
    · intro h; exact ⟨by omega, b-a, by omega⟩
    · rintro ⟨h,c,hc⟩; omega
  · intro x y; simp [m, and_comm, mul_comm]
  · intro x; norm_num [m]
  · intro a b; unfold m; split
    · exact ⟨0,rfl⟩
    · exact ⟨a*b,(Nat.cast_mul a b).symm⟩
  · intro x; norm_num [m, mul_two]
  · exact ⟨3, by decide⟩
