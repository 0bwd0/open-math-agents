import OMAStatements.S_mo_390480
import Mathlib

namespace Mo390480Proof

open OMA.S_mo_390480

theorem main_proof : ∀ p g : ℕ, p.Prime → ¬ p ∣ g → ∀ n : ℕ, a p g (n + (p - 1)) = a p g n := by
  intro p g hp hndvd n
  haveI : Fact p.Prime := ⟨hp⟩
  have hg : (g : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff g p).mp h)
  have hflt : (g : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  have hpow : ((g ^ (n + (p - 1)) : ℕ) : ZMod p) = ((g ^ n : ℕ) : ZMod p) := by
    push_cast
    rw [pow_add, hflt, mul_one]
  have hmod : g ^ (n + (p - 1)) % p = g ^ n % p := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ p).mp hpow
  simp only [a, hmod]

end Mo390480Proof

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := Mo390480Proof.main_proof
