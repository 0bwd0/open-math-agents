import OMAStatements.S_mo_476199
import Mathlib

theorem OMA.pow_odd_mod24 (a x : ℕ) (ha : Nat.Coprime a 24) (hx : Odd x) :
    a ^ x % 24 = a % 24 := by
  obtain ⟨k, rfl⟩ := hx
  have h2 : a ^ 2 % 24 = 1 := by
    have hc : Nat.Coprime (a % 24) 24 := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha
    rw [Nat.pow_mod]
    have hlt : a % 24 < 24 := Nat.mod_lt _ (by norm_num)
    generalize a % 24 = b at hc hlt ⊢
    interval_cases b <;> first | rfl | (exfalso; revert hc; decide)
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz h1 h2
  have e1 := OMA.pow_odd_mod24 p x hp hx
  have e2 := OMA.pow_odd_mod24 q y hq hy
  have e3 := OMA.pow_odd_mod24 r z hr hz
  omega
