import OMAStatements.S_mo_478472
import Mathlib
open Polynomial OMA.S_mo_478472
private theorem powers_eq (g a : P) (d : ℕ) : powers g (a % g) d = a^d % g := by
  induction d with
  | zero => simp [powers]
  | succ d ih => rw [powers, ih, pow_succ, ← Polynomial.mul_mod]
private theorem base_eq (g : P) (i : ℕ) : base g i = X^(256^i) % g := by
  induction i with
  | zero => simp [base]
  | succ i ih => rw [base, ih, powers_eq, ← pow_mul, pow_succ 256]
private theorem eval_eq (g : P) (k n : ℕ) (hk : k ≤ 8) (hn : n < 256^k) :
    lookupPower g (table g) k n = X^n % g := by
  induction k generalizing n with
  | zero => have h : n = 0 := by simpa using hn
            subst n
            simp [lookupPower]
  | succ k ih =>
    have hk' : k < 8 := by omega
    have hb : n / 256^k < 256 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hn)
    rw [lookupPower, ih _ (by omega) (Nat.mod_lt _ (by positivity))]
    simp only [table, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hb, base_eq, powers_eq]
    rw [← Polynomial.mul_mod, ← pow_mul, ← pow_add, Nat.mod_add_div]
theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g _ n hn
  exact eval_eq g 8 n (by decide) (by convert hn using 1 <;> norm_num)
