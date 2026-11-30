import OMAStatements.S_oeis_a308324
import Mathlib

/-!
# Collisions of odd prime powers minus their bases

Suppose p > q and p^k-p = q^l-q is positive. The powers differ by p-q.
Consecutive d-th powers, for d at least two, are separated by at least
the larger base. This forces k < l and rules out a common divisor of the
exponents. Each prime base also divides the other base raised to its
exponent minus one, minus one. The cutoff 2184 is the exceptional value
stated in OEIS A308324.
-/

namespace OMA.R_oeis_a308324_R1

/-- Identify both representations of every positive collision through 2184. -/
def H1 : Prop := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  1 < k → 1 < l → p^k-p = q^l-q → p^k-p ≤ 2184 →
  p = 13 ∧ q = 3 ∧ k = 3 ∧ l = 7

/-- The remaining near-powers have ordered, coprime exponents and satisfy both
prime divisibility conditions. -/
def H2 : Prop := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  1 < k → k < l → Nat.Coprime k l → q ∣ p^(k-1)-1 → p ∣ q^(l-1)-1 →
  2184 < p^k-p → p^k ≠ q^l + (p-q)

theorem power_gap {a b d : ℕ} (hba : b < a) (hd : 2 ≤ d) :
    b^d+a ≤ a^d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have he : e ≠ 0 := by omega
  have hab := Nat.pow_le_pow_left hba.le e
  have ha : a ≤ a^e := Nat.le_self_pow he a
  calc
    b^(e+1)+a ≤ a^e*b + a^e := by
      rw [pow_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) ha
    _ = a^e*(b+1) := by ring
    _ ≤ a^e*a := Nat.mul_le_mul_left _ hba
    _ = a^(e+1) := (pow_succ _ _).symm

private theorem coprime_exponents {p q k l : ℕ} (hq : 0 < q) (hpq : q < p)
    (hk : 1 < k) (he : p^k = q^l + (p-q)) : Nat.Coprime k l := by
  by_contra hn
  change k.gcd l ≠ 1 at hn
  let d := k.gcd l
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left l (by omega)
  have hd : 2 ≤ d := by change 2 ≤ k.gcd l; dsimp [d] at hdpos; omega
  obtain ⟨u,hu⟩ : d ∣ k := Nat.gcd_dvd_left k l
  obtain ⟨v,hv⟩ : d ∣ l := Nat.gcd_dvd_right k l
  have hun : u ≠ 0 := by intro h; rw [h,Nat.mul_zero] at hu; omega
  have hpu : p ≤ p^u := Nat.le_self_pow hun p
  have he' : (p^u)^d = (q^v)^d + (p-q) := by
    simpa only [← pow_mul, Nat.mul_comm u d, Nat.mul_comm v d, ← hu, ← hv] using he
  have hvu : q^v < p^u := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h d
    omega
  have gap := power_gap hvu hd
  omega

private theorem base_congruence {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 0 < k) (hl : 0 < l) (he : p^k-p = q^l-q) :
    p ∣ q^(l-1)-1 := by
  have divides : p ∣ p^k-p := Nat.dvd_sub (dvd_pow_self p (by omega)) (dvd_refl _)
  have split : q^l-q = q*(q^(l-1)-1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← pow_succ', Nat.sub_add_cancel hl]
  rw [he,split] at divides
  exact (hp.dvd_mul.mp divides).resolve_left
    (fun h => hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))

private theorem ordered {p q k l : ℕ} (small : H1) (large : H2)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hpq : q < p)
    (hk : 1 < k) (hl : 1 < l) (he : p^k-p = q^l-q) : p^k-p = 2184 := by
  by_cases bound : p^k-p ≤ 2184
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := small p q k l hp hq op oq hpq hk hl he bound
    decide
  have pl : p ≤ p^k := Nat.le_self_pow (by omega) p
  have ql : q ≤ q^l := Nat.le_self_pow (by omega) q
  have eqn : p^k = q^l+(p-q) := by omega
  have hkl : k < l := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right hq.pos h
    have hgap := power_gap hpq hk
    have hqpos := hq.pos
    omega
  exact (large p q k l hp hq op oq hpq hk hkl (coprime_exponents hq.pos hpq hk eqn)
    (base_congruence hq hp hpq.ne (by omega) (by omega) he.symm)
    (base_congruence hp hq hpq.ne' (by omega) (by omega) he) (by omega) eqn).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308324.main := by
  intro small large p k q l hp op hk hq oq hl distinct he
  by_cases ek : k = 1
  · exact Or.inl (by simp [ek])
  by_cases el : l = 1
  · exact Or.inl (by simpa [el] using he)
  refine Or.inr ?_
  rcases lt_trichotomy q p with h | rfl | h
  · exact ordered small large hp hq op oq h (by omega) (by omega) he
  · have pl : q ≤ q^k := Nat.le_self_pow (by omega) q
    have ql : q ≤ q^l := Nat.le_self_pow (by omega) q
    have eqn : q^k = q^l := by omega
    have hkl : k = l := (Nat.pow_right_injective hq.two_le) eqn
    exact (distinct (by rw [hkl])).elim
  · exact he.trans (ordered small large hq hp oq op h (by omega) (by omega) he.symm)

end OMA.R_oeis_a308324_R1
