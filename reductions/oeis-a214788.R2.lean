import OMAStatements.S_oeis_a214788

/-!
# Fibonacci first hits of minus five

Art DuPre conjectured that 8 is the only composite n for which the first
positive index j with n dividing F_j + 5 equals n - 4. The catalog
uses k = j + 1.

Every odd term is prime. The even term 8 is verified. Every remaining
potential composite has the form c p^e q^f, with c = 2 or 6, p and q
distinct primes, 13 ≤ p < q, and 29 ≤ q. Its discriminant 129 is a square
modulo the entire modulus. Removing either prime power gives a necessary
Frobenius congruence modulo its prime. The two open steps ask for an
earlier positive hit in the two remaining families.

Source: https://oeis.org/A214788 . The catalog formalization is by
Sudharsan Rajendiran. The period and Frobenius infrastructure adapts
@thehalvo's A214797 proof (PR #142925), which credits A395522.R1.H1.
The fixed-cofactor method extends the A214785 argument (PR #145951).
@josephabickel's earlier reduction (PR #137052) separates the two parities.
-/


namespace A214788
open OMA.S_oeis_a214788


lemma least_of_entry {n : ℕ} (big : 6≤n) (eq : (n : ℤ)-3=b n) : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3) := by
  classical
  rw [b] at eq
  split at eq
  next yes =>
    have val : Nat.find yes=n-3 := by omega
    rw [←val]
    exact ⟨Nat.find_spec yes, fun _ h => Nat.find_min' yes h⟩
  next no => omega

lemma endpoint {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : n ∣ Nat.fib (n-4)+5 := by
  simpa only [Nat.sub_sub] using h.1.2

lemma no_earlier {n j : ℕ} (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (jp : 0<j) (small : j<n-4)
    (hit : n ∣ Nat.fib j+5) : False := by
  have v := h.2 (show j+1 ∈ ({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ) from ⟨by omega,by simpa using hit⟩)
  omega

lemma eight_occurs : b 8=5 := by
  classical
  have hit : 2≤5 ∧ 8 ∣ Nat.fib (5-1)+5 := by decide
  have yes : ∃ k, 2≤k ∧ 8 ∣ Nat.fib (k-1)+5 := ⟨5,hit⟩
  rw [b,dif_pos yes]
  apply Nat.le_antisymm (Nat.find_min' yes hit)
  have small := Nat.find_spec yes
  by_contra! early
  generalize eq : Nat.find yes=k at small early
  interval_cases k <;> revert small <;> decide

end A214788

namespace A214788
open QuadraticAlgebra

lemma period_fib {m t : ℕ} (h0 : Nat.fib t ≡ 0 [MOD m])
    (h1 : Nat.fib (t + 1) ≡ 1 [MOD m]) :
    Function.Periodic (fun j => Nat.fib j % m) t := by
  have steps (j : ℕ) : Nat.fib (t + j) ≡ Nat.fib j [MOD m] ∧
      Nat.fib (t + j + 1) ≡ Nat.fib (j + 1) [MOD m] := by
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib (t + j + 2) ≡ Nat.fib (j + 2) [MOD m]
      simpa only [Nat.fib_add_two] using ih.1.add ih.2
  intro j
  exact (add_comm t j ▸ (steps j).1 : Nat.fib (j + t) ≡ Nat.fib j [MOD m])


lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [QuadraticAlgebra.omega, h]
    · simp [QuadraticAlgebra.omega]

lemma w_mul_inv {R : Type} [CommRing R] : (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) * (QuadraticAlgebra.omega - 1) = 1 := by
  ext <;> simp [QuadraticAlgebra.omega]

lemma frobenius (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = QuadraticAlgebra.omega ∨ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = 1 - QuadraticAlgebra.omega := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ((QuadraticAlgebra (ZMod p) 1 1)) p := charP_of_injective_algebraMap (R := ZMod p) (A := (QuadraticAlgebra (ZMod p) 1 1))
    (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))).injective p
  have odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have nz : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k k0 kp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have five : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by omega) (by omega)
  set s : (QuadraticAlgebra (ZMod p) 1 1) := 2 * QuadraticAlgebra.omega - 1 with hs
  have ssq : s ^ 2 = 5 := by
    have ww : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ 2 = QuadraticAlgebra.omega + 1 := by
      rw [pow_two]
      ext <;> simp [QuadraticAlgebra.omega]
    rw [hs]
    linear_combination (4 : (QuadraticAlgebra (ZMod p) 1 1)) * ww
  set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he
  have e2 : e ^ 2 = 1 := by
    rw [he, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one five
  have sp : s ^ p = algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) e * s := by
    have k : s ^ p = s ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun m => s ^ m) (by omega)
    rw [k, pow_succ, pow_mul, ssq, he, map_pow, map_ofNat]
  have frob : s ^ p = 2 * QuadraticAlgebra.omega ^ p - 1 := by
    rw [hs, sub_pow_char, one_pow, mul_pow]
    have t : (2 : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = 2 := by
      have c := congrArg (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))) (ZMod.pow_card (2 : ZMod p))
      rwa [map_pow, map_ofNat] at c
    rw [t]
  have cancel : ∀ a b : (QuadraticAlgebra (ZMod p) 1 1), 2 * a = 2 * b → a = b := by
    intro a b h
    have i : algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) 2⁻¹ * 2 = 1 := by
      have c := congrArg (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))) (inv_mul_cancel₀ two)
      rwa [map_mul, map_ofNat, map_one] at c
    have c := congrArg (fun t => algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) 2⁻¹ * t) h
    simpa only [← mul_assoc, i, one_mul] using c
  rcases sq_eq_one_iff.1 e2 with h | h
  · left
    rw [h, map_one, one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)

lemma frobenius_iterate {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (e : ℕ) :
    (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p ^ e) = QuadraticAlgebra.omega ∨ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p ^ e) = 1 - QuadraticAlgebra.omega := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ((QuadraticAlgebra (ZMod p) 1 1)) p := charP_of_injective_algebraMap (R := ZMod p) (A := (QuadraticAlgebra (ZMod p) 1 1))
    (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))).injective p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact frobenius p hp h5
    · rw [h, sub_pow_char, one_pow]
      rcases frobenius p hp h5 with hpw | hpw <;> simp [hpw]




lemma pow_one_iff (n t : ℕ) : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod n) 1 1)) ^ t = 1 ↔ ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) := by
  rw [w_pow]
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [re_one, im_one] at h1 h2
    exact ⟨h2, by rwa [h2, sub_zero] at h1⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [h1, h2]

lemma per_dvd_iff (n t : ℕ) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ t ↔ ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_one_iff]

lemma P_per (n : ℕ) : ((Nat.fib ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1))) : ZMod n) = 0 ∧ (Nat.fib (((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)))+1) : ZMod n) = 1) := (per_dvd_iff n _).1 dvd_rfl

lemma P_iff_nat (n t : ℕ) : ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) ↔ n ∣ Nat.fib t ∧ n ∣ Nat.fib (t + 1) - 1 := by
  have pos : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.2 (by omega)
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact and_congr_right' eq_comm

lemma per_mono {n m : ℕ} (h : n ∣ m) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) := by
  rw [per_dvd_iff, P_iff_nat]
  have q := (P_iff_nat m _).1 (P_per m)
  exact ⟨h.trans q.1, h.trans q.2⟩

lemma per_lcm (a b : ℕ) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (Nat.lcm a b)) 1 1)) ∣ Nat.lcm ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1))) := by
  rw [per_dvd_iff, P_iff_nat]
  have qa := (P_iff_nat a _).1 ((per_dvd_iff a _).1 (Nat.dvd_lcm_left ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)))))
  have qb := (P_iff_nat b _).1 ((per_dvd_iff b _).1 (Nat.dvd_lcm_right ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)))))
  exact ⟨Nat.lcm_dvd qa.1 qb.1, Nat.lcm_dvd qa.2 qb.2⟩

lemma per_coprime {a b : ℕ} (h : Nat.Coprime a b) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (a * b)) 1 1)) = Nat.lcm ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1))) := by
  apply Nat.dvd_antisymm
  · have q := per_lcm a b
    rwa [h.lcm_eq_mul] at q
  · exact Nat.lcm_dvd (per_mono (dvd_mul_right a b)) (per_mono (dvd_mul_left b a))

lemma per_lift (p e : ℕ) (he : 1 ≤ e) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) * p ^ (e - 1) := by
  set t := (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) with ht
  have base : ((p : ℕ) : QuadraticAlgebra ℤ 1 1) ∣ (QuadraticAlgebra.omega : QuadraticAlgebra ℤ 1 1) ^ t - 1 := by
    obtain ⟨h1, h2⟩ := P_per p
    rw [← ht] at h1 h2
    have d1 : (p : ℤ) ∣ (Nat.fib t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h1
    have d2 : (p : ℤ) ∣ (Nat.fib (t + 1) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, sub_self]
    obtain ⟨x, hx⟩ := d1
    obtain ⟨y, hy⟩ := d2
    refine ⟨⟨y - x, x⟩, ?_⟩
    rw [w_pow]
    ext
    · simp
      linear_combination hy - hx
    · simp [hx]
  have lift := dvd_sub_pow_of_dvd_sub base (e - 1)
  rw [one_pow, ← pow_mul, show e - 1 + 1 = e by omega] at lift
  obtain ⟨q, hq⟩ := lift
  rw [per_dvd_iff]
  set T := t * p ^ (e - 1) with hT
  rw [w_pow, ← Nat.cast_pow] at hq
  have hM : ((p ^ e : ℕ) : ZMod (p ^ e)) = 0 := ZMod.natCast_self _
  generalize p ^ e = M at hq hM ⊢
  have h1 := congrArg QuadraticAlgebra.re hq
  have h2 := congrArg QuadraticAlgebra.im hq
  simp at h1 h2
  have f0 : (Nat.fib T : ZMod M) = 0 := by
    have c := congrArg (fun v : ℤ => (v : ZMod M)) h2
    push_cast at c
    rw [c, hM, zero_mul]
  refine ⟨f0, ?_⟩
  have c := congrArg (fun v : ℤ => (v : ZMod M)) h1
  push_cast at c
  rw [f0, sub_zero, hM, zero_mul] at c
  exact sub_eq_zero.1 c

lemma prime_period_bound (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ p - 1 ∨ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 2 * (p + 1) := by
  rcases frobenius p hp h5 with wp | wp
  · left
    apply orderOf_dvd_of_pow_eq_one
    have c : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p - 1) * QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    apply orderOf_dvd_of_pow_eq_one
    have m : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : (QuadraticAlgebra (ZMod p) 1 1)) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma prime_power_quarter {p e : ℕ} (pp : p.Prime) (hp : 7 ≤ p) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have odd := Nat.odd_iff.1 (pp.odd_of_ne_two (by omega))
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (hd : 0 < d) (hle : 2 * d ≤ p + 1) (hdiv : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 4 * d) :
      ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ (s + 1))) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ (s+1) := by
    refine ⟨d * p ^ s, by positivity, ?_, ?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul hdiv (dvd_refl (p ^ s)))
    · have rel : 7 * d ≤ 4 * p := by omega
      calc
        7 * (d * p ^ s) = (7 * d) * p ^ s := by ring
        _ ≤ (4 * p) * p ^ s := Nat.mul_le_mul_right _ rel
        _ = 4 * p ^ (s + 1) := by ring
  rcases prime_period_bound p pp (by omega) with h | h
  · have eqn : 4 * ((p - 1) / 2) = (p - 1) * 2 := by omega
    apply aux ((p - 1) / 2) (by omega) (by omega)
    rw [eqn]
    exact h.trans (dvd_mul_right _ _)
  · have eqn : 4 * ((p + 1) / 2) = 2 * (p + 1) := by omega
    exact aux ((p + 1) / 2) (by omega) (by omega) (eqn ▸ h)

lemma large_prime_factor_bound (m : ℕ) (hm : 1 < m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → 7 ≤ p) :
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * m ∧
      ((¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e) → 3 * u ≤ m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he =>
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp (good p pp (dvd_pow_self p he.ne')) he
    exact ⟨u, hu, hd, hb, fun h => (h ⟨p, e, pp, he, rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u, hu, du, bu, _⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v, hv, dv, bv, _⟩ := ib hb (fun p pp pd => good p pp (pd.trans (dvd_mul_left _ _)))
    have product_bound := Nat.mul_le_mul bu bv
    have strong : 3 * (u * v) ≤ a * b := by nlinarith only [product_bound]
    refine ⟨u * v, by positivity, ?_, by omega, fun _ => strong⟩
    rw [per_coprime cop]
    apply Nat.lcm_dvd
    · exact du.trans ⟨v, by ring⟩
    · exact dv.trans ⟨u, by ring⟩

lemma broad_quarter {p e : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ 4*u ∧ 3*u ≤ 2*p^e := by
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d3 : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 3) 1 1)) ∣ 8 := (per_dvd_iff _ _).2 (by decide)
    have lift := per_lift 3 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at lift
    refine ⟨2*3^s, by positivity, ?_, ?_⟩
    · rw [show 4 * (2 * 3 ^ s) = 8 * 3 ^ s by ring]
      exact lift.trans (Nat.mul_dvd_mul d3 (dvd_refl (3 ^ s)))
    · rw [pow_succ]
      omega
  · have large : 7 ≤ p := by
      by_contra! small
      have := pp.two_le
      interval_cases p <;> contradiction
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp large he
    exact ⟨u, hu, hd, by omega⟩

lemma compound_return {a b u v : ℕ} (cop : a.Coprime b)
    (da : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)) ∣ 4*u) (db : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)) ∣ 4*v) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (a*b)) 1 1)) ∣ 4*(u*v) := by
  rw [per_coprime cop]
  exact Nat.lcm_dvd (da.trans ⟨v, by ring⟩) (db.trans ⟨u, by ring⟩)

end A214788

namespace A214788
open QuadraticAlgebra

lemma shifted (m T : ℕ) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) ∣ T) (a : ℤ) :
    (Int.fib (a+T) : ZMod m)=(Int.fib a : ZMod m) := by
  obtain ⟨h0,h1⟩ := (per_dvd_iff _ _).1 ret
  have iz : (Int.fib (T : ℤ) : ZMod m)=0 := by simpa using h0
  have io : (Int.fib ((T : ℤ)+1) : ZMod m)=1 := by
    rw [show (T : ℤ)+1=((T+1 : ℕ) : ℤ) by simp,Int.fib_natCast,Int.cast_natCast]
    exact h1
  rw [Int.fib_add]
  simp only [Int.cast_add,Int.cast_mul,iz,io,mul_zero,mul_one,zero_add]

lemma transfer {n i j : ℕ} (hit : n ∣ Nat.fib j+5) (same : (Nat.fib i : ZMod n)=(Nat.fib j : ZMod n)) :
    n ∣ Nat.fib i+5 := by
  have h := (ZMod.natCast_eq_zero_iff _ n).2 hit
  apply (ZMod.natCast_eq_zero_iff _ n).1
  push_cast at h ⊢
  rwa [same]

lemma period_lower {n T : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (pos : 0<T) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ T) :
    n-4<T := by
  by_contra! le
  have hit := endpoint big h
  by_cases eq : n-4=T
  · rw [eq] at hit
    obtain ⟨zero,_⟩ := (per_dvd_iff n T).1 ret
    have z := (ZMod.natCast_eq_zero_iff _ n).2 hit
    push_cast at z
    rw [zero,zero_add] at z
    have d : n ∣ 5 := (ZMod.natCast_eq_zero_iff 5 n).1 (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0<5) d
    omega
  have perF := shifted n T ret ((n-4-T : ℕ) : ℤ)
  have eqIdx : ((n-4-T : ℕ) : ℤ)+T=((n-4 : ℕ) : ℤ) := by omega
  rw [eqIdx] at perF
  exact no_earlier h (by omega : 0<n-4-T) (by omega) (transfer hit (by simpa using perF.symm))

/-- At an odd modulus the first-hit index is odd. Reflection gives a
second hit at T-(n-4), and forces the period to be at least 2(n-4). -/
lemma odd_period_lower {n T : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pos : 0<T) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ T) : 2*(n-4)≤T := by
  have gt := period_lower big h pos ret
  by_contra! small
  have eq := shifted n T ret (-((n-4 : ℕ) : ℤ))
  have idx : -((n-4 : ℕ) : ℤ)+T=((T-(n-4) : ℕ) : ℤ) := by omega
  have ev : Even (n-4+1) := by obtain ⟨k,eq⟩ := od; exact ⟨k-1,by omega⟩
  rw [idx,Int.fib_neg_natCast,ev.neg_one_pow,one_mul] at eq
  exact no_earlier h (by omega : 0<T-(n-4)) (by omega) (transfer (endpoint big h) (by simpa using eq))

end A214788

namespace A214788

theorem residue_obstruction {n m T a : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (hm : m ∣ n)
    (perF : Function.Periodic (fun j => Nat.fib j % m) T) (ha : (n-4)%T=a)
    (bad : (Nat.fib a % m + 5 % m) % m ≠ 0) : False := by
  have d := Nat.dvd_iff_mod_eq_zero.mp (hm.trans (endpoint big h))
  rw [Nat.add_mod,←perF.map_mod_nat (n-4),ha] at d
  exact bad d

lemma exclude_5 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 5 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=5) (t:=20) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (5*j-4)%20=(5*(j%4)+20-4)%20 := by omega
  apply residue_obstruction big h (dvd_mul_right 5 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((5*q.val+20-4)%20)%5+5%5)%5≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma exclude_11 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 11 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=11) (t:=10) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (11*j-4)%10=(11*(j%10)+10-4)%10 := by omega
  apply residue_obstruction big h (dvd_mul_right 11 j) cyc eq
  have tab : ∀ q : Fin 10, (Nat.fib ((11*q.val+10-4)%10)%11+5%11)%11≠0 := by decide +kernel
  exact tab ⟨j%10,Nat.mod_lt _ (by decide)⟩

lemma exclude_12 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 12 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=12) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (12*j-4)%24=(12*(j%2)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 12 j) cyc eq
  have tab : ∀ q : Fin 2, (Nat.fib ((12*q.val+24-4)%24)%12+5%12)%12≠0 := by decide +kernel
  exact tab ⟨j%2,Nat.mod_lt _ (by decide)⟩

lemma exclude_16 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 16 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=16) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (16*j-4)%24=(16*(j%3)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 16 j) cyc eq
  have tab : ∀ q : Fin 3, (Nat.fib ((16*q.val+24-4)%24)%16+5%16)%16≠0 := by decide +kernel
  exact tab ⟨j%3,Nat.mod_lt _ (by decide)⟩

lemma exclude_18 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 18 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=18) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (18*j-4)%24=(18*(j%4)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 18 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((18*q.val+24-4)%24)%18+5%18)%18≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma exclude_49 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 49 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=49) (t:=112) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (49*j-4)%112=(49*(j%16)+112-4)%112 := by omega
  apply residue_obstruction big h (dvd_mul_right 49 j) cyc eq
  have tab : ∀ q : Fin 16, (Nat.fib ((49*q.val+112-4)%112)%49+5%49)%49≠0 := by decide +kernel
  exact tab ⟨j%16,Nat.mod_lt _ (by decide)⟩

lemma exclude_81 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 81 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=81) (t:=216) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (81*j-4)%216=(81*(j%8)+216-4)%216 := by omega
  apply residue_obstruction big h (dvd_mul_right 81 j) cyc eq
  have tab : ∀ q : Fin 8, (Nat.fib ((81*q.val+216-4)%216)%81+5%81)%81≠0 := by decide +kernel
  exact tab ⟨j%8,Nat.mod_lt _ (by decide)⟩

end A214788

namespace A214788
open QuadraticAlgebra

lemma root_separation {p e : ℕ} (pp : p.Prime) (he : 0 < e) (hne : p ≠ 11)
    (x : ZMod (p ^ e)) (hx : (x - 8) * (x + 3) = 0) : x = 8 ∨ x = -3 := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have nz (z : ZMod (p ^ e)) (hz : f z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pp he).2
    intro d
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact d
  by_cases h1 : f (x - 8) = 0
  · have h2 : f (x + 3) ≠ 0 := by
      intro h2
      rw [map_sub, map_ofNat] at h1
      rw [map_add, map_ofNat] at h2
      have c : (11 : ZMod p) = 0 := by linear_combination h2 - h1
      have d : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp c
      exact hne (((Nat.dvd_prime (by decide : Nat.Prime 11)).1 d).resolve_left pp.ne_one)
    left
    exact sub_eq_zero.mp ((nz _ h2).mul_right_cancel (by simpa using hx))
  · right
    have c : x + 3 = 0 := (nz _ h1).mul_left_cancel (by simpa using hx)
    linear_combination c

lemma local_branches {n p e : ℕ} (big : 10≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pp : p.Prime) (ep : 0<e) (ne : p≠11) (d : p^e ∣ n) :
    (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 2*(n+1) ∨ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 2*(n-9) := by
  let M := p^e
  let x := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-4)
  have fiz : x.im = -5 := by
    have dz := (ZMod.natCast_eq_zero_iff _ _).2 (d.trans (endpoint (by omega) h))
    push_cast at dz
    simp only [x,w_pow]
    linear_combination dz
  have nw : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1)).norm = -1 := by norm_num [norm_def,QuadraticAlgebra.omega]
  have odd : Odd (n-4) := by obtain ⟨k,hk⟩ := od; exact ⟨k-2,by omega⟩
  have nn : x.norm = -1 := by change ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-4)).norm = -1; rw [map_pow,nw,odd.neg_one_pow]
  rw [norm_def,fiz] at nn
  have prod : (x.re-8)*(x.re+3)=0 := by linear_combination nn
  rcases root_separation pp ep ne x.re prod with v|v
  · left
    have xv : x=⟨8,-5⟩ := by ext <;> assumption
    have ew : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n+1) = -1 := by
      rw [show n+1=n-4+5 by omega,pow_add]
      change x*QuadraticAlgebra.omega^5 = -1
      rw [xv,w_pow]
      ext <;> norm_num [re_mul,im_mul]
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,ew,neg_one_sq]
  · right
    have xv : x= -(QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^5 := by rw [w_pow]; ext <;> norm_num [v,fiz]
    have unit : IsUnit (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1)) := isUnit_iff_exists_inv.mpr ⟨QuadraticAlgebra.omega-1,w_mul_inv⟩
    have ew : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-9) = -1 := (unit.pow 5).mul_right_cancel (by
      rw [←pow_add,neg_one_mul,show n-9+5=n-4 by omega]; exact xv)
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,ew,neg_one_sq]

lemma no_lift {n p e : ℕ} (big : 10≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pp : p.Prime) (ep : 0<e) (p2 : p≠2) (p3 : p≠3) (p11 : p≠11) (d : p^e ∣ n) :
    (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) := by
  have pn := (dvd_pow_self _ ep.ne').trans d
  have cop : p.Coprime ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1))) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro bad
    rcases local_branches big h od pp ep p11 d with plus|minus
    · rcases pp.dvd_mul.mp (bad.trans plus) with two|one
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      · exact pp.not_dvd_one ((Nat.dvd_add_right pn).mp one)
    · rcases pp.dvd_mul.mp (bad.trans minus) with two|nine
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      · have div : p ∣ 9 := by
          have v := Nat.dvd_sub pn nine
          rwa [show n-(n-9)=9 by omega] at v
        have div3 : p ∣ 3 := pp.dvd_of_dvd_pow (show p ∣ 3^2 from div)
        exact p3 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp div3)
  exact (cop.symm.pow_right (e-1)).dvd_of_dvd_mul_right (per_lift p e ep)

end A214788

namespace A214788

lemma odd_quarters (n : ℕ) (large : 1<n) (od : Odd n) (noFive : ¬5 ∣ n) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ 4*u ∧ 3*u≤2*n ∧
      ((¬∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e) → 9*u≤4*n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp ep =>
    have p2 : p≠2 := by
      rintro rfl
      have d := dvd_pow_self 2 ep.ne'
      have odd := Nat.odd_iff.mp od
      omega
    have p5 : p≠5 := fun eq => noFive (eq ▸ dvd_pow_self p ep.ne')
    obtain ⟨u,hu,du,bu⟩ := broad_quarter pp p2 p5 ep
    exact ⟨u,hu,du,bu,fun no => (no ⟨p,e,pp,ep,rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u,hu,du,bu,_⟩ := ia ha (Nat.odd_mul.mp od).1 (fun d => noFive (d.trans (dvd_mul_right _ _)))
    obtain ⟨v,hv,dv,bv,_⟩ := ib hb (Nat.odd_mul.mp od).2 (fun d => noFive (d.trans (dvd_mul_left _ _)))
    have bound := Nat.mul_le_mul bu bv
    have strong : 9*(u*v)≤4*(a*b) := by nlinarith only [bound]
    exact ⟨u*v,by positivity,compound_return cop du dv,by omega,fun _ => strong⟩

lemma odd_large_prime {n : ℕ} (big : 36<n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n) : n.Prime := by
  by_cases power : ∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e
  · obtain ⟨p,e,pp,ep,rfl⟩ := power
    by_cases one : e=1
    · simpa [one] using pp
    have d := dvd_pow_self p ep.ne'
    have p2 : p≠2 := by rintro rfl; have odd := Nat.odd_iff.mp od; omega
    have p3 : p≠3 := by
      rintro rfl
      have hi : e≤3 := by
        by_contra! high
        exact exclude_81 (by omega) h (show 3^4 ∣ 3^e from pow_dvd_pow _ high)
      have upper := Nat.pow_le_pow_right (by decide : 0<3) hi
      omega
    have p5 : p≠5 := fun eq => exclude_5 (by omega) h (eq ▸ d)
    have p11 : p≠11 := fun eq => exclude_11 (by omega) h (eq ▸ d)
    have pbig : 5<p := by
      have lb := pp.two_le
      by_contra! small
      interval_cases p <;> contradiction
    have lift := no_lift (by omega) h od pp ep p2 p3 p11 (dvd_refl _)
    have square := Nat.pow_le_pow_right pp.pos (by omega : 2≤e)
    have gap : p+5<p^2 := by nlinarith [Nat.mul_le_mul_left p (by omega : 6≤p)]
    rcases prime_period_bound p pp pbig with a|b
    · have lt := odd_period_lower (by omega) h od (by omega : 0<p-1) (lift.trans a)
      omega
    · have lt := odd_period_lower (by omega) h od (by omega : 0<2*(p+1)) (lift.trans b)
      omega
  · obtain ⟨u,hu,du,_,bu⟩ := odd_quarters n (by omega) od (exclude_5 (by omega) h)
    have bound := bu power
    have lt := odd_period_lower (by omega) h od (by omega : 0<4*u) du
    omega

lemma odd_term_prime {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n) (od : Odd n) : n.Prime := by
  by_cases big : 36<n
  · exact odd_large_prime big (least_of_entry (by omega) eq) od
  have nonneg : 0 ≤ (OMA.S_oeis_a214788.b n : ℤ) := by positivity
  have small : n≤36 := by omega
  by_cases low : n<6
  · interval_cases n <;> first | decide | omega | contradiction
  have h := least_of_entry (by omega) eq
  have finalHit := endpoint (by omega) h
  have v : ∀ k : Fin 37, 6≤k.val → Odd k.val → k.val ∣ Nat.fib (k.val-4)+5 → k.val.Prime := by decide +kernel
  exact v ⟨n,by omega⟩ (show 6≤n by omega) od finalHit

end A214788

namespace A214788

theorem peel_least_prime (n : ℕ) (big : 1<n) :
    ∃ p e m : ℕ, p.Prime ∧ 0<e ∧ 0 < m ∧ p^e*m=n ∧ p.Coprime m ∧
      ∀ q : ℕ, q.Prime → q ∣ m → p<q := by
  let p := n.minFac
  let e := n.factorization p
  let m := n/p^e
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have ep : 0<e := pp.factorization_pos_of_dvd (by omega) pd
  have mp : 0 < m := Nat.ordCompl_pos p (by omega)
  have split : p^e*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cop : p.Coprime m := Nat.coprime_ordCompl pp (by omega)
  refine ⟨p,e,m,pp,ep,mp,split,cop,?_⟩
  intro q qq qd
  have qn := qd.trans (show m ∣ n from split ▸ dvd_mul_left _ _)
  have le : p≤q := Nat.minFac_le_of_dvd qq.two_le qn
  exact lt_of_le_of_ne le (fun eq => pp.coprime_iff_not_dvd.mp cop (eq ▸ qd))

/-- A lower bound k for the prime factors sharpens the usual common-period bound. -/
theorem weighted_power {k p e : ℕ} (kl : 7≤k) (pk : k≤p) (pp : p.Prime) (ep : 0<e) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*p^e := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have ppos := pp.pos
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (dp : 0<d) (cap : 2*d≤p+1) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 4*d) :
      ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^(s+1))) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*p^(s+1) := by
    refine ⟨d*p^s,by positivity,?_,?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul ret (dvd_refl (p^s)))
    · have bound : 2*k*d≤(k+1)*p := by nlinarith only [Nat.mul_le_mul_left k cap,pk]
      calc 2*k*(d*p^s) = (2*k*d)*p^s := by ring
           _ ≤ ((k+1)*p)*p^s := Nat.mul_le_mul_right _ bound
           _ = (k+1)*p^(s+1) := by ring
  rcases prime_period_bound p pp (by omega) with split|inert
  · have eq : 4*((p-1)/2)=(p-1)*2 := by omega
    exact aux _ (by omega) (by omega) (eq ▸ split.trans (dvd_mul_right _ _))
  · have eq : 4*((p+1)/2)=2*(p+1) := by omega
    exact aux _ (by omega) (by omega) (eq ▸ inert)

theorem weighted_all (k n : ℕ) (lb : 7≤k) (big : 1<n)
    (good : ∀ p : ℕ, p.Prime → p ∣ n → k≤p) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he => exact weighted_power lb (good p pp (dvd_pow_self p he.ne')) pp he
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u,up,du,bu⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v,vp,dv,bv,_⟩ := large_prime_factor_bound b hb
      (fun p pp pd => lb.trans (good p pp (pd.trans (dvd_mul_left _ _))))
    have vb : v≤b := by omega
    exact ⟨u*v,by positivity,compound_return cop du dv,by
      nlinarith only [Nat.mul_le_mul bu vb]⟩

end A214788

namespace A214788
open QuadraticAlgebra

lemma fixed_frobenius {p e c : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (size : 6≤c*p^e) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*p^e-3)) :
    (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(p^e)=QuadraticAlgebra.omega) ∧ ((((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^c)*(QuadraticAlgebra.omega-1)^4).im+5)=0) ∨
    (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(p^e)=1-QuadraticAlgebra.omega) ∧ ((((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^c)*(QuadraticAlgebra.omega-1)^4).im+5)=0) := by
  have d := ((dvd_pow_self p ep.ne').trans (dvd_mul_left (p^e) c)).trans (endpoint size h)
  have dz := (ZMod.natCast_eq_zero_iff _ p).2 d
  push_cast at dz
  have endval : (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(c*p^e-4)).im)+5=0 := by simpa only [w_pow] using dz
  have calcstate : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(c*p^e-4)=(QuadraticAlgebra.omega^(p^e))^c*(QuadraticAlgebra.omega-1)^4 := by
    rw [←pow_mul,Nat.mul_comm (p^e) c,show c*p^e=c*p^e-4+4 by omega,pow_add,mul_assoc,←mul_pow,w_mul_inv]
    simp
  rw [calcstate] at endval
  rcases frobenius_iterate pp big e with split|inert
  · exact Or.inl ⟨split,by rwa [split] at endval⟩
  · exact Or.inr ⟨inert,by rwa [inert] at endval⟩

lemma one_odd_prime {c p e : ℕ} (coeff : c=2 ∨ c=4 ∨ c=6 ∨ c=8)
    (pp : p.Prime) (big : 5<p) (ep : 0<e) (size : 6≤c*p^e)
    (h : IsLeast (({k : ℕ | 2≤k ∧ (c*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*p^e-3)) : False := by
  have value := fixed_frobenius pp big ep size h
  have bad {a : ℕ} (pos : 0<a) (small : a<p) (z : (a : ZMod p)=0) : False :=
    (not_lt_of_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff a p).1 z))) small
  rcases coeff with rfl|rfl|rfl|rfl
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^2*(QuadraticAlgebra.omega-1)^4).im + 5 = (4 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      exact bad (a:=4) (by decide) (by omega) (by simpa using v)
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^2*(QuadraticAlgebra.omega-1)^4).im + 5 = (-3 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (3 : ZMod p)=0 := by linear_combination -val
      exact bad (a:=3) (by decide) (by omega) (by simpa using v)
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^4*(QuadraticAlgebra.omega-1)^4).im + 5 = (5 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      exact bad (a:=5) (by decide) (by omega) (by simpa using v)
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^4*(QuadraticAlgebra.omega-1)^4).im + 5 = (-16 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (16 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp (by simpa using v)
      change p ∣ 2*2*2*2 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2)] at dv
      omega
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^6*(QuadraticAlgebra.omega-1)^4).im + 5 = (6 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      have dv : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using v)
      change p ∣ 2*3 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)] at dv
      omega
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^6*(QuadraticAlgebra.omega-1)^4).im + 5 = (-50 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (50 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 50 := (ZMod.natCast_eq_zero_iff 50 p).mp (by simpa using v)
      change p ∣ 2*5*5 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)] at dv
      omega
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^8*(QuadraticAlgebra.omega-1)^4).im + 5 = (8 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      have dv : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using v)
      change p ∣ 2*2*2 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2)] at dv
      omega
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^8*(QuadraticAlgebra.omega-1)^4).im + 5 = (-139 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (139 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 139 := (ZMod.natCast_eq_zero_iff 139 p).mp (by simpa using v)
      have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 139)).mp dv
      subst p
      have split : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))^139=QuadraticAlgebra.omega := by decide +kernel
      have ret (a : ℕ) : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))^(139^a)=QuadraticAlgebra.omega := by
        induction a with
        | zero => simp
        | succ a ih => rw [pow_succ,pow_mul,ih,split]
      rw [ret] at inert
      exact (by decide : ¬ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))=1-QuadraticAlgebra.omega) inert

end A214788

namespace A214788

lemma separate_even {n : ℕ} (size : 10≤n) (ev : Even n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) :
    ∃ c r : ℕ, (c=2 ∨ c=4 ∨ c=6 ∨ c=8) ∧ n=c*r ∧ 1<r ∧ c.Coprime r ∧
      (∀ p : ℕ, p.Prime → p ∣ r → 7≤p) ∧ ¬11 ∣ r := by
  have five := exclude_5 (by omega) h
  have eleven := exclude_11 (by omega) h
  have twelve := exclude_12 (by omega) h
  have sixteen := exclude_16 (by omega) h
  have eighteen := exclude_18 (by omega) h
  have evenDiv := even_iff_two_dvd.mp ev
  have parts : ∃ c r : ℕ, (c=2 ∨ c=4 ∨ c=6 ∨ c=8) ∧ n=c*r ∧ ¬2 ∣ r ∧ ¬3 ∣ r := by
    by_cases eight : 8 ∣ n
    · obtain ⟨r,rfl⟩ := eight
      exact ⟨8,r,by simp,rfl,by omega,by omega⟩
    by_cases four : 4 ∣ n
    · obtain ⟨r,rfl⟩ := four
      exact ⟨4,r,by simp,rfl,by omega,by omega⟩
    by_cases six : 6 ∣ n
    · obtain ⟨r,rfl⟩ := six
      exact ⟨6,r,by simp,rfl,by omega,by omega⟩
    obtain ⟨r,rfl⟩ := evenDiv
    exact ⟨2,r,by simp,rfl,by omega,by omega⟩
  obtain ⟨c,r,base,rfl,two,three⟩ := parts
  have cp2 := Nat.prime_two.coprime_iff_not_dvd.mpr two
  have cp3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr three
  have rc : c.Coprime r := by
    rcases base with rfl|rfl|rfl|rfl
    · exact cp2
    · exact cp2.pow_left 2
    · exact cp2.mul_left cp3
    · exact cp2.pow_left 3
  refine ⟨c,r,base,rfl,?_,rc,?_,fun d => eleven (d.trans (dvd_mul_left _ _))⟩
  · rcases base with rfl|rfl|rfl|rfl <;> omega
  · intro p pp pd
    have p5 : ¬5 ∣ r := fun d => five (d.trans (dvd_mul_left _ _))
    have pl := pp.two_le
    by_contra! low
    interval_cases p <;> contradiction

lemma period_even_factor {c r u : ℕ} (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (du : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)) ∣ 4*u) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (c*r)) 1 1)) ∣ (if c=6 then 24 else 12)*u := by
  have pc : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod c) 1 1)) ∣ (if c=6 then 24 else 12) := by
    rcases base with rfl|rfl|rfl|rfl <;> exact (per_dvd_iff _ _).2 (by decide)
  rw [per_coprime cop]
  apply Nat.lcm_dvd (pc.trans (dvd_mul_right _ _))
  by_cases six : c=6
  · rw [if_pos six]; exact du.trans ⟨6,by ring⟩
  · rw [if_neg six]; exact du.trans ⟨3,by ring⟩

lemma two_bases {c r p e q f : ℕ} (sz : 10≤c*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*r-3))
    (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (pp : p.Prime) (qp : q.Prime) (p7 : 7≤p) (q13 : 13≤q) (ep : 0<e) (fp : 0<f)
    (copP : p.Coprime q) (eq : p^e*q^f=r) : c=2 ∨ c=6 := by
  obtain ⟨u,up,du,bu⟩ := weighted_power (k:=7) (by decide) p7 pp ep
  obtain ⟨v,vp,dv,bv⟩ := weighted_power (k:=13) (by decide) q13 qp fp
  have common := eq ▸ compound_return ((copP.pow_left e).pow_right f) du dv
  have buv := Nat.mul_le_mul bu bv
  have psize : p≤p^e := Nat.le_self_pow ep.ne' _
  have qsize : q≤q^f := Nat.le_self_pow fp.ne' _
  have rsize : 91≤r := eq ▸ (show 7*13≤p^e*q^f from Nat.mul_le_mul (p7.trans psize) (q13.trans qsize))
  have est : 364*(u*v)≤112*r := by rw [←eq]; nlinarith only [buv]
  have ret := period_even_factor base cop common
  rcases base with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · norm_num at ret
    have low := period_lower (by omega) h (by positivity) ret
    omega
  · exact Or.inr rfl
  · norm_num at ret
    have low := period_lower (by omega) h (by positivity) ret
    omega

lemma three_bases {c r p e q f s : ℕ} (sz : 10≤c*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*r-3))
    (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (pp : p.Prime) (qp : q.Prime) (p7 : 7≤p) (q13 : 13≤q) (ep : 0<e) (fp : 0<f)
    (sb : 1<s) (large : ∀ l : ℕ, l.Prime → l ∣ s → 17≤l)
    (cp : p.Coprime (q^f*s)) (cq : q.Coprime s) (eq : p^e*(q^f*s)=r) : False := by
  obtain ⟨u,up,du,bu⟩ := weighted_power (k:=7) (by decide) p7 pp ep
  obtain ⟨v,vp,dv,bv⟩ := weighted_power (k:=13) (by decide) q13 qp fp
  obtain ⟨w,wp,dw,bw⟩ := weighted_all 17 s (by decide) sb large
  have common := eq ▸ compound_return (cp.pow_left e) du (compound_return (cq.pow_left f) dv dw)
  have est := Nat.mul_le_mul bu (Nat.mul_le_mul bv bw)
  have weighted : 12376*(u*(v*w))≤2016*r := by rw [←eq]; nlinarith only [est]
  have psize := Nat.le_self_pow ep.ne' p
  have qsize := Nat.le_self_pow fp.ne' q
  have rsize : 182≤r := eq ▸ (show 7*(13*2)≤p^e*(q^f*s) from
    Nat.mul_le_mul (p7.trans psize) (Nat.mul_le_mul (q13.trans qsize) sb))
  have ret := period_even_factor base cop common
  rcases base with rfl|rfl|rfl|rfl <;>
    norm_num at ret <;>
    have low := period_lower (by omega) h (by positivity) ret <;> omega

end A214788

namespace A214788

/-- All even exceptions larger than eight have an even cofactor of 2 or 6
and exactly two distinct prime bases greater than five. -/
lemma remaining_even {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n)
    (ev : Even n) (ne : n≠8) :
    ∃ c p q e f : ℕ, (c=2 ∨ c=6) ∧ p.Prime ∧ q.Prime ∧ 7≤p ∧ 13≤q ∧ p<q ∧
      p≠11 ∧ 0<e ∧ 0<f ∧ (p=7 → e=1) ∧ n=c*(p^e*q^f) := by
  have big : 10≤n := by
    by_contra! small
    have nonneg : 0 ≤ (OMA.S_oeis_a214788.b n : ℤ) := by positivity
    have parity := Nat.even_iff.mp ev
    have notOne : OMA.S_oeis_a214788.b n≠1 := by
      classical
      unfold OMA.S_oeis_a214788.b
      split
      next hit => have low := (Nat.find_spec hit).1; omega
      next => decide
    have n6 : n≠6 := by
      rintro rfl
      have first := least_of_entry (n:=6) (by decide) eq
      have low := first.2 (show 2 ∈ ({k : ℕ | 2≤k ∧ 6 ∣ Nat.fib (k-1)+5} : Set ℕ) from ⟨by decide,by decide⟩)
      omega
    omega
  have h := least_of_entry (by omega) eq
  obtain ⟨c,r,base,rfl,rb,cop,good,not11⟩ := separate_even big ev h
  obtain ⟨p,e,t,pp,ep,tp,peel,cp,least⟩ := peel_least_prime r rb
  have pd : p ∣ r := (dvd_pow_self _ ep.ne').trans (peel ▸ dvd_mul_right _ _)
  have pb := good p pp pd
  have p11 : p≠11 := fun v => not11 (v ▸ pd)
  have tb : 1<t := by
    by_contra! small
    obtain rfl : t=1 := by omega
    simp only [mul_one] at peel
    rw [←peel] at h big
    exact one_odd_prime base pp (by omega) ep (by omega) h
  obtain ⟨q,f,s,qp,fp,sp,cut,cq,minQ⟩ := peel_least_prime t tb
  have qd : q ∣ t := (dvd_pow_self _ fp.ne').trans (cut ▸ dvd_mul_right _ _)
  have pq := least q qp qd
  have tr : t ∣ r := peel ▸ dvd_mul_left _ _
  have q11 : q≠11 := fun v => not11 (v ▸ qd.trans tr)
  have qb : 13≤q := by
    by_contra! low
    interval_cases q <;> first | contradiction | omega
  have p7e : p=7 → e=1 := by
    rintro rfl
    by_contra ne
    have div : 49 ∣ 7^e := pow_dvd_pow _ (by omega : 2≤e)
    exact exclude_49 (by omega) h (div.trans ((peel ▸ dvd_mul_right _ _).trans (dvd_mul_left _ _)))
  by_cases last : s=1
  · subst s
    simp only [mul_one] at cut
    rw [←cut] at peel
    have co := pp.coprime_iff_not_dvd.mpr (fun d => (Nat.prime_dvd_prime_iff_eq pp qp).mp d |> (ne_of_lt pq))
    have cform := two_bases big h base cop pp qp pb qb ep fp co peel
    exact ⟨c,p,q,e,f,cform,pp,qp,pb,qb,pq,p11,ep,fp,p7e,by rw [peel]⟩
  · have sb : 1<s := by omega
    have large (l : ℕ) (lp : l.Prime) (ld : l ∣ s) : 17≤l := by
      have lt := minQ l lp ld
      by_contra! low
      interval_cases l <;> first | contradiction | omega
    rw [←cut] at cp peel
    exact (three_bases big h base cop pp qp pb qb ep fp sb large cp cq peel).elim

end A214788

namespace A214788
open QuadraticAlgebra

/-- At an even index the norm is 1. With Fibonacci coordinate -5 the
discriminant of the corresponding quadratic equation is 129. -/
lemma even_square {n d : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (ev : Even n) (dn : d ∣ n) :
    ∃ z : ZMod d, z^2=129 := by
  let x := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1))^(n-4)
  have hit := (ZMod.natCast_eq_zero_iff _ d).2 (dn.trans (endpoint big h))
  push_cast at hit
  have imag : x.im = -5 := by simp only [x,w_pow]; linear_combination hit
  have nw : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1)).norm = -1 := by norm_num [norm_def,QuadraticAlgebra.omega]
  have parity : Even (n-4) := by obtain ⟨a,ha⟩ := ev; exact ⟨a-2,by omega⟩
  have norm : x.norm=1 := by change ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1))^(n-4)).norm=1; rw [map_pow,nw,parity.neg_one_pow]
  rw [norm_def,imag] at norm
  refine ⟨2*x.re-5,?_⟩
  linear_combination 4*norm

lemma prime_sizes {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lo : 7≤p) (lt : p<q) (p11 : p≠11)
    (sp : ∃ z : ZMod p, z^2=129) (sq : ∃ z : ZMod q, z^2=129) : 13≤p ∧ 29≤q := by
  have p13 : 13≤p := by
    by_contra! small
    interval_cases p <;> contradiction
  refine ⟨p13,?_⟩
  by_contra! small
  have lb : 14≤q := by omega
  interval_cases q <;> contradiction

lemma conjugate_power {R : Type} [CommRing R] (j : ℕ) :
    (1-(QuadraticAlgebra.omega : QuadraticAlgebra R 1 1))^j = ⟨(Nat.fib (j+1) : R),-(Nat.fib j : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,ih]
    ext <;> simp [QuadraticAlgebra.omega,re_mul,im_mul,Nat.fib_add_two] <;> ring

/-- Each prime base tests the cofactor obtained after removing its entire
chosen prime power, with one congruence for each Frobenius image. -/
lemma cofactor_congruence {a p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (ab : 4≤a) (sz : 6≤a*p^e) (h : IsLeast (({k : ℕ | 2≤k ∧ (a*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (a*p^e-3)) :
    p ∣ Nat.fib (a-4)+5 ∨ Nat.fib (a+4) ≡ 5 [MOD p] := by
  have hv := fixed_frobenius pp big ep sz h
  rcases hv with ⟨_,v⟩|⟨_,v⟩
  · left
    have red : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^a*(QuadraticAlgebra.omega-1)^4=QuadraticAlgebra.omega^(a-4) := by
      conv_lhs => rw [show a=a-4+4 by omega,pow_add,mul_assoc,←mul_pow,w_mul_inv]; simp
    rw [red,w_pow] at v
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact v)
  · right
    have red : (1-(QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)))^a*(QuadraticAlgebra.omega-1)^4=(1-QuadraticAlgebra.omega)^(a+4) := by
      rw [pow_add,show (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))-1= -(1-QuadraticAlgebra.omega) by ring]; ring
    rw [red,conjugate_power] at v
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    push_cast
    dsimp at v
    linear_combination -v

end A214788

namespace A214788

/-- The small factor also constrains the product of the two odd prime powers. -/
lemma base_two_mod {r : ℕ} (notThree : ¬3 ∣ r) (big : 6≤2*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (2*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (2*r-3)) :
    r%3=1 := by
  by_contra bad
  have val : r%3=2 := by omega
  exact residue_obstruction big h (dvd_mul_right _ _) (period_fib (m:=2) (t:=3) (by decide) (by decide))
    (show (2*r-4)%3=0 by omega) (by decide)

lemma base_six_mod {r : ℕ} (big : 6≤6*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (6*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (6*r-3)) : r%4=1 := by
  have cyc := period_fib (m:=6) (t:=24) (by decide) (by decide)
  have hd := (dvd_mul_right 6 r).trans (endpoint big h)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←cyc.map_mod_nat (6*r-4)] at hd
  have eq : (6*r-4)%24=(6*(r%4)+20)%24 := by omega
  rw [eq] at hd
  have tab : ∀ i : Fin 4, (Nat.fib ((6*i.val+20)%24)%6+5%6)%6=0 → i.val=1 := by decide
  exact tab ⟨r%4,Nat.mod_lt _ (by decide)⟩ hd

lemma two_prime_routes {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n)
    (ev : Even n) (ne : n≠8) :
    ∃ c p q e f : ℕ, (c=2 ∨ c=6) ∧ p.Prime ∧ q.Prime ∧ 13≤p ∧ 29≤q ∧ p<q ∧ 0<e ∧ 0<f ∧
      n=c*(p^e*q^f) ∧ (∃ z : ZMod n, z^2=129) ∧
      (p ∣ Nat.fib (c*q^f-4)+5 ∨ Nat.fib (c*q^f+4) ≡ 5 [MOD p]) ∧
      (q ∣ Nat.fib (c*p^e-4)+5 ∨ Nat.fib (c*p^e+4) ≡ 5 [MOD q]) ∧
      (c=2 → (p^e*q^f)%3=1) ∧ (c=6 → (p^e*q^f)%4=1) := by
  obtain ⟨c,p,q,e,f,base,pp,qp,pl,ql,lt,not11,ep,fp,_,nr⟩ := remaining_even hn eq ev ne
  have cp : 2≤c := by rcases base with rfl|rfl <;> decide
  have pe := Nat.le_self_pow ep.ne' p
  have qf := Nat.le_self_pow fp.ne' q
  have sz : 6≤n := by
    rw [nr]; exact (show 6≤2*(7*13) by decide).trans (Nat.mul_le_mul cp (Nat.mul_le_mul (pl.trans pe) (ql.trans qf)))
  have h := least_of_entry sz eq
  have pd : p ∣ n := nr ▸ (dvd_pow_self p ep.ne').trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have qd : q ∣ n := nr ▸ (dvd_pow_self q fp.ne').trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  obtain ⟨p13,q29⟩ := prime_sizes pp qp pl lt not11 (even_square sz h ev pd) (even_square sz h ev qd)
  have ap : 4≤c*p^e := (show 4≤2*7 by decide).trans (Nat.mul_le_mul cp (pl.trans pe))
  have aq : 4≤c*q^f := (show 4≤2*13 by decide).trans (Nat.mul_le_mul cp (ql.trans qf))
  have swap : n=c*q^f*p^e := by rw [nr]; ring
  have assoc : n=c*p^e*q^f := by rw [nr]; ring
  refine ⟨c,p,q,e,f,base,pp,qp,p13,q29,lt,ep,fp,nr,even_square sz h ev (dvd_refl _),
    cofactor_congruence pp (by omega) ep aq (swap ▸ sz) (swap ▸ h),
    cofactor_congruence qp (by omega) fp ap (assoc ▸ sz) (assoc ▸ h),?_,?_⟩
  · rintro rfl
    apply base_two_mod _ (nr ▸ sz) (nr ▸ h)
    intro dv
    rcases Nat.prime_three.dvd_mul.mp dv with dp|dq
    · have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dp)
      omega
    · have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.prime_three.dvd_of_dvd_pow dq)
      omega
  · rintro rfl
    exact base_six_mod (nr ▸ sz) (nr ▸ h)

end A214788

namespace OMA.R_oeis_a214788_R2
open OMA.S_oeis_a214788

/-- For a residual modulus 2 times two distinct odd prime powers, find an earlier positive hit. -/
def H1 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → 13≤p → 29≤q → p<q → 0<e → 0<f →
  (p^e*q^f)%3=1 → (∃ z : ZMod (2*(p^e*q^f)), z^2=129) →
  (p ∣ Nat.fib (2*q^f-4)+5 ∨ Nat.fib (2*q^f+4) ≡ 5 [MOD p]) →
  (q ∣ Nat.fib (2*p^e-4)+5 ∨ Nat.fib (2*p^e+4) ≡ 5 [MOD q]) →
  let n := 2*(p^e*q^f)
  n ∣ Nat.fib (n-4)+5 → ∃ j : ℕ, 0<j ∧ j<n-4 ∧ n ∣ Nat.fib j+5

/-- For a residual modulus 6 times two distinct odd prime powers, find an earlier positive hit. -/
def H2 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → 13≤p → 29≤q → p<q → 0<e → 0<f →
  (p^e*q^f)%4=1 → (∃ z : ZMod (6*(p^e*q^f)), z^2=129) →
  (p ∣ Nat.fib (6*q^f-4)+5 ∨ Nat.fib (6*q^f+4) ≡ 5 [MOD p]) →
  (q ∣ Nat.fib (6*p^e-4)+5 ∨ Nat.fib (6*p^e+4) ≡ 5 [MOD q]) →
  let n := 6*(p^e*q^f)
  n ∣ Nat.fib (n-4)+5 → ∃ j : ℕ, 0<j ∧ j<n-4 ∧ n ∣ Nat.fib j+5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214788.main := by
  intro two six n hn eq
  by_cases eight : n=8
  · exact Or.inl eight
  rcases Nat.even_or_odd n with ev|od
  · exfalso
    obtain ⟨c,p,q,e,f,base,pp,qp,pl,ql,lt,ep,fp,nr,square,pc,qc,t,s⟩ :=
      A214788.two_prime_routes hn eq ev eight
    have cp : 2≤c := by rcases base with rfl|rfl <;> decide
    have size : 6≤n := by
      rw [nr]
      exact (show 6≤2*(13*29) by decide).trans (Nat.mul_le_mul cp
        (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ep.ne' _)) (ql.trans (Nat.le_self_pow fp.ne' _))))
    have h := A214788.least_of_entry size eq
    have hit := A214788.endpoint size h
    subst n
    rcases base with rfl|rfl
    · obtain ⟨j,jp,early,d⟩ := two p q e f pp qp pl ql lt ep fp (t rfl) square pc qc hit
      exact A214788.no_earlier h jp early d
    · obtain ⟨j,jp,early,d⟩ := six p q e f pp qp pl ql lt ep fp (s rfl) square pc qc hit
      exact A214788.no_earlier h jp early d
  · exact Or.inr (A214788.odd_term_prime hn eq od)

end OMA.R_oeis_a214788_R2
