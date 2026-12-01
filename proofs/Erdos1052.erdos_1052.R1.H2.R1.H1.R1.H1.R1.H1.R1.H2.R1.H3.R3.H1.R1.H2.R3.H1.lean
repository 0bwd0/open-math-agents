import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3
import Mathlib

/-!
Small Fermat divisors: a prime `q = m * 2^21 + 1 ≤ 2^38` with `q % 3 = 2` dividing `2^(2^t)+1`
(`20 ≤ t`) must be `167772161` (kernel-checked exhaustive search by iterated squaring), and that
prime forces `7^2` into the successor product while the supplier side has a single factor `7`.
-/

namespace OMA.FermatH1Small

def iterSq (q : ℕ) (n : ℕ) (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun _ f x => f (x * x % q)) n x

def hit (q : ℕ) (n : ℕ) (x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ f x => (x == q - 1) || f (x * x % q)) n x

def goodQ (q : ℕ) : Bool :=
  q % 3 != 2 || q == 167772161 || !(hit q 17 (iterSq q 20 2))

def good (k : ℕ) : Bool := goodQ (2097152 * k + 1)

def allK (s n : ℕ) : Bool := Nat.rec true (fun i acc => good (s + i) && acc) n

theorem allK_true : allK 1 131072 = true := by decide +kernel

theorem allK_spec (s : ℕ) : ∀ n, allK s n = true → ∀ i < n, good (s + i) = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    have h' : (good (s + n) && allK s n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h'.2 i hlt
    · subst heq; exact h'.1

theorem sq_mod (q x n : ℕ) : (x * x % q) ^ (2 ^ n) % q = x ^ (2 ^ (n + 1)) % q := by
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_two, ← pow_mul, pow_succ, mul_comm 2]

theorem iterSq_spec (q : ℕ) : ∀ n x, iterSq q n x % q = x ^ (2 ^ n) % q := by
  intro n
  induction n with
  | zero => intro x; simp [iterSq]
  | succ n ih =>
    intro x
    have e : iterSq q (n + 1) x = iterSq q n (x * x % q) := rfl
    rw [e, ih, sq_mod]

theorem iterSq_lt (q : ℕ) (hq : 0 < q) : ∀ n x, x < q → iterSq q n x < q := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x _
    exact ih _ (Nat.mod_lt _ hq)

theorem hit_spec (q : ℕ) (hq : 0 < q) : ∀ n x, x < q → hit q n x = false →
    ∀ j < n, x ^ (2 ^ j) % q ≠ q - 1 := by
  intro n
  induction n with
  | zero => intro x _ _ j hj; omega
  | succ n ih =>
    intro x hx h j hj
    have h' : ((x == q - 1) || hit q n (x * x % q)) = false := h
    rw [Bool.or_eq_false_iff] at h'
    obtain ⟨h1, h2⟩ := h'
    cases j with
    | zero =>
      simp only [pow_zero, pow_one, Nat.mod_eq_of_lt hx]
      simpa using h1
    | succ j =>
      rw [← sq_mod]
      exact ih _ (Nat.mod_lt _ hq) h2 j (by omega)

theorem mod_of_dvd_succ {q m : ℕ} (hq : 0 < q) (h : q ∣ m + 1) : m % q = q - 1 := by
  have h0 : (m % q + 1) % q = 0 := by
    rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have := Nat.mod_lt m hq
  omega

theorem goodQ_spec (q : ℕ) (hg : goodQ q = true) (h3 : q % 3 = 2) (hne : q ≠ 167772161) :
    hit q 17 (iterSq q 20 2) = false := by
  simp only [goodQ, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at hg
  rcases hg with (hg | hg) | hg
  · exact absurd h3 hg
  · exact absurd hg hne
  · exact hg

theorem no_small_aux (q j : ℕ) (hq : 2 < q) (hh : hit q 17 (iterSq q 20 2) = false) (hj : j ≤ 16) :
    ¬ q ∣ 2 ^ (2 ^ (20 + j)) + 1 := by
  intro hd
  have hm := mod_of_dvd_succ (by omega) hd
  apply hit_spec q (by omega) 17 _ (iterSq_lt q (by omega) 20 2 hq) hh j (by omega)
  rw [Nat.pow_mod, iterSq_spec, ← Nat.pow_mod, ← pow_mul, ← pow_add]
  exact hm

theorem good_of_lt (i : ℕ) (hi : i < 131072) : good (1 + i) = true := allK_spec 1 131072 allK_true i hi

theorem good_of_le (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 131072) : good k = true := by
  have := allK_spec 1 131072 allK_true (k - 1) (by omega)
  rwa [show 1 + (k - 1) = k by omega] at this

theorem no_small (k t : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 131072) (h3 : (2097152 * k + 1) % 3 = 2)
    (hne : 2097152 * k + 1 ≠ 167772161) (ht : 20 ≤ t) (ht2 : t ≤ 36) :
    ¬ (2097152 * k + 1) ∣ 2 ^ (2 ^ t) + 1 := by
  have hg : good k = true := good_of_le k hk1 hk
  have := goodQ_spec _ hg h3 hne
  obtain ⟨j, rfl⟩ : ∃ j, t = 20 + j := ⟨t - 20, by omega⟩
  exact no_small_aux _ j (by omega) this (by omega)

theorem supply {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hd : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {p r : ℕ} (hp : p ∈ P) (hr : r.Prime) (hrp : r ∣ p + 1) (h2 : r ≠ 2) (h3 : r ≠ 3) :
    r ∈ P := by
  have h1 : r ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p :=
    hrp.trans ((Finset.dvd_prod_of_mem (fun p => p + 1) hp).trans hd)
  rcases (Nat.Prime.dvd_mul hr).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)) h3
  · obtain ⟨b, hb, hrb⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    have hb' := Finset.mem_of_mem_erase hb
    rw [(Nat.prime_dvd_prime_iff_eq hr (hP b hb')).mp hrb]
    exact hb'

theorem not_dvd_prod_of_not_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h7 : 7 ∉ S) :
    ¬ 7 ∣ ∏ p ∈ S, p := by
  intro h
  obtain ⟨b, hb, h7b⟩ := (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 7).prime _).mp h
  rw [(Nat.prime_dvd_prime_iff_eq (by norm_num) (hS b hb)).mp h7b] at h7
  exact h7 hb

theorem exceptional {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hd : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (hq : 167772161 ∈ P) : False := by
  have m1 : 27962027 ∈ P := supply hP hd hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m2 : 7541 ∈ P := supply hP hd m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 : 103 ∈ P := supply hP hd m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m4 : 419 ∈ P := supply hP hd m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m5 : 13 ∈ P := supply hP hd m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m6 : 7 ∈ P := supply hP hd m4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (∏ p ∈ P, (p + 1)) = (419 + 1) * ∏ p ∈ P.erase 419, (p + 1) :=
    (Finset.mul_prod_erase P (fun p => p + 1) m4).symm
  have e2 : (∏ p ∈ P.erase 419, (p + 1)) = (13 + 1) * ∏ p ∈ (P.erase 419).erase 13, (p + 1) :=
    (Finset.mul_prod_erase _ (fun p => p + 1) (Finset.mem_erase.mpr ⟨by norm_num, m5⟩)).symm
  have m6' : 7 ∈ P.erase 547 := Finset.mem_erase.mpr ⟨by norm_num, m6⟩
  have e3 : (∏ p ∈ P.erase 547, p) = 7 * ∏ p ∈ (P.erase 547).erase 7, p :=
    (Finset.mul_prod_erase _ (fun p => p) m6').symm
  have h49 : 7 * 7 ∣ 2 ^ a * 3 ^ 7 * (7 * ∏ p ∈ (P.erase 547).erase 7, p) := by
    rw [← e3]
    refine dvd_trans ?_ hd
    rw [e1, e2, ← mul_assoc]
    exact Dvd.dvd.mul_right (by norm_num) _
  rw [mul_comm 7 (∏ p ∈ (P.erase 547).erase 7, p), ← mul_assoc] at h49
  have h7 := Nat.dvd_of_mul_dvd_mul_right (by norm_num) h49
  have p7 : Nat.Prime 7 := by norm_num
  rcases (Nat.Prime.dvd_mul p7).mp h7 with h | h
  · rcases (Nat.Prime.dvd_mul p7).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq p7 Nat.prime_two).mp (p7.dvd_of_dvd_pow h); norm_num at this
    · have := (Nat.prime_dvd_prime_iff_eq p7 Nat.prime_three).mp (p7.dvd_of_dvd_pow h); norm_num at this
  · exact not_dvd_prod_of_not_mem
      (fun p hp => hP p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
      (Finset.notMem_erase 7 _) h

theorem t_bound (q k X : ℕ) (hk : q = k * X + 1) (h1 : 1 ≤ k) (hX : 2 ^ 38 ≤ X) (hle : q ≤ 2 ^ 38) :
    False := by
  have : X ≤ k * X := Nat.le_mul_of_pos_left _ h1
  omega

theorem m_bound (m : ℕ) (h : 2097152 * m + 1 ≤ 2 ^ 38) : m ≤ 131072 := by
  norm_num at h
  omega

end OMA.FermatH1Small

open OMA.FermatH1Small in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  intro P a q t hP _ hd hq h3 hmod ht hfer
  by_contra hle
  rw [not_lt] at hle
  have hqp := hP q hq
  have hq2 : q ≠ 2 := by omega
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hqp hq2 hfer
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; subst hk; exact absurd hqp Nat.not_prime_one
    · exact h
  have ht36 : t ≤ 36 := by
    by_contra h
    exact t_bound q k _ hk hk1 (Nat.pow_le_pow_right (by norm_num) (by omega)) hle
  obtain ⟨m, rfl⟩ : ∃ m, q = 2097152 * m + 1 := ⟨q / 2097152, hmod ▸ (Nat.div_add_mod q 2097152).symm⟩
  by_cases hex : 2097152 * m + 1 = 167772161
  · rw [hex] at hq
    exact exceptional hP hd hq
  · have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact absurd hqp Nat.not_prime_one
      · exact h
    exact no_small m t hm1 (m_bound m hle) h3 hex ht ht36 hfer
