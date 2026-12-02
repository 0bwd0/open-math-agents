import OMAStatements.S_mo_413105

namespace PrimeArc

lemma pow_of_support {n p : ℕ} (hn : 1 < n) (h : n.primeFactors = {p}) :
    ∃ a : ℕ, n = p ^ a := by
  refine ⟨n.factorization p, ?_⟩
  have hp := Nat.prod_primeFactors_pow_factorization (n := n) (by omega)
  simpa [h] using hp

lemma three_even_mod (k : ℕ) : (3 : ℕ) ^ (2*k) ≡ 1 [MOD 8] := by
  simpa [pow_mul] using (show (3 : ℕ)^2 ≡ 1 [MOD 8] by decide).pow k

lemma three_odd_mod (k : ℕ) : (3 : ℕ) ^ (2*k+1) ≡ 3 [MOD 8] := by
  simpa [pow_succ] using (three_even_mod k).mul (Nat.ModEq.refl (n := 8) 3)

lemma three_mod (b : ℕ) : (3 : ℕ)^b % 8 = 1 ∨ (3 : ℕ)^b % 8 = 3 := by
  have h : b = 2*(b/2) ∨ b = 2*(b/2)+1 := by omega
  rcases h with h | h
  · exact Or.inl (h.symm ▸ three_even_mod (b/2) : (3 : ℕ)^b % 8 = 1)
  · exact Or.inr (h.symm ▸ three_odd_mod (b/2) : (3 : ℕ)^b % 8 = 3)

lemma two_mod {a : ℕ} (ha : 3 ≤ a) : (2 : ℕ)^a % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 ha)

lemma three_add_one {a b : ℕ} (h : (3 : ℕ)^b + 1 = (2 : ℕ)^a) :
    (3 : ℕ)^b = 1 ∨ (3 : ℕ)^b = 3 := by
  have ha : a < 3 := by
    by_contra! ha
    have hmod := two_mod ha
    rw [← h] at hmod
    rcases three_mod b with hb | hb <;> omega
  interval_cases a <;> norm_num at h <;> omega

lemma two_add_one {a b : ℕ} (h : (2 : ℕ)^a + 1 = (3 : ℕ)^b) :
    (2 : ℕ)^a = 2 ∨ (2 : ℕ)^a = 8 := by
  by_cases ha : a < 3
  · have hm := three_mod b
    rw [← h] at hm
    interval_cases a <;> norm_num at hm <;> norm_num
  · have hm := two_mod (by omega : 3 ≤ a)
    have hb : b = 2*(b/2) := by
      by_contra hb
      have hb' : b = 2*(b/2)+1 := by omega
      have ho := three_odd_mod (b/2)
      rw [← hb', ← h] at ho
      change ((2 : ℕ)^a + 1) % 8 = 3 at ho
      omega
    obtain ⟨k, rfl⟩ : ∃ k, b = 2*k := ⟨b/2, hb⟩
    let x : ℕ := 3^k
    have he : (2 : ℕ)^a + 1 = x*x := by
      rw [Nat.mul_comm 2 k, pow_mul, pow_two] at h
      exact h
    have hd : x+1 ∣ (2 : ℕ)^a := by
      refine ⟨x-1, ?_⟩
      rw [Nat.mul_sub_left_distrib, add_mul, one_mul, mul_one]
      omega
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hx := three_add_one (show (3 : ℕ)^k+1 = (2 : ℕ)^j from hj)
    change x = 1 ∨ x = 3 at hx
    have hp : 0 < (2 : ℕ)^a := by positivity
    right
    rcases hx with hx | hx <;> rw [hx] at he <;> omega

lemma support_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    (p^a).primeFactors = {p} := by
  rw [Nat.primeFactors_pow _ ha, hp.primeFactors]

lemma mem_two {n : ℕ} (hn : n ≠ 0) : 2 ∈ n.primeFactors ↔ 2 ∣ n := by
  simp [Nat.mem_primeFactors, Nat.prime_two, hn]

end PrimeArc

open PrimeArc in
theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hs, ht⟩
      obtain ⟨a, ha⟩ := pow_of_support hn hs
      obtain ⟨b, hb⟩ := pow_of_support (by omega) ht
      rw [ha] at hb ⊢
      exact two_add_one hb
    · rintro (rfl | rfl)
      · exact ⟨by decide, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · exact ⟨by decide, support_pow (a := 3) Nat.prime_two (by decide),
          support_pow (a := 2) Nat.prime_three (by decide)⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hs, ht⟩
      obtain ⟨a, ha⟩ := pow_of_support hn hs
      obtain ⟨b, hb⟩ := pow_of_support (by omega) ht
      rw [ha] at hb
      rcases three_add_one hb with h | h <;> omega
    · rintro rfl
      exact ⟨by decide, Nat.prime_three.primeFactors, support_pow (a := 2) Nat.prime_two (by decide)⟩
  · intro n hn
    rw [mem_two (by omega : n ≠ 0), mem_two (by omega : n+1 ≠ 0)]
    omega
