import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1

namespace SmoothFixedPoints

open OMA.S_oeis_a117339

private theorem prime_factor_le_getLast {n p : ℕ} (h : n.primeFactorsList ≠ [])
    (hp : p ∈ n.primeFactorsList) : p ≤ n.primeFactorsList.getLast h := by
  have hsplit := List.dropLast_append_getLast h
  have hpair := (Nat.primeFactorsList_sorted n).pairwise
  rw [← hsplit] at hpair hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.pairwise_append.mp hpair).2.2 _ hp _ (by simp)
  · simp at hp
    exact hp.le

theorem fixed_double_iff {x : ℕ} (hx : 0 < x) :
    reduceSum (x + x) = x ↔ ∃ e : ℕ, 0 < e ∧ x = 2 ^ e := by
  constructor
  · intro hfix
    have hnprime : ¬ (x + x).Prime := by
      intro hp
      simp [reduceSum, hp] at hfix
      omega
    have hnonempty : (x + x).primeFactorsList ≠ [] := by
      intro hh
      rcases (Nat.primeFactorsList_eq_nil _).1 hh with hzero | hone <;> omega
    let p := (x + x).primeFactorsList.getLast hnonempty
    have hget : (x + x).primeFactorsList.getLastD 1 = p := by
      simp [p, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hnonempty]
    have hpmem : p ∈ (x + x).primeFactorsList := List.getLast_mem hnonempty
    have hpdiv := Nat.dvd_of_mem_primeFactorsList hpmem
    simp only [reduceSum, if_neg hnprime, hget] at hfix
    have heq := Nat.div_mul_cancel hpdiv
    rw [hfix, ← two_mul, mul_comm 2 x] at heq
    have hp : p = 2 := Nat.eq_of_mul_eq_mul_left hx heq
    have hall {q : ℕ} (hq : q.Prime) (hqd : q ∣ x + x) : q = 2 := by
      have hqm := (Nat.mem_primeFactorsList_iff_dvd (by omega : x + x ≠ 0) hq).2 hqd
      have hle : q ≤ p := prime_factor_le_getLast hnonempty hqm
      have htwo := hq.two_le
      omega
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : x + x ≠ 0) @hall
    let e := (x + x).primeFactorsList.length - 1
    have heqLength : (x + x).primeFactorsList.length = e + 1 := by
      have hlen : (x + x).primeFactorsList.length ≠ 0 := by simpa using hnonempty
      dsimp [e]
      omega
    rw [heqLength, pow_succ', ← two_mul] at hpow
    have he : x = 2 ^ e := Nat.eq_of_mul_eq_mul_left (by decide) hpow
    refine ⟨e, ?_, he⟩
    by_contra! h
    have ez : e = 0 := by omega
    have hxone : x = 1 := by simpa [ez] using he
    exact hnprime (by simpa [hxone] using Nat.prime_two)
  · rintro ⟨e, he, rfl⟩
    have hlt : 1 < (2 : ℕ) ^ e := one_lt_pow₀ (by decide) he.ne'
    have hnprime : ¬ ((2 : ℕ) ^ e + 2 ^ e).Prime := by
      intro hp
      have hd : 2 ∣ (2 : ℕ) ^ e + 2 ^ e := by rw [← two_mul]; exact dvd_mul_right _ _
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
    have hget : (((2 : ℕ) ^ e + 2 ^ e).primeFactorsList.getLastD 1) = 2 := by
      rw [← two_mul, ← pow_succ', Nat.prime_two.primeFactorsList_pow]
      simp [List.getLast?_replicate]
    rw [reduceSum, if_neg hnprime, hget, ← two_mul]
    exact Nat.mul_div_cancel_left _ (by decide)

theorem constant_tail_iff {a b i : ℕ} (hi : 0 < term a b i) :
    (∀ m ≥ i, term a b m = term a b i) ↔
      ∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e := by
  constructor
  · intro h
    have hnext := h (i + 1) (by omega)
    have hafter := h (i + 2) (by omega)
    change reduceSum (term a b i + term a b (i + 1)) = term a b i at hafter
    rw [hnext] at hafter
    obtain ⟨e, he, hx⟩ := (fixed_double_iff hi).1 hafter
    exact ⟨e, he, hx, hnext.trans hx⟩
  · rintro ⟨e, he, h₀, h₁⟩ m hm
    have hfix := (fixed_double_iff (by positivity : 0 < (2 : ℕ) ^ e)).2 ⟨e, he, rfl⟩
    have hconstant (j : ℕ) : term a b (i + j) = 2 ^ e := by
      induction j using Nat.twoStepInduction with
      | zero => simpa using h₀
      | one => exact h₁
      | more j hj hj' =>
        change reduceSum (term a b (i + j) + term a b (i + (j + 1))) = 2 ^ e
        rw [hj, hj']
        exact hfix
    rw [h₀]
    simpa only [Nat.add_sub_of_le hm] using hconstant (m - i)

end SmoothFixedPoints


theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1_H1_R1.H3 :=
  fun _ _ _ hi => SmoothFixedPoints.constant_tail_iff hi
