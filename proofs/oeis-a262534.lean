import OMAStatements.S_oeis_a262534

/- A262534, statement #22650, first Lean proof #23198, earlier shortening
#49249. Jeppe Stig Nielsen observed the power-of-two restriction on OEIS.
Halve the even totient equation, then reduce Euler’s congruence modulo
the Mersenne number. In the reverse direction, one squaring step suffices
whenever the next Fermat factor is prime. -/
namespace TotientNeighbors

open OMA.S_oeis_a262534

private theorem halve (n : ℕ) (hn : 0 < n) (h : 2 * n.totient = n) :
    ∃ a : ℕ, n = 2 ^ (a + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ : 2 ∣ n := ⟨n.totient, h.symm⟩
    rcases Nat.even_or_odd m with he | ho
    · rw [Nat.totient_two_mul_of_even he] at h
      obtain ⟨a, ha⟩ := ih m (by omega) (by omega) (by omega)
      exact ⟨a + 1, by rw [ha, pow_succ' 2 (a+1)]⟩
    · rw [Nat.totient_two_mul_of_odd ho] at h
      have hm : m = 1 := by
        by_contra ne
        have := Nat.totient_lt m (by omega)
        omega
      exact ⟨0, by simp [hm]⟩

/-- Squaring the predecessor preserves a term whenever the term itself is prime. -/
private theorem square (x : ℕ) (hp : (x+1).Prime) (h : InA262534 (x+1)) :
    InA262534 (x^2+1) := by
  simp only [InA262534, Nat.add_sub_cancel, show ∀ z : ℕ, z+1-2 = z-1 by omega] at *
  have hx : 2 ≤ x := by omega
  have hc := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < x-1) (by omega : x-1 < x+1))).symm
  have fact : x^2-1 = (x-1)*(x+1) := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ x)
    nlinarith only [this, congrArg (x * ·) this, Nat.sub_add_cancel (by nlinarith : 1 ≤ x^2)]
  have pos := Nat.totient_pos.mpr (by omega : 0 < x)
  have tx := Nat.totient_gcd_mul_totient_mul x x
  rw [Nat.gcd_self, ← pow_two] at tx
  have ts : (x^2).totient = x.totient*x := by
    apply Nat.eq_of_mul_eq_mul_left pos
    simpa [mul_assoc] using tx
  rw [fact, Nat.totient_mul hc, Nat.totient_prime hp, Nat.add_sub_cancel, h.2.1, ts]
  exact ⟨by nlinarith, rfl, by rw [← mul_assoc, h.2.2, pow_two]⟩

private theorem tower (i : ℕ) (hi : i ≤ 5) : InA262534 (2^(2^i)+1) := by
  induction i with
  | zero => unfold InA262534; decide
  | succ i ih =>
    rw [pow_succ 2 i, pow_mul]
    apply square _ _ (ih (by omega))
    have : i ≤ 4 := by omega
    interval_cases i <;> norm_num

end TotientNeighbors

open TotientNeighbors in
theorem OMA.solution : type_of% @OMA.S_oeis_a262534.main := by
  intro k
  constructor
  · rintro ⟨⟨hk, hprev, hhalf⟩, hmax⟩
    obtain ⟨a, ha⟩ := halve (k-1) (by omega) hhalf
    have val : k = 2^(a+1)+1 := by omega
    have hb : a < 32 := by
      have : 2^(a+1) ≤ 2^32 := by omega
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    let m := 2^(a+1)-1
    have hm : m.totient = 2^a := by
      rw [ha, Nat.totient_prime_pow_succ Nat.prime_two] at hprev
      simpa [m, val] using hprev
    have hc : Nat.Coprime 2 m := by
      apply Nat.coprime_two_left.mpr
      simp [m, pow_succ, Nat.odd_iff]; omega
    have euler := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient hc).symm
    have rem := Nat.mod_eq_zero_of_dvd euler
    rw [hm] at rem
    change (2^(2^a)-1) % (2^(a+1)-1) = 0 at rem
    rw [Nat.pow_sub_one_mod_pow_sub_one] at rem
    have table : ∀ j : Fin 32, 2^(2^j.val % (j.val+1))-1 = 0 →
        2^(j.val+1)+1 ∈ ({3,5,17,257,65537,4294967297} : Finset ℕ) := by decide +kernel
    exact val ▸ table ⟨a, hb⟩ rem
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals refine ⟨?_, by decide⟩
    exacts [tower 0 (by decide), tower 1 (by decide), tower 2 (by decide),
      tower 3 (by decide), tower 4 (by decide), tower 5 (by decide)]
