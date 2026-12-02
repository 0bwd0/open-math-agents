import OMAStatements.S_oeis_a273379
import Mathlib

namespace OMA.W187

def comp (p : ℕ) : Bool :=
  (p % 2 == 0 && p != 2) || (p % 3 == 0 && p != 3) || (p % 5 == 0 && p != 5) ||
  (p % 7 == 0 && p != 7) || (p % 11 == 0 && p != 11) || (p % 13 == 0 && p != 13) ||
  (p % 17 == 0 && p != 17) || (p % 19 == 0 && p != 19) || (p % 23 == 0 && p != 23)

mutual
def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, B, p, T =>
    if T = 0 then false else
    if B < p then true else
    if B < p*p ∧ 2 ≤ T then true else
    if B < p*p*p ∧ 4 ≤ T then true else
    chk f B (p+1) T && (comp p || pw f B p p 1 T)
def pw : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, B, p, q, e, T =>
    if B < q then true else chk f (B/q) (p+1) (T/(e+1)) && pw f B p (q*p) (e+1) T
end

theorem comp_sound {p : ℕ} (h : comp p = true) : ¬ p.Prime := by
  intro hp
  have key : ∀ d, 2 ≤ d → p % d = 0 → p ≠ d → False := fun d hd h1 h2 => by
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h1) with h | h <;> omega
  simp only [comp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> exact key _ (by norm_num) h.1 h.2

def P (p m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q

theorem eq_one_of {p m : ℕ} (hm : 0 < m) (hP : P p m) (hB : m < p) : m = 1 := by
  by_contra h
  have h1 := hP _ (Nat.minFac_prime h) (Nat.minFac_dvd m)
  have h2 := Nat.minFac_le hm
  omega

theorem le2 {p m : ℕ} (hm : 0 < m) (hP : P p m) (hB : m < p * p) :
    m.divisors.card ≤ 2 := by
  by_cases h1 : m = 1
  · subst h1; simp
  by_cases hpr : m.Prime
  · rw [Nat.Prime.divisors hpr]; exact Finset.card_le_two
  · have h3 := Nat.minFac_sq_le_self hm hpr
    have h2 := hP _ (Nat.minFac_prime h1) (Nat.minFac_dvd m)
    have : p * p ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h2 h2
    omega

theorem le4 {p m : ℕ} (hm : 0 < m) (hP : P p m) (hB : m < p * p * p) :
    m.divisors.card ≤ 4 := by
  by_cases h1 : m = 1
  · subst h1; simp
  have hq := Nat.minFac_prime h1
  have hpq := hP _ hq (Nat.minFac_dvd m)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  have hkP : P p k := fun r hr hrk => hP r hr (hk ▸ dvd_mul_of_dvd_right hrk _)
  have hkB : k < p * p := by
    have : p * k < p * (p * p) := by
      calc p * k ≤ m.minFac * k := Nat.mul_le_mul_right _ hpq
        _ = m := hk.symm
        _ < p * (p * p) := by rw [← mul_assoc]; exact hB
    exact Nat.lt_of_mul_lt_mul_left this
  have h2 := le2 hk0 hkP hkB
  rw [hk, Nat.divisors_mul]
  calc _ ≤ m.minFac.divisors.card * k.divisors.card := Finset.card_mul_le
    _ ≤ 2 * 2 := Nat.mul_le_mul (by rw [hq.divisors]; exact Finset.card_le_two) h2

theorem sound : ∀ f : ℕ, (∀ B p T m : ℕ, 2 ≤ p → chk f B p T = true → 0 < m → m ≤ B →
      P p m → m.divisors.card ≤ T) ∧
    (∀ B p q e T m : ℕ, p.Prime → q = p ^ e → 1 ≤ e → pw f B p q e T = true → 0 < m →
      m ≤ B → P p m → p ^ e ∣ m → m.divisors.card ≤ T)
  | 0 => ⟨by intros; simp_all [chk], by intros; simp_all [pw]⟩
  | f+1 => by
    obtain ⟨ih1, ih2⟩ := sound f
    refine ⟨?_, ?_⟩
    · intro B p T m hp h hm hmB hP
      simp only [chk] at h
      split_ifs at h with h0 h1 h2 h3
      · rw [eq_one_of hm hP (by omega)]; simp; omega
      · exact le_trans (le2 hm hP (by omega)) h2.2
      · exact le_trans (le4 hm hP (by omega)) h3.2
      · rw [Bool.and_eq_true, Bool.or_eq_true] at h
        by_cases hd : p ∣ m
        · have hpp : p.Prime := by
            have h5 := hP _ (Nat.minFac_prime (by omega : p ≠ 1))
              (dvd_trans (Nat.minFac_dvd p) hd)
            have h6 := Nat.minFac_le (by omega : 0 < p)
            have e : p.minFac = p := by omega
            rw [← e]; exact Nat.minFac_prime (by omega)
          rcases h.2 with hc | hc
          · exact absurd hpp (comp_sound hc)
          · exact ih2 B p p 1 T m hpp (by simp) le_rfl hc hm hmB hP (by simpa using hd)
        · refine ih1 B (p+1) T m (by omega) h.1 hm hmB (fun r hr hrm => ?_)
          have h7 := hP r hr hrm
          rcases h7.lt_or_eq with h8 | h8
          · omega
          · subst h8; exact absurd hrm hd
    · intro B p q e T m hp hq he h hm hmB hP hdiv
      simp only [pw] at h
      split_ifs at h with h1
      · exfalso
        have := Nat.le_of_dvd hm hdiv
        omega
      · rw [Bool.and_eq_true] at h
        by_cases hd2 : p ^ (e+1) ∣ m
        · exact ih2 B p (q*p) (e+1) T m hp (by rw [hq, pow_succ]) (by omega) h.2 hm hmB hP hd2
        · obtain ⟨k, hk⟩ := hdiv
          have hpk : ¬ p ∣ k := fun ⟨j, hj⟩ => hd2 ⟨j, by rw [hk, hj, pow_succ]; ring⟩
          have hcop : Nat.Coprime (p ^ e) k :=
            Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)
          have hk0 : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h' | h'
            · rw [h', mul_zero] at hk; omega
            · exact h'
          have hqpos : 0 < q := by rw [hq]; exact pow_pos hp.pos _
          have hkB : k ≤ B / q := by
            rw [Nat.le_div_iff_mul_le hqpos]
            calc k * q = m := by rw [hk, hq, mul_comm]
              _ ≤ B := hmB
          have hkP : P (p+1) k := fun r hr hrk => by
            have h7 := hP r hr (hk ▸ dvd_mul_of_dvd_right hrk _)
            rcases h7.lt_or_eq with h8 | h8
            · omega
            · subst h8; exact absurd hrk hpk
          have h9 := ih1 (B/q) (p+1) (T/(e+1)) k (by have := hp.two_le; omega) h.1 hk0 hkB hkP
          rw [hk, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hp,
            Finset.card_map, Finset.card_range]
          calc (e+1) * k.divisors.card ≤ (e+1) * (T/(e+1)) := Nat.mul_le_mul_left _ h9
            _ ≤ T := Nat.mul_div_le T (e+1)

theorem chk_big : chk 3000 107442719 2 768 = true := by decide +kernel

theorem consec {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (h : ∀ t, a < t → t < b → ¬ t.Prime) : OMA.S_oeis_a273379.ConsecutivePrimes a b :=
  ⟨ha, hb, hab, fun t ht h1 h2 => h t h1 h2 ht⟩

end OMA.W187

theorem OMA.solution : type_of% @OMA.S_oeis_a273379.main := by
  refine ⟨107442720, 13, 17, 19, ⟨by norm_num, ?_⟩, ?_, ?_, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · intro m hm hmn
    have hd : (107442720:ℕ).divisors.card = 768 := by
      have e : (107442720:ℕ) = 864 * 385 * 323 := by norm_num
      rw [e, Nat.Coprime.card_divisors_mul (by norm_num), Nat.Coprime.card_divisors_mul (by norm_num)]
      decide +kernel
    rw [hd]
    exact (OMA.W187.sound 3000).1 107442719 2 768 m le_rfl OMA.W187.chk_big hm (by omega)
      (fun q hq _ => hq.two_le)
  · refine OMA.W187.consec (by norm_num) (by norm_num) (by norm_num) (fun t h1 h2 => ?_)
    interval_cases t <;> norm_num
  · refine OMA.W187.consec (by norm_num) (by norm_num) (by norm_num) (fun t h1 h2 => ?_)
    interval_cases t <;> norm_num
  · intro t ht hdvd
    have e : (107442720:ℕ) = 2^5 * 3^3 * 5 * 7 * 11 * 17 * 19 := by norm_num
    rw [e] at hdvd
    simp only [ht.dvd_mul] at hdvd
    rcases hdvd with (((((h|h)|h)|h)|h)|h)|h
    · have := (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 (ht.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 (ht.dvd_of_dvd_pow h); omega
    all_goals have := (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 h; omega
