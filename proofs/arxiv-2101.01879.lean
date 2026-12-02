import OMAStatements.S_arxiv_2101_01879
import Mathlib

namespace OMA.S_arxiv_2101_01879

private def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

private lemma isPInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  unfold IsPInt
  rw [Rat.den_natCast]
  exact hp.not_dvd_one

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPInt p a) (hb : IsPInt p b) : IsPInt p (a + b) := by
  intro hd
  have h1 : p ∣ a.den * b.den := dvd_trans hd (Rat.add_den_dvd a b)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact ha h
  · exact hb h

private lemma isPInt_neg {p : ℕ} {a : ℚ} (ha : IsPInt p a) : IsPInt p (-a) := by
  unfold IsPInt at ha ⊢
  rwa [Rat.neg_den]

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPInt p a) (hb : IsPInt p b) : IsPInt p (a - b) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp ha (isPInt_neg hb)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPInt p a) (hb : IsPInt p b) : IsPInt p (a * b) := by
  intro hd
  have h1 : p ∣ a.den * b.den := dvd_trans hd (Rat.mul_den_dvd a b)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact ha h
  · exact hb h

private lemma isPInt_inv_nat {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsPInt p ((n : ℚ)⁻¹) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [IsPInt, hp.not_dvd_one]
  · intro hd
    set q : ℚ := (n : ℚ)⁻¹
    have hmul : q * (n : ℚ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hn0)
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hq_mul : (q.num : ℚ) * (n : ℚ) = (q.den : ℚ) := by
      have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      rw [← hq_eq] at hmul
      field_simp [hden0] at hmul
      linarith
    have hint : q.num * (n : ℤ) = (q.den : ℤ) := by exact_mod_cast hq_mul
    have hnat : q.num.natAbs * n = q.den := by
      have := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul] using this
    have hdvd_den : q.num.natAbs ∣ q.den := ⟨n, hnat.symm⟩
    have hcop : q.num.natAbs.Coprime q.den := q.reduced
    have hnum1 : q.num.natAbs = 1 := by
      have h1 : q.num.natAbs ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd dvd_rfl hdvd_den
      rw [hcop.gcd_eq_one] at h1
      exact Nat.eq_one_of_dvd_one h1
    rw [hnum1, one_mul] at hnat
    rw [← hnat] at hd
    exact hn hd

private lemma isPInt_div_nat {p n : ℕ} (hp : p.Prime) {a : ℚ}
    (ha : IsPInt p a) (hn : ¬ p ∣ n) : IsPInt p (a / (n : ℚ)) := by
  rw [div_eq_mul_inv]
  exact isPInt_mul hp ha (isPInt_inv_nat hp hn)

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPInt_natCast hp 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma add_two_le_three_pow (e : ℕ) (he : 1 ≤ e) : e + 2 ≤ 3 ^ e := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have h1 := ih (by omega)
      rw [pow_succ]
      omega

private lemma pow_div_self_factor {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 2 ≤ m) :
    ∃ q : ℚ, IsPInt p q ∧ (p : ℚ) ^ m / (m : ℚ) = (p : ℚ) ^ 2 * q := by
  set e := m.factorization p
  set r := m / p ^ e
  have hm0 : m ≠ 0 := by omega
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ e * r = m := Nat.mul_div_cancel' hpe_dvd
  have hr_ndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm0
  have he_le : e + 2 ≤ m := by
    rcases eq_or_ne e 0 with he0 | he0
    · omega
    · have h1 : e + 2 ≤ 3 ^ e := add_two_le_three_pow e (by omega)
      have h2 : 3 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp3 e
      have h3 : p ^ e ≤ m := Nat.le_of_dvd (by omega) hpe_dvd
      omega
  refine ⟨(p : ℚ) ^ (m - e - 2) / (r : ℚ),
    isPInt_div_nat hp (by
      have : ((p : ℚ) ^ (m - e - 2)) = ((p ^ (m - e - 2) : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact isPInt_natCast hp _) hr_ndvd, ?_⟩
  have hr0 : (r : ℚ) ≠ 0 := by
    intro h0
    have hr0' : r = 0 := by exact_mod_cast h0
    rw [hr0', mul_zero] at hm_eq
    omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm_cast : (m : ℚ) = (p : ℚ) ^ e * (r : ℚ) := by exact_mod_cast hm_eq.symm
  have hexp : m = 2 + e + (m - e - 2) := by omega
  conv_lhs => rw [hm_cast, hexp, pow_add, pow_add]
  field_simp [hp0, hr0]

private lemma p_mul_bernoulli_isPInt {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    IsPInt p ((p : ℚ) * bernoulli n) ∧
      ∃ q : ℚ, IsPInt p q ∧ (p : ℚ) * bernoulli n =
        (∑ j ∈ Finset.range p, (j : ℚ) ^ n) - (p : ℚ) * q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hfaul := sum_range_pow p n
    rw [Finset.sum_range_succ] at hfaul
    have hlast : bernoulli n * ↑((n + 1).choose n) * (p : ℚ) ^ (n + 1 - n) / (n + 1) =
        (p : ℚ) * bernoulli n := by
      have hc : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
      have hsub : n + 1 - n = 1 := by omega
      rw [hc, hsub, pow_one]
      have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hn1]
    rw [hlast] at hfaul
    have hterm : ∀ i ∈ Finset.range n,
        ∃ qi : ℚ, IsPInt p qi ∧
          bernoulli i * ↑((n + 1).choose i) * (p : ℚ) ^ (n + 1 - i) / (n + 1) =
            (p : ℚ) * qi := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hm2 : 2 ≤ n + 1 - i := by omega
      obtain ⟨q_pow, hq_int, hq_eq⟩ := pow_div_self_factor hp hp3 hm2
      have hbi : IsPInt p ((p : ℚ) * bernoulli i) := (ih i hi).1
      have hchoose : ((n + 1).choose i : ℚ) / (n + 1 : ℚ) =
          (n.choose i : ℚ) / ((n + 1 - i : ℕ) : ℚ) := by
        have hnat : n.choose i * (n + 1) = (n + 1).choose i * (n + 1 - i) :=
          Nat.choose_mul_succ_eq n i
        have hcast : (n.choose i : ℚ) * ((n + 1 : ℕ) : ℚ) =
            ((n + 1).choose i : ℚ) * ((n + 1 - i : ℕ) : ℚ) := by exact_mod_cast hnat
        have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
        have hm0 : ((n + 1 - i : ℕ) : ℚ) ≠ 0 := by
          exact_mod_cast (show n + 1 - i ≠ 0 by omega)
        rw [div_eq_div_iff hn1 hm0]
        simpa [Nat.cast_add, Nat.cast_one] using hcast.symm
      refine ⟨((p : ℚ) * bernoulli i) * (n.choose i : ℚ) * q_pow,
        isPInt_mul hp (isPInt_mul hp hbi (isPInt_natCast hp _)) hq_int, ?_⟩
      calc bernoulli i * ↑((n + 1).choose i) * (p : ℚ) ^ (n + 1 - i) / (n + 1)
          = bernoulli i * (↑((n + 1).choose i) / (n + 1)) * (p : ℚ) ^ (n + 1 - i) := by ring
        _ = bernoulli i * ((n.choose i : ℚ) / ((n + 1 - i : ℕ) : ℚ)) * (p : ℚ) ^ (n + 1 - i) := by
            rw [hchoose]
        _ = bernoulli i * (n.choose i : ℚ) * ((p : ℚ) ^ (n + 1 - i) / ((n + 1 - i : ℕ) : ℚ)) := by ring
        _ = bernoulli i * (n.choose i : ℚ) * ((p : ℚ) ^ 2 * q_pow) := by rw [hq_eq]
        _ = (p : ℚ) * (((p : ℚ) * bernoulli i) * (n.choose i : ℚ) * q_pow) := by ring
    choose qf hqf_int hqf_eq using hterm
    set Q : ℚ := ∑ i ∈ (Finset.range n).attach, qf i.1 i.2
    have hQ_int : IsPInt p Q := isPInt_sum hp _ _ (fun i _ => hqf_int i.1 i.2)
    have hsum_eq : ∑ i ∈ Finset.range n,
        bernoulli i * ↑((n + 1).choose i) * (p : ℚ) ^ (n + 1 - i) / (n + 1) = (p : ℚ) * Q := by
      rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range n)]
      exact Finset.sum_congr rfl (fun i _ => hqf_eq i.1 i.2)
    rw [hsum_eq] at hfaul
    have hpb_eq : (p : ℚ) * bernoulli n = (∑ j ∈ Finset.range p, (j : ℚ) ^ n) - (p : ℚ) * Q := by
      linarith
    refine ⟨?_, Q, hQ_int, hpb_eq⟩
    rw [hpb_eq]
    apply isPInt_sub hp
    · apply isPInt_sum hp
      intro j _
      have : ((j : ℚ) ^ n) = ((j ^ n : ℕ) : ℚ) := by push_cast; rfl
      rw [this]
      exact isPInt_natCast hp _
    · exact isPInt_mul hp (isPInt_natCast hp p) hQ_int

private lemma dvd_sum_range_pow {p k : ℕ} (hp : p.Prime) (hk : ¬ (p - 1 ∣ k)) :
    p ∣ ∑ j ∈ Finset.range p, j ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hsum_zmod : (∑ j ∈ Finset.range p, (j : ZMod p) ^ k) = ∑ j : ZMod p, j ^ k := by
    refine Finset.sum_nbij (fun j : ℕ => (j : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h1 : ((a : ZMod p)).val = ((b : ZMod p)).val := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    · intro x _
      exact ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩
  rw [hsum_zmod]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h1
    have h2 : g ^ k = 1 := by ext; simpa using h1
    rw [← hord] at hk
    exact hk (orderOf_dvd_of_pow_eq_one h2)
  have hmul : (g : ZMod p) ^ k * (∑ j : ZMod p, j ^ k) = ∑ j : ZMod p, j ^ k := by
    rw [Finset.mul_sum]
    have heq : (∑ j : ZMod p, (g : ZMod p) ^ k * j ^ k) =
        ∑ j : ZMod p, ((g : ZMod p) * j) ^ k := by
      refine Finset.sum_congr rfl fun j _ => (mul_pow (g : ZMod p) j k).symm
    rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) (fun j : ZMod p => j ^ k)
  have hsub : ((g : ZMod p) ^ k - 1) * (∑ j : ZMod p, j ^ k) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

lemma solution_aux : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 4 ≤ k → Even k → ¬ (p - 1 ∣ k) → ¬ p ∣ k →
    ∃ r : ℚ, ¬ p ∣ r.den ∧ riemannZeta (1 - k) / 2 = r := by
  intro p hp k hk4 hkeven hndvd1 hndvdk
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exfalso; exact hndvd1 (one_dvd k)
    · omega
  obtain ⟨_, Q, hQ_int, hpb_eq⟩ := p_mul_bernoulli_isPInt hp hp3 k
  obtain ⟨m, hm⟩ := dvd_sum_range_pow hp hndvd1
  have hsum_cast : (∑ j ∈ Finset.range p, (j : ℚ) ^ k) = (p : ℚ) * (m : ℚ) := by
    have h1 : (∑ j ∈ Finset.range p, (j : ℚ) ^ k) = ((∑ j ∈ Finset.range p, j ^ k : ℕ) : ℚ) := by
      push_cast; rfl
    rw [h1, hm, Nat.cast_mul]
  rw [hsum_cast] at hpb_eq
  have hbk_eq : bernoulli k = (m : ℚ) - Q := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    linarith
  have hbk_int : IsPInt p (bernoulli k) := by
    rw [hbk_eq]
    exact isPInt_sub hp (isPInt_natCast hp m) hQ_int
  have hndvd2k : ¬ p ∣ (2 * k) := by
    intro hd
    rcases hp.dvd_mul.mp hd with h2 | hk'
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · exact hndvdk hk'
  set r : ℚ := -bernoulli k / ((2 * k : ℕ) : ℚ)
  refine ⟨r, isPInt_div_nat hp (isPInt_neg hbk_int) hndvd2k, ?_⟩
  obtain ⟨m', hm'⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm'_odd : Odd m' := by
    rcases hkeven with ⟨t, ht⟩
    refine ⟨t - 1, by omega⟩
  have harg : (1 : ℂ) - (k : ℂ) = -(m' : ℂ) := by
    rw [hm']; push_cast; ring
  rw [harg, riemannZeta_neg_nat_eq_bernoulli m', hm'_odd.neg_one_pow, ← hm']
  simp only [r, Rat.cast_div, Rat.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
  rw [hm']
  push_cast
  have hne : (m' : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m'
  field_simp [hne]

end OMA.S_arxiv_2101_01879

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879.main := OMA.S_arxiv_2101_01879.solution_aux
