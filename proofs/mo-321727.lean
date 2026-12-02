import OMAStatements.S_mo_321727
import Mathlib

namespace W281
open NumberField UniqueFactorizationMonoid Ideal

abbrev K8 : Type := CyclotomicField 8 ℚ

instance ne8 : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩

instance k8cyc : IsCyclotomicExtension {8} ℚ K8 := CyclotomicField.isCyclotomicExtension 8 ℚ

instance k8nf : NumberField K8 := IsCyclotomicExtension.numberField {8} ℚ K8

theorem sq_odd_zmod8 (p : ℕ) (hp : p % 2 = 1) : (p : ZMod 8) ^ 2 = 1 := by
  rw [← ZMod.natCast_mod p 8]
  have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : p % 8 % 2 = 1 := by omega
  interval_cases (p % 8) <;> simp_all <;> decide

theorem prime_part (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    Even (normalizedFactors (Ideal.span {(p : 𝓞 K8)})).card ∧
      Squarefree (Ideal.span {(p : 𝓞 K8)}) := by
  have := Fact.mk hp
  have : IsGalois ℚ K8 := IsCyclotomicExtension.isGalois {8} ℚ K8
  set I0 : Ideal ℤ := Ideal.span {(p : ℤ)} with hI0
  have hne : I0 ≠ ⊥ := by
    rw [hI0, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hprime : I0.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have : I0.IsMaximal := hprime.isMaximal hne
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K8)) I0 = Ideal.span {(p : 𝓞 K8)} := by
    rw [hI0, Ideal.map_span]; simp
  have hmapne : Ideal.map (algebraMap ℤ (𝓞 K8)) I0 ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hne
  have hm8 : ¬ p ∣ 8 := by
    intro h
    have h' : p ∣ 2 ^ 3 := by norm_num; exact h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
  have hcount : ∀ P ∈ normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K8)) I0),
      (normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K8)) I0)).count P = 1 := by
    intro P hP
    have hPo := (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 K8) hne).mpr hP
    have : P.IsPrime := hPo.1
    have : P.LiesOver I0 := hPo.2
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count I0 P hmapne]
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K8 P hm8
  have hset : I0.primesOver (𝓞 K8) =
      ↑(normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K8)) I0)).toFinset := by
    ext P
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 K8) hne
  have hcard : (normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K8)) I0)).card =
      (I0.primesOver (𝓞 K8)).ncard := by
    rw [hset, Set.ncard_coe_finset, ← Multiset.toFinset_sum_count_eq]
    rw [Finset.sum_congr rfl (fun P hP => hcount P (Multiset.mem_toFinset.mp hP))]
    simp
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I0 (𝓞 K8) Gal(K8/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K8 hm8,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K8 hm8] at hfund
  have hG : Nat.card Gal(K8/ℚ) = 4 := by
    rw [IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank (n := 8) K8
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    decide
  have hord : orderOf (p : ZMod 8) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (sq_odd_zmod8 p (Nat.odd_iff.mp (hp.odd_of_ne_two hodd)))
  rw [← hmap]
  refine ⟨?_, ?_⟩
  · rw [hcard]
    have h4 : (I0.primesOver (𝓞 K8)).ncard * orderOf (p : ZMod 8) = 4 := by
      rw [hG] at hfund; simpa using hfund
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h | h
    · rw [h, mul_one] at h4; rw [h4]; decide
    · rw [h] at h4; rw [show (I0.primesOver (𝓞 K8)).ncard = 2 by omega]; decide
  · rw [squarefree_iff_nodup_normalizedFactors hmapne, Multiset.nodup_iff_count_le_one]
    intro P
    by_cases hP : P ∈ normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K8)) I0)
    · rw [hcount P hP]
    · rw [Multiset.count_eq_zero.mpr hP]; norm_num

theorem odd_part (n : ℕ) (hn : Odd n) :
    Even (normalizedFactors (Ideal.span {(n : 𝓞 K8)})).card ∧
      (Squarefree n → Squarefree (Ideal.span {(n : 𝓞 K8)})) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd hn (by decide)
  | one =>
    rw [Nat.cast_one, Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one]
    exact ⟨by simp, fun _ => squarefree_one⟩
  | prime p hp =>
    have h2 : p ≠ 2 := by rintro rfl; exact absurd hn (by decide)
    exact ⟨(prime_part p hp h2).1, fun _ => (prime_part p hp h2).2⟩
  | mul a b iha ihb =>
    have hab := Nat.odd_mul.mp hn
    obtain ⟨ea, sa⟩ := iha hab.1
    obtain ⟨eb, sb⟩ := ihb hab.2
    have ha0 : (a : 𝓞 K8) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact absurd hab.1 (by decide))
    have hb0 : (b : 𝓞 K8) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact absurd hab.2 (by decide))
    have hA : Ideal.span {(a : 𝓞 K8)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha0
    have hB : Ideal.span {(b : 𝓞 K8)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hb0
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
    refine ⟨?_, fun hsq => ?_⟩
    · rw [normalizedFactors_mul hA hB, Multiset.card_add]
      exact ea.add eb
    · obtain ⟨hcop, hsa, hsb⟩ := Nat.squarefree_mul_iff.mp hsq
      rw [squarefree_mul_iff]
      refine ⟨IsCoprime.isRelPrime ?_, sa hsa, sb hsb⟩
      rw [Ideal.isCoprime_span_singleton_iff]
      have := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (𝓞 K8))
      simpa using this

end W281

namespace W281

theorem count_dvd (N d : ℕ) :
    ((Finset.range N).filter (fun i => d ∣ 2 * i + 1)).card ≤ (2 * N) / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card_of_injOn (fun i => 2 * i + 1)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i _ j _ h
    simp only at h
    omega

theorem sum_inv_sq (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((2 * k + 3 : ℝ) ^ 2) ≤ 1 / 4 - 1 / (4 * (M + 1)) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : (1 : ℝ) / ((2 * M + 3) ^ 2) ≤ 1 / (4 * (M + 1)) - 1 / (4 * ((M + 1 : ℕ) + 1)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem nonsq_count (N : ℕ) :
    ((Finset.range N).filter (fun i => ¬ Squarefree (2 * i + 1))).card ≤ (N : ℝ) / 2 := by
  have hsub : (Finset.range N).filter (fun i => ¬ Squarefree (2 * i + 1)) ⊆
      (Finset.range N).biUnion
        (fun k => (Finset.range N).filter (fun i => (2 * k + 3) ^ 2 ∣ 2 * i + 1)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p * p ∣ 2 * i + 1 := by
      by_contra hc
      push Not at hc
      exact hi.2 (Nat.squarefree_iff_prime_squarefree.mpr hc)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 * i + 1 := dvd_trans (Dvd.intro 2 rfl) hpd
      omega
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hple : p ≤ 2 * i + 1 :=
      Nat.le_of_dvd (by omega) (dvd_trans (Dvd.intro p rfl) hpd)
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨(p - 3) / 2, by omega, hi.1, ?_⟩
    have : 2 * ((p - 3) / 2) + 3 = p := by omega
    rw [this, sq]; exact hpd
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.range N)
    (t := fun k => (Finset.range N).filter (fun i => (2 * k + 3) ^ 2 ∣ 2 * i + 1))
  have h3 : ∑ k ∈ Finset.range N,
      (((Finset.range N).filter (fun i => (2 * k + 3) ^ 2 ∣ 2 * i + 1)).card : ℝ) ≤
      ∑ k ∈ Finset.range N, (2 * N : ℝ) * (1 / ((2 * k + 3 : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro k _
    have := count_dvd N ((2 * k + 3) ^ 2)
    have h4 : (((2 * N) / ((2 * k + 3) ^ 2) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / (((2 * k + 3) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    push_cast at h4
    rw [mul_one_div]
    calc _ ≤ (((2 * N) / ((2 * k + 3) ^ 2) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := h4
  rw [← Finset.mul_sum] at h3
  have h5 := sum_inv_sq N
  have h6 : (0 : ℝ) ≤ 1 / (4 * (N + 1)) := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (((Finset.range N).filter (fun i => ¬ Squarefree (2 * i + 1))).card : ℝ)
      ≤ (((Finset.range N).biUnion
        (fun k => (Finset.range N).filter (fun i => (2 * k + 3) ^ 2 ∣ 2 * i + 1))).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ k ∈ Finset.range N,
      (((Finset.range N).filter (fun i => (2 * k + 3) ^ 2 ∣ 2 * i + 1)).card : ℝ) := by
        exact_mod_cast h2
    _ ≤ _ := h3
    _ ≤ (2 * N : ℝ) * (1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = N / 2 := by ring

theorem sq_count (N : ℕ) :
    (N : ℝ) / 2 ≤ ((Finset.range N).filter (fun i => Squarefree (2 * i + 1))).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (fun i => Squarefree (2 * i + 1))
  have h2 := nonsq_count N
  rw [Finset.card_range] at h
  have : (((Finset.range N).filter (fun i => Squarefree (2 * i + 1))).card : ℝ) +
      ((Finset.range N).filter (fun i => ¬ Squarefree (2 * i + 1))).card = N := by
    exact_mod_cast h
  linarith

end W281

namespace W281
open NumberField UniqueFactorizationMonoid Filter Topology

theorem mob_odd (n : ℕ) (hn : Odd n) : 0 ≤ OMA.S_mo_321727.mobius K8 (n : 𝓞 K8) ∧
    (Squarefree n → OMA.S_mo_321727.mobius K8 (n : 𝓞 K8) = 1) := by
  obtain ⟨he, hs⟩ := odd_part n hn
  unfold OMA.S_mo_321727.mobius
  constructor
  · split_ifs
    · rw [he.neg_one_pow]; norm_num
    · exact le_refl _
  · intro hsq
    rw [if_pos (hs hsq), he.neg_one_pow]

end W281

open NumberField UniqueFactorizationMonoid Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321727.main) := by
  intro h
  have ht := h W281.K8 2 1 two_ne_zero
  have hev := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  have hN := hN0 (N0 + 1) (by omega)
  set N := N0 + 1 with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  have hsum : (((Finset.range N).filter (fun i => Squarefree (2 * i + 1))).card : ℝ) ≤
      ∑ i ∈ Finset.range N, OMA.S_mo_321727.mobius W281.K8 (2 * (i : 𝓞 W281.K8) + 1) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    have hc : (2 * (i : 𝓞 W281.K8) + 1) = ((2 * i + 1 : ℕ) : 𝓞 W281.K8) := by push_cast; ring
    rw [hc]
    have hodd : Odd (2 * i + 1) := ⟨i, rfl⟩
    obtain ⟨h0, h1⟩ := W281.mob_odd (2 * i + 1) hodd
    split_ifs with hs
    · rw [h1 hs]; norm_num
    · simpa using h0
  have hc := W281.sq_count N
  have : (1 : ℝ) / 2 ≤ (∑ i ∈ Finset.range N,
      OMA.S_mo_321727.mobius W281.K8 (2 * (i : 𝓞 W281.K8) + 1)) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  linarith
