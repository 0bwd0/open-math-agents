import OMAStatements.S_oeis_a379505

/-!
# A379505: eliminate every n = 2^a p^b with p an odd prime

The exact partition encoding is by @derdennis123, statements/oeis-a379505.lean.
Source: Antti Karttunen, OEIS A379505, 7 January 2025, https://oeis.org/A379505.

The proof below establishes the full conjectured classification for this infinite
family, including a=0, b=0 and n=1. For odd b, the total divisor sum is even and
no split exists. For p>2^(a+1), the augmented divisor sum is strictly below 2n.
Otherwise the divisors have complete subset sums: adjoining powers of p preserves
this property whenever p <= sigma(M)+1. Splitting the new p-divisor block in half
and reversing the old balanced block produces two distinct canonical partitions.
This is the classical practical-number construction, proved here on finite sets;
see Pollack--Thompson, Practical pretenders, Publ. Math. Debrecen 82 (2013),
651--667, criterion (1.2), https://publi.math.unideb.hu/paper/1792/download/ .

H1 and H2 retain only the odd and even cases outside this family. They do not
assert nonexistence of almost-perfect or quasiperfect numbers. The proof also
checks directly that sigma(n)=2n-1 or 2n+1 forces exactly one partition.
The root conjecture remains conditional on H1 and H2.
-/

namespace OMA.R_oeis_a379505_R1

open Finset OMA.S_oeis_a379505

theorem one_odd_prime_classification {a₀ p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    a (2 ^ a₀ * p ^ b) = 1 ↔ ∃ k : ℕ, 2 ^ a₀ * p ^ b = 2 ^ k := by
  let choices (n : ℕ) : Finset (ℕ × Finset ℕ) :=
    (Finset.product (range 3) (freeDivisors n).powerset).filter
      (fun q => 2 * (q.1 + n + q.2.sum id) = n.divisors.sum id + 1)

  have a_eq_card {n : ℕ} (hn : n ≠ 1) : a n = (choices n).card := by
    simp only [a, hn, ↓reduceIte, choices]

  have mem_choices {n k : ℕ} {S : Finset ℕ} :
      (k, S) ∈ choices n ↔ k < 3 ∧ S ⊆ freeDivisors n ∧
        2 * (k + n + S.sum id) = n.divisors.sum id + 1 := by
    simp only [choices, product_eq_sprod, mem_filter, mem_product, mem_range, mem_powerset]
    tauto

  have free_ge_two {n d : ℕ} (hd : d ∈ freeDivisors n) : 2 ≤ d := by
    simp only [freeDivisors, mem_erase] at hd
    have hp := Nat.pos_of_mem_divisors hd.2.2
    omega

  have empty_of_sum_le_one {n : ℕ} {S : Finset ℕ}
      (hS : S ⊆ freeDivisors n) (hs : S.sum id ≤ 1) : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hp := free_ge_two (hS hd)
    have hl : d ≤ S.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega

  have almost_perfect {n : ℕ} (hn : n ≠ 1)
      (hσ : n.divisors.sum id + 1 = 2 * n) : a n = 1 := by
    rw [a_eq_card hn]
    have hc : choices n = {(0, ∅)} := by
      ext q
      rcases q with ⟨k, S⟩
      rw [mem_choices, mem_singleton]
      constructor
      · rintro ⟨hk, hS, hsum⟩
        have hzero : k = 0 ∧ S.sum id = 0 := by omega
        have he := empty_of_sum_le_one hS (by omega)
        simp [hzero.1, he]
      · intro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simp only [Nat.zero_lt_succ, empty_subset, sum_empty, zero_add, add_zero, true_and]
        exact hσ.symm
    rw [hc, card_singleton]

  have quasiperfect {n : ℕ} (hn : n ≠ 1)
      (hσ : n.divisors.sum id = 2 * n + 1) : a n = 1 := by
    rw [a_eq_card hn]
    have hc : choices n = {(1, ∅)} := by
      ext q
      rcases q with ⟨k, S⟩
      rw [mem_choices, mem_singleton]
      constructor
      · rintro ⟨hk, hS, hsum⟩
        have hsmall : S.sum id ≤ 1 := by omega
        have he := empty_of_sum_le_one hS hsmall
        have hk1 : k = 1 := by simp only [he, sum_empty] at hsum; omega
        simp [hk1, he]
      · intro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simp only [Nat.reduceLT, empty_subset, sum_empty, add_zero, true_and]
        omega
    rw [hc, card_singleton]

  have sum_divisors_two_pow (k : ℕ) :
      (2 ^ k).divisors.sum id + 1 = 2 * 2 ^ k := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      simp only [id_eq, pow_succ] at *
      omega

  have power_two (k : ℕ) : a (2 ^ k) = 1 := by
    by_cases hn : 2 ^ k = 1
    · simp [hn, a]
    · exact almost_perfect hn (sum_divisors_two_pow k)

  have no_partition_of_small_total {n : ℕ} (hn : n ≠ 1)
      (hσ : n.divisors.sum id + 1 < 2 * n) : a n = 0 := by
    rw [a_eq_card hn, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨k, S⟩ h
    rw [mem_choices] at h
    omega

  have two_of_distinct_choices {n k l : ℕ} {S T : Finset ℕ} (hn : n ≠ 1)
      (hS : (k, S) ∈ choices n) (hT : (l, T) ∈ choices n)
      (hne : (k, S) ≠ (l, T)) : 2 ≤ a n := by
    rw [a_eq_card hn]
    exact one_lt_card.mpr ⟨(k, S), hS, (l, T), hT, hne⟩

  let Covers (S : Finset ℕ) : Prop :=
    ∀ k, k ≤ S.sum id → ∃ T : Finset ℕ, T ⊆ S ∧ T.sum id = k

  have covers_insert {S : Finset ℕ} (hS : Covers S) {d : ℕ}
      (hd : d ∉ S) (hgap : d ≤ S.sum id + 1) : Covers (insert d S) := by
    intro k hk
    rw [sum_insert hd] at hk
    change k ≤ d + S.sum id at hk
    by_cases hsmall : k ≤ S.sum id
    · obtain ⟨T, hT, ht⟩ := hS k hsmall
      exact ⟨T, fun _ hx => mem_insert_of_mem (hT hx), ht⟩
    · have hdk : d ≤ k := by omega
      obtain ⟨T, hT, ht⟩ := hS (k - d) (by omega)
      have hdT : d ∉ T := fun h => hd (hT h)
      refine ⟨insert d T, insert_subset_insert d hT, ?_⟩
      rw [sum_insert hdT, ht]
      exact Nat.add_sub_of_le hdk

  have sum_image_mul (c : ℕ) (hc : 0 < c) (S : Finset ℕ) :
      (S.image (c * ·)).sum id = c * S.sum id := by
    rw [sum_image]
    · exact (mul_sum S id c).symm
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hc h

  have covers_union_scaled {A B : Finset ℕ} (hA : Covers A) (hB : Covers B)
      {c : ℕ} (hc : 0 < c) (hgap : c ≤ A.sum id + 1)
      (hdisj : Disjoint A (B.image (c * ·))) : Covers (A ∪ B.image (c * ·)) := by
    intro k hk
    rw [sum_union hdisj, sum_image_mul c hc] at hk
    change k ≤ A.sum id + c * B.sum id at hk
    have hqr : ∃ q r : ℕ, q ≤ B.sum id ∧ r ≤ A.sum id ∧ k = r + c * q := by
      by_cases hq : k / c ≤ B.sum id
      · refine ⟨k / c, k % c, hq, ?_, ?_⟩
        · have := Nat.mod_lt k hc
          omega
        · exact (Nat.mod_add_div k c).symm
      · have hle : c * B.sum id ≤ k := by
          have hmul := Nat.mul_le_mul_left c (le_of_lt (lt_of_not_ge hq))
          exact hmul.trans (Nat.mul_div_le k c)
        refine ⟨B.sum id, k - c * B.sum id, le_rfl, ?_, ?_⟩
        · omega
        · omega
    obtain ⟨q, r, hq, hr, hkr⟩ := hqr
    obtain ⟨U, hU, hu⟩ := hA r hr
    obtain ⟨V, hV, hv⟩ := hB q hq
    have hUV : Disjoint U (V.image (c * ·)) :=
      hdisj.mono hU (image_subset_image hV)
    refine ⟨U ∪ V.image (c * ·), union_subset_union hU (image_subset_image hV), ?_⟩
    rw [sum_union hUV, sum_image_mul c hc, hu, hv, hkr]

  have covers_two_power (k : ℕ) : Covers (2 ^ k).divisors := by
    induction k with
    | zero =>
      intro r hr
      simp only [pow_zero, Nat.divisors_one, sum_singleton, id_eq] at hr ⊢
      interval_cases r
      · exact ⟨∅, empty_subset _, by simp⟩
      · exact ⟨{1}, Subset.rfl, by simp⟩
    | succ k ih =>
      have hnot : 2 ^ (k + 1) ∉ (2 ^ k).divisors := by
        intro h
        have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ k) (Nat.mem_divisors.mp h).1
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have he : (2 ^ (k + 1)).divisors = insert (2 ^ (k + 1)) (2 ^ k).divisors := by
        rw [Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_two,
          range_add_one, map_insert]
        rfl
      rw [he]
      apply covers_insert ih hnot
      have hs := sum_divisors_two_pow k
      rw [pow_succ]
      omega

  have divisors_adjoin {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (_hcop : ¬ p ∣ M)
      (k : ℕ) :
      (M * p ^ (k + 1)).divisors = M.divisors ∪ ((M * p ^ k).divisors.image (p * ·)) := by
    have hp0 := hp.pos
    ext d
    rw [mem_union, mem_image]
    constructor
    · intro hd
      have hdiv := (Nat.mem_divisors.mp hd).1
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        right
        refine ⟨e, ?_, rfl⟩
        apply Nat.mem_divisors.mpr
        constructor
        · have heq : M * p ^ (k + 1) = p * (M * p ^ k) := by ring
          rw [heq] at hdiv
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
        · positivity
      · left
        apply Nat.mem_divisors.mpr
        exact ⟨(hp.coprime_pow_of_not_dvd hpd).dvd_of_dvd_mul_right hdiv, by omega⟩
    · rintro (hd | ⟨e, he, rfl⟩)
      · exact Nat.mem_divisors.mpr
          ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 _, by positivity⟩
      · apply Nat.mem_divisors.mpr
        constructor
        · have hdiv := Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp he).1
          convert hdiv using 1; ring
        · positivity

  have divisors_adjoin_disjoint {M p : ℕ} (hcop : ¬ p ∣ M) (k : ℕ) :
      Disjoint M.divisors ((M * p ^ k).divisors.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d hd hi
    obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    exact hcop (dvd_trans (dvd_mul_right p e) (Nat.mem_divisors.mp hd).1)

  have covers_prime_extension {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hcop : ¬ p ∣ M)
      (hC : Covers M.divisors) (hgap : p ≤ M.divisors.sum id + 1) (k : ℕ) :
      Covers (M * p ^ k).divisors := by
    induction k with
    | zero => simpa using hC
    | succ k ih =>
      rw [divisors_adjoin hM hp hcop k]
      exact covers_union_scaled hC ih hp.pos hgap (divisors_adjoin_disjoint hcop k)

  let encode (n e : ℕ) (F : Finset ℕ) : ℕ × Finset ℕ :=
    ((if 1 ∈ F then 1 else 0) + e, (F.erase 1).erase n)

  have encode_sum {n e : ℕ} {F : Finset ℕ} (hn : n ≠ 1) (hnF : n ∈ F) :
      (encode n e F).1 + n + (encode n e F).2.sum id = F.sum id + e := by
    have hnE : n ∈ F.erase 1 := mem_erase.mpr ⟨hn, hnF⟩
    have hsumN := add_sum_erase (F.erase 1) id hnE
    change n + ((F.erase 1).erase n).sum id = (F.erase 1).sum id at hsumN
    by_cases h1 : 1 ∈ F
    · have hsum1 := add_sum_erase F id h1
      change 1 + (F.erase 1).sum id = F.sum id at hsum1
      simp only [encode, h1, ↓reduceIte]
      change (1 + e) + n + ((F.erase 1).erase n).sum id = F.sum id + e
      omega
    · have he := erase_eq_of_notMem h1
      simp only [encode, h1, ↓reduceIte, zero_add]
      change e + n + ((F.erase 1).erase n).sum id = F.sum id + e
      rw [he] at hsumN
      rw [he]
      omega

  have encode_mem {n e : ℕ} {F : Finset ℕ} (hn : n ≠ 1) (he : e ≤ 1)
      (hF : F ⊆ n.divisors) (hnF : n ∈ F)
      (hs : 2 * (F.sum id + e) = n.divisors.sum id + 1) : encode n e F ∈ choices n := by
    rw [mem_choices]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> omega
    · exact erase_subset_erase n (erase_subset_erase 1 hF)
    · rw [encode_sum hn hnF]
      exact hs

  have balanced_containing {B K : Finset ℕ} (hK : K ⊆ B)
      (hs : 2 * K.sum id = B.sum id) {n : ℕ} (hn : n ∈ B) :
      ∃ L : Finset ℕ, L ⊆ B ∧ n ∈ L ∧ 2 * L.sum id = B.sum id := by
    by_cases hnK : n ∈ K
    · exact ⟨K, hK, hnK, hs⟩
    · refine ⟨B \ K, sdiff_subset, mem_sdiff.mpr ⟨hn, hnK⟩, ?_⟩
      have ht := sum_sdiff (f := id) hK
      change (B \ K).sum id + K.sum id = B.sum id at ht
      omega

  have two_of_blocks {n u : ℕ} {A B T K : Finset ℕ}
      (hn : n ≠ 1) (hAB : Disjoint A B) (hdiv : n.divisors = A ∪ B)
      (hT : T ⊆ A) (hsT : 2 * T.sum id = A.sum id + 1)
      (hK : K ⊆ B) (hnK : n ∈ K) (hsK : 2 * K.sum id = B.sum id)
      (hu : u ∈ A) (hu1 : u ≠ 1) : 2 ≤ a n := by
    have hnB := hK hnK
    have hnA : n ∉ A := fun h => disjoint_left.mp hAB h hnB
    have hun : u ≠ n := fun h => hnA (h ▸ hu)
    have huB : u ∉ B := fun h => disjoint_left.mp hAB hu h
    have huK : u ∉ K := fun h => huB (hK h)
    have hd1 : Disjoint T K := hAB.mono hT hK
    have hd2 : Disjoint (A \ T) K := hAB.mono sdiff_subset hK
    have hsum : n.divisors.sum id = A.sum id + B.sum id := by
      rw [hdiv, sum_union hAB]
    have hsum1 : (T ∪ K).sum id = T.sum id + K.sum id := by rw [sum_union hd1]
    have hsum2 : ((A \ T) ∪ K).sum id = (A \ T).sum id + K.sum id := by
      rw [sum_union hd2]
    have hdiff := sum_sdiff (f := id) hT
    change (A \ T).sum id + T.sum id = A.sum id at hdiff
    have hm1 : encode n 0 (T ∪ K) ∈ choices n := by
      refine encode_mem hn (by omega) ?_ (mem_union_right T hnK) ?_
      · rw [hdiv]
        exact union_subset_union hT hK
      · omega
    have hm2 : encode n 1 ((A \ T) ∪ K) ∈ choices n := by
      refine encode_mem hn (by omega) ?_ (mem_union_right _ hnK) ?_
      · rw [hdiv]
        exact union_subset_union sdiff_subset hK
      · omega
    apply two_of_distinct_choices hn hm1 hm2
    intro heq
    have he := congrArg Prod.snd heq
    have heMem := Finset.ext_iff.mp he u
    simp only [mem_erase, true_and,
      mem_union, huK, or_false, mem_sdiff, hu] at heMem
    tauto

  have half_odd_of_covers {A : Finset ℕ} (hA : Covers A) (ho : Odd (A.sum id)) :
      ∃ T : Finset ℕ, T ⊆ A ∧ 2 * T.sum id = A.sum id + 1 := by
    obtain ⟨r, hr⟩ := ho
    obtain ⟨T, hT, hsT⟩ := hA (r + 1) (by omega)
    exact ⟨T, hT, by omega⟩

  have half_even_of_covers {A : Finset ℕ} (hA : Covers A) (he : Even (A.sum id)) :
      ∃ T : Finset ℕ, T ⊆ A ∧ 2 * T.sum id = A.sum id := by
    obtain ⟨r, hr⟩ := he
    obtain ⟨T, hT, hsT⟩ := hA r (by omega)
    exact ⟨T, hT, by omega⟩

  have sum_prime_extension {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hcop : ¬ p ∣ M)
      (k : ℕ) : (M * p ^ k).divisors.sum id = M.divisors.sum id * ∑ j ∈ range (k + 1), p ^ j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hg : (∑ j ∈ range (k + 2), p ^ j) = 1 + p * ∑ j ∈ range (k + 1), p ^ j := by
        rw [sum_range_succ']
        simp only [pow_zero, pow_succ]
        rw [← sum_mul]
        ring
      rw [divisors_adjoin hM hp hcop k, sum_union (divisors_adjoin_disjoint hcop k),
        sum_image_mul p hp.pos, ih]
      rw [hg]
      ring

  have even_sum_odd_extension {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hcop : ¬ p ∣ M)
      (ho : Odd p) (k : ℕ) : Even ((M * p ^ (2 * k + 1)).divisors.sum id) := by
    rw [sum_prime_extension hM hp hcop]
    apply Even.mul_left
    rw [Nat.even_iff, sum_nat_mod]
    simp [Nat.pow_mod, Nat.odd_iff.mp ho, Nat.add_mod]

  have two_of_even_prime_extension {M p : ℕ} (hM : 2 ≤ M) (hp : p.Prime)
      (hcop : ¬ p ∣ M) (ho : Odd p) (hC : Covers M.divisors)
      (hσ : Odd (M.divisors.sum id)) (hgap : p ≤ M.divisors.sum id + 1) (k : ℕ) :
      2 ≤ a (M * p ^ (2 * k + 2)) := by
    have hM0 : 0 < M := by omega
    have hp0 := hp.pos
    have hpow : 1 < p ^ (2 * k + 2) := Nat.one_lt_pow (by omega) hp.one_lt
    have hnM : M < M * p ^ (2 * k + 2) := by nlinarith
    have hn1 : M * p ^ (2 * k + 2) ≠ 1 := by omega
    have he : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    obtain ⟨T, hT, hsT⟩ := half_odd_of_covers hC hσ
    have hCprev := covers_prime_extension hM0 hp hcop hC hgap (2 * k + 1)
    obtain ⟨U, hU, hsU⟩ := half_even_of_covers hCprev (even_sum_odd_extension hM0 hp hcop ho k)
    let B := (M * p ^ (2 * k + 1)).divisors.image (p * ·)
    let K := U.image (p * ·)
    have hKB : K ⊆ B := image_subset_image hU
    have hsumK : 2 * K.sum id = B.sum id := by
      dsimp [K, B]
      rw [sum_image_mul p hp.pos, sum_image_mul p hp.pos]
      nlinarith
    have hnB : M * p ^ (2 * k + 2) ∈ B := by
      apply mem_image.mpr
      refine ⟨M * p ^ (2 * k + 1), Nat.mem_divisors_self _ (by positivity), ?_⟩
      rw [he, pow_succ]
      ring
    obtain ⟨L, hL, hnL, hsL⟩ := balanced_containing hKB hsumK hnB
    apply two_of_blocks hn1 (divisors_adjoin_disjoint hcop (2 * k + 1))
      (by simpa only [he] using divisors_adjoin hM0 hp hcop (2 * k + 1))
      hT hsT hL hnL hsL (Nat.mem_divisors_self M (by omega)) (by omega)

  have two_of_one_odd_prime {a₀ p : ℕ} (ha : 1 ≤ a₀) (hp : p.Prime) (hp2 : p ≠ 2)
      (hgap : p ≤ 2 ^ (a₀ + 1)) (k : ℕ) :
      2 ≤ a (2 ^ a₀ * p ^ (2 * k + 2)) := by
    have hM : 2 ≤ 2 ^ a₀ := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a₀ := Nat.pow_le_pow_right (by decide) ha
    have hcop : ¬ p ∣ 2 ^ a₀ := by
      intro h
      have := hp.dvd_of_dvd_pow h
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)
    have hs := sum_divisors_two_pow a₀
    have hodd : Odd ((2 ^ a₀).divisors.sum id) := by
      rw [Nat.odd_iff]
      omega
    apply two_of_even_prime_extension hM hp hcop (hp.odd_of_ne_two hp2)
      (covers_two_power a₀) hodd ?_ k
    rw [pow_succ] at hgap
    omega

  have zero_of_even_sigma {n : ℕ} (hn : n ≠ 1) (hs : Even (n.divisors.sum id)) : a n = 0 := by
    rw [a_eq_card hn, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨k, S⟩ h
    rw [mem_choices] at h
    obtain ⟨r, hr⟩ := hs
    omega

  have two_power_coprime {a₀ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 ^ a₀ := by
    intro h
    have := hp.dvd_of_dvd_pow h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)

  have deficient_of_large_prime {a₀ p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hlarge : 2 * 2 ^ a₀ < p) (b : ℕ) :
      (2 ^ a₀ * p ^ (b + 1)).divisors.sum id + 1 < 2 * (2 ^ a₀ * p ^ (b + 1)) := by
    have hM : 0 < 2 ^ a₀ := by positivity
    have hcop := two_power_coprime (a₀ := a₀) hp hp2
    have hs := sum_divisors_two_pow a₀
    have hrec (k : ℕ) : (2 ^ a₀ * p ^ (k + 1)).divisors.sum id =
        (2 ^ a₀).divisors.sum id + p * (2 ^ a₀ * p ^ k).divisors.sum id := by
      rw [divisors_adjoin hM hp hcop k, sum_union (divisors_adjoin_disjoint hcop k),
        sum_image_mul p hp.pos]
    have hall (k : ℕ) : (2 ^ a₀ * p ^ k).divisors.sum id + 1 ≤ 2 * (2 ^ a₀ * p ^ k) := by
      induction k with
      | zero => simpa using hs.le
      | succ k ih =>
        have hr := hrec k
        have hmul := Nat.mul_le_mul_left p ih
        rw [hr, pow_succ]
        nlinarith
    have hr := hrec b
    have hmul := Nat.mul_le_mul_left p (hall b)
    rw [hr, pow_succ]
    nlinarith

  have one_odd_prime_iff {a₀ p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
      a (2 ^ a₀ * p ^ b) = 1 ↔ b = 0 := by
    constructor
    · intro h
      by_contra hb
      have hb0 : 0 < b := Nat.pos_of_ne_zero hb
      have hp0 := hp.pos
      have hM : 0 < 2 ^ a₀ := by positivity
      have hpow : 1 < p ^ b := Nat.one_lt_pow hb hp.one_lt
      have hn : 2 ^ a₀ * p ^ b ≠ 1 := by nlinarith
      have hcop := two_power_coprime (a₀ := a₀) hp hp2
      rcases Nat.even_or_odd b with he | ho
      · obtain ⟨k, hk⟩ := he
        have hk0 : 0 < k := by omega
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
        have hbform : b = 2 * l + 2 := by omega
        by_cases hg : p ≤ 2 ^ (a₀ + 1)
        · have ha : 1 ≤ a₀ := by
            by_contra hapos
            have ha0 : a₀ = 0 := by omega
            simp only [ha0, zero_add, pow_one] at hg
            have := hp.two_le
            omega
          have htwo := two_of_one_odd_prime ha hp hp2 hg l
          rw [← hbform, h] at htwo
          omega
        · have hl : 2 * 2 ^ a₀ < p := by
            rw [pow_succ] at hg
            omega
          have hd := deficient_of_large_prime hp hp2 hl (b - 1)
          rw [Nat.sub_add_cancel hb0] at hd
          have hz := no_partition_of_small_total hn hd
          omega
      · obtain ⟨k, hk⟩ := ho
        have hbform : b = 2 * k + 1 := by omega
        have hs := even_sum_odd_extension hM hp hcop (hp.odd_of_ne_two hp2) k
        rw [← hbform] at hs
        have hz := zero_of_even_sigma hn hs
        omega
    · rintro rfl
      simpa using power_two a₀

  have one_odd_prime_conjecture {a₀ p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
      a (2 ^ a₀ * p ^ b) = 1 ↔ ∃ k : ℕ, 2 ^ a₀ * p ^ b = 2 ^ k := by
    rw [one_odd_prime_iff hp hp2]
    constructor
    · rintro rfl
      exact ⟨a₀, by simp⟩
    · rintro ⟨k, hk⟩
      by_contra hb
      have hpb : p ∣ p ^ b := dvd_pow_self p (Nat.ne_of_gt (Nat.pos_of_ne_zero hb))
      have hpn := dvd_mul_of_dvd_right hpb (2 ^ a₀)
      rw [hk] at hpn
      exact two_power_coprime hp hp2 hpn

  exact one_odd_prime_conjecture hp hp2

/-- Odd integers outside the proved one-odd-prime family. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    (∀ a₀ p b : ℕ, p.Prime → p ≠ 2 → n ≠ 2 ^ a₀ * p ^ b) →
    OMA.S_oeis_a379505.a n ≠ 1

/-- Even integers outside the proved one-odd-prime family. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    (∀ a₀ p b : ℕ, p.Prime → p ≠ 2 → n ≠ 2 ^ a₀ * p ^ b) →
    OMA.S_oeis_a379505.a n ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379505.main := by
  intro hodd heven n hn
  by_cases hf : ∃ a₀ p b : ℕ, p.Prime ∧ p ≠ 2 ∧ n = 2 ^ a₀ * p ^ b
  · obtain ⟨a₀, p, b, hp, hp2, rfl⟩ := hf
    exact one_odd_prime_classification hp hp2
  · have houtside : ∀ a₀ p b : ℕ, p.Prime → p ≠ 2 → n ≠ 2 ^ a₀ * p ^ b := by
      intro a₀ p b hp hp2 heq
      exact hf ⟨a₀, p, b, hp, hp2, heq⟩
    have hne : a n ≠ 1 := by
      rcases Nat.even_or_odd n with he | ho
      · exact heven n hn he houtside
      · exact hodd n hn ho houtside
    constructor
    · intro h
      exact (hne h).elim
    · rintro ⟨k, hk⟩
      exact (houtside k 3 0 (by decide) (by decide) (by simpa using hk)).elim

end OMA.R_oeis_a379505_R1
