import OMAReductions.R_oeis_a250405_R1

open OMA.S_oeis_a250405

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_17 : Nat.Prime 17 := by norm_num
private lemma prime_257 : Nat.Prime 257 := by norm_num
private lemma prime_65537 : Nat.Prime 65537 := by norm_num

private lemma divisors_mul_prime {n p : ℕ} (hp : p.Prime) (hcop : n.Coprime p) :
    (n * p).divisors = n.divisors ∪ n.divisors.image (· * p) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero, not_or]
  constructor
  · rintro ⟨hdvd, hn0, _⟩
    by_cases hp_dvd : p ∣ d
    · right
      obtain ⟨a, rfl⟩ := hp_dvd
      refine ⟨a, ⟨?_, hn0⟩, mul_comm a p⟩
      have hpa : p * a ∣ n * p := hdvd
      rw [mul_comm n p] at hpa
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpa
    · left
      have hcop_dp : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hp_dvd
      exact ⟨(hcop_dp.symm.dvd_of_dvd_mul_right hdvd), hn0⟩
  · rintro (⟨hd, hn0⟩ | ⟨a, ⟨ha, hn0⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_left hd p, hn0, hp.ne_zero⟩
    · exact ⟨mul_dvd_mul ha (dvd_refl p), hn0, hp.ne_zero⟩

private lemma finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]
  rfl

private lemma totient_step {n p k : ℕ} (hp : p.Prime) (hcop : n.Coprime p)
    (hp_eq : p = 2 ^ k + 1)
    (hn : (Nat.divisors n).val.map Nat.totient = ((Finset.range k).image (2 ^ ·)).val) :
    (Nat.divisors (n * p)).val.map Nat.totient = ((Finset.range (2 * k)).image (2 ^ ·)).val := by
  have hdisj : Disjoint n.divisors (n.divisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_image] at hd2
    obtain ⟨a, _, rfl⟩ := hd2
    have hpdvd : p ∣ n := dvd_trans (dvd_mul_left p a) (Nat.mem_divisors.mp hd1).1
    have h1 : p ∣ Nat.gcd n p := Nat.dvd_gcd hpdvd (dvd_refl p)
    rw [hcop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  have hdiv : (n * p).divisors = n.divisors ∪ n.divisors.image (· * p) := divisors_mul_prime hp hcop
  have hinj : Function.Injective (· * p) := fun a b h => mul_right_cancel₀ hp.ne_zero h
  have hmap_img : (n.divisors.image (· * p)).val.map Nat.totient =
      ((n.divisors.val.map Nat.totient).map (· * 2 ^ k)) := by
    rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun d hd => ?_
    have hd_mem : d ∈ n.divisors := hd
    have hdcop : d.Coprime p := Nat.Coprime.coprime_dvd_left (Nat.mem_divisors.mp hd_mem).1 hcop
    dsimp only [Function.comp_apply]
    rw [Nat.totient_mul hdcop, Nat.totient_prime hp, hp_eq, Nat.add_sub_cancel]
  rw [hdiv, finset_union_val_of_disjoint hdisj, Multiset.map_add, hmap_img, hn]
  have hpow_inj : Function.Injective (fun j : ℕ => 2 ^ j) := Nat.pow_right_injective (by omega)
  have hdisj2 : Disjoint ((Finset.range k).image (2 ^ ·)) (((Finset.range k).image (2 ^ ·)).image (· * 2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨i, hi, rfl⟩ := hx1
    obtain ⟨y, hy, hyx⟩ := hx2
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hi hj
    rw [← pow_add] at hyx
    have := hpow_inj hyx
    omega
  have hmul_inj : Function.Injective (· * 2 ^ k) := fun a b h =>
    mul_right_cancel₀ (pow_ne_zero k (by omega)) h
  have hset_eq : (Finset.range (2 * k)).image (2 ^ ·) =
      (Finset.range k).image (2 ^ ·) ∪ ((Finset.range k).image (2 ^ ·)).image (· * 2 ^ k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, rfl⟩
      · right
        refine ⟨2 ^ (i - k), ⟨i - k, by omega, rfl⟩, ?_⟩
        rw [← pow_add, show i - k + k = i by omega]
    · rintro (⟨i, hi, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j + k, by omega, by rw [pow_add]⟩
  rw [hset_eq, finset_union_val_of_disjoint hdisj2, Finset.image_val_of_injOn hmul_inj.injOn]

theorem OMA.solution : OMA.R_oeis_a250405_R1.H1 := by
  refine ⟨by omega, ?_⟩
  have h1 : (Nat.divisors 1).val.map Nat.totient = ((Finset.range 1).image (2 ^ ·)).val := by
    decide
  have h3 : (Nat.divisors 3).val.map Nat.totient = ((Finset.range 2).image (2 ^ ·)).val := by
    simpa using totient_step (n := 1) (p := 3) (k := 1) prime_3 (by norm_num) rfl h1
  have h15 : (Nat.divisors 15).val.map Nat.totient = ((Finset.range 4).image (2 ^ ·)).val := by
    simpa using totient_step (n := 3) (p := 5) (k := 2) prime_5 (by norm_num) rfl h3
  have h255 : (Nat.divisors 255).val.map Nat.totient = ((Finset.range 8).image (2 ^ ·)).val := by
    simpa using totient_step (n := 15) (p := 17) (k := 4) prime_17 (by norm_num) rfl h15
  have h65535 : (Nat.divisors 65535).val.map Nat.totient = ((Finset.range 16).image (2 ^ ·)).val := by
    simpa using totient_step (n := 255) (p := 257) (k := 8) prime_257 (by norm_num) rfl h255
  have hbig : (Nat.divisors 4294967295).val.map Nat.totient = ((Finset.range 32).image (2 ^ ·)).val := by
    simpa using totient_step (n := 65535) (p := 65537) (k := 16) prime_65537 (by norm_num) rfl h65535
  have hset : (Finset.range 32).image (2 ^ ·) = Nat.properDivisors (4294967295 + 1) := by
    have hpow : (4294967295 + 1 : ℕ) = 2 ^ 32 := by norm_num
    rw [hpow]
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.pow_dvd_pow 2 (by omega), Nat.pow_lt_pow_right (by omega) hk⟩
    · rintro ⟨hdvd, hlt⟩
      rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
      obtain ⟨k, hkle, rfl⟩ := hdvd
      have hk : k < 32 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      exact ⟨k, hk, rfl⟩
  rw [hbig, hset]
