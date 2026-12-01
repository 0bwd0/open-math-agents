import OMAStatements.S_mo_304378

namespace OMA.P_mo_304378

open OMA.S_mo_304378

private lemma im_primeExponentialSum (X : ℝ) :
    (primeExponentialSum X).im =
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.sin (2 * Real.pi * X / (p : ℝ)) := by
  unfold primeExponentialSum
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.exp_ofReal_mul_I_im]

private lemma sqfree_decomp (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset ℕ, S ⊆ Nat.primesLE n ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ n = (∏ p ∈ S, p) * a ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨∅, Finset.empty_subset _, 1, le_rfl, le_rfl, by simp⟩
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_le : p ≤ n := Nat.minFac_le (by omega)
      have hp2 : 2 ≤ p := hp.two_le
      by_cases hp2_dvd : p ^ 2 ∣ n
      · set n' := n / p ^ 2
        have hn'_lt : n' < n := Nat.div_lt_self (by omega) (by nlinarith)
        have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd (by omega) hp2_dvd) (by positivity)
        obtain ⟨S, hS, a, ha1, ha_le, hn'⟩ := ih n' hn'_lt hn'_pos
        refine ⟨S, hS.trans (Nat.primesLE_mono (by omega)), a * p, by nlinarith, ?_, ?_⟩
        · calc
            a * p ≤ n' * p := Nat.mul_le_mul_right p ha_le
            _ ≤ n' * p ^ 2 := Nat.mul_le_mul_left n' (by nlinarith)
            _ = n := Nat.div_mul_cancel hp2_dvd
        · calc
            n = n' * p ^ 2 := (Nat.div_mul_cancel hp2_dvd).symm
            _ = ((∏ q ∈ S, q) * a ^ 2) * p ^ 2 := by rw [hn']
            _ = (∏ q ∈ S, q) * (a * p) ^ 2 := by ring
      · set n' := n / p
        have hn'_lt : n' < n := Nat.div_lt_self (by omega) (by omega)
        have hn'_pos : 1 ≤ n' := Nat.div_pos hp_le (by omega)
        obtain ⟨S, hS, a, ha1, ha_le, hn'⟩ := ih n' hn'_lt hn'_pos
        have hp_not_dvd : ¬ p ∣ n' := by
          intro hdvd
          apply hp2_dvd
          rcases hdvd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hmul : n = p * n' := (Nat.mul_div_cancel' hp_dvd).symm
          rw [hmul, hk]
          ring
        have hp_not_mem : p ∉ S := by
          intro hmem
          apply hp_not_dvd
          have hprod : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hmem
          rw [hn']
          exact dvd_mul_of_dvd_left hprod (a ^ 2)
        refine ⟨insert p S, ?_, a, ha1, ha_le.trans (by omega), ?_⟩
        · intro q hq
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hqS
          · exact Nat.mem_primesLE.mpr ⟨hp_le, hp⟩
          · exact Nat.primesLE_mono (by omega : n' ≤ n) (hS hqS)
        · rw [Finset.prod_insert hp_not_mem]
          calc
            n = p * n' := (Nat.mul_div_cancel' hp_dvd).symm
            _ = p * ((∏ q ∈ S, q) * a ^ 2) := by rw [hn']
            _ = (p * ∏ q ∈ S, q) * a ^ 2 := by ring

private lemma inv_sq_le_sub (a : ℕ) (ha : 2 ≤ a) :
    (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have ha_sub_pos : 0 < (a : ℝ) - 1 := by linarith
  rw [ha1, div_sub_div _ _ (by linarith) (by linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_inv_sq_le (p N : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) :
    ∑ m ∈ Finset.Icc p N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1 : ∑ m ∈ Finset.Icc p N, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Icc p N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
    Finset.sum_le_sum fun m hm => inv_sq_le_sub m (by rw [Finset.mem_Icc] at hm; omega)
  have htele_eq : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      ∑ m ∈ Finset.Icc a b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
        have hb_sub : ((b + 1 - 1 : ℕ) : ℝ) = (b : ℝ) := by simp
        rw [hb_sub]
        ring
  rw [htele_eq p N hp hpN] at h1
  have hp1 : 1 / ((p - 1 : ℕ) : ℝ) ≤ 2 / (p : ℝ) := by
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hp1_eq, div_le_div_iff₀ (by linarith) hp_pos]
    nlinarith
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK)) with rfl | hK2
    · norm_num
    · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      have h2 := sum_inv_sq_le 2 K le_rfl hK2
      norm_num [one_div] at h2 ⊢
      linarith

private lemma harmonic_pow_two_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ m < 2 ^ (m + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ m := by positivity
      omega
    have hsub : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m))
        (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsub, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤
        ∑ n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n))
          (by exact_mod_cast hn.2)
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
      have hcard : (2 ^ (m + 1) + 1 - (2 ^ m + 1) : ℕ) = 2 ^ m := by
        have hle : 2 ^ m ≤ 2 ^ (m + 1) := hpow.le
        rw [pow_succ]; omega
      rw [hcard] at hsum
      have heq : ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      linarith
    push_cast
    linarith

private lemma primes_sum_large (M : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ M < ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (4 * Real.exp M)
  let m := max 1 m_raw
  let K := 2 ^ m
  have hm1 : 1 ≤ m := le_max_left _ _
  have hK2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  let P := Nat.primesLE K
  let T := P.powerset ×ˢ Finset.Icc 1 K
  let g : Finset ℕ × ℕ → ℕ := fun sa => (∏ p ∈ sa.1, p) * sa.2 ^ 2
  have hex : ∀ n : ℕ, n ∈ Finset.Icc 1 K → ∃ sa ∈ T, g sa = n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨S, hS, a, ha1, ha_le, hn_eq⟩ := sqfree_decomp n hn.1
    refine ⟨(S, a), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_Icc.mpr ⟨ha1, ha_le.trans hn.2⟩⟩,
      hn_eq.symm⟩
    exact hS.trans (Nat.primesLE_mono hn.2)
  let choose_sa : ℕ → Finset ℕ × ℕ := fun n =>
    if hn : n ∈ Finset.Icc 1 K then Classical.choose (hex n hn) else (∅, 0)
  have hchoose_mem : ∀ n ∈ Finset.Icc 1 K, choose_sa n ∈ T := by
    intro n hn
    dsimp [choose_sa]
    rw [dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).1
  have hchoose_g : ∀ n ∈ Finset.Icc 1 K, g (choose_sa n) = n := by
    intro n hn
    dsimp [choose_sa]
    rw [dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).2
  have hinj : Set.InjOn choose_sa (Finset.Icc 1 K) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [← hchoose_g n₁ hn₁, ← hchoose_g n₂ hn₂, heq]
  have hharm_le : ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) ≤
      ∑ sa ∈ T, (1 : ℝ) / (g sa : ℝ) := by
    have hmap := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun sa => (1 : ℝ) / (g sa : ℝ))
      (s := (Finset.Icc 1 K).image choose_sa) (t := T)
      (fun sa hsa => by
        rw [Finset.mem_image] at hsa
        obtain ⟨n, hn, rfl⟩ := hsa
        exact hchoose_mem n hn)
      (fun _ _ _ => by positivity)
    rw [Finset.sum_image hinj] at hmap
    have hcongr : ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (g (choose_sa n) : ℝ) =
        ∑ n ∈ Finset.Icc 1 K, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hchoose_g n hn]
    linarith
  have hT_eq : ∑ sa ∈ T, (1 : ℝ) / (g sa : ℝ) =
      (∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ)) *
        ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [g]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    simp only [one_div, mul_inv, Finset.prod_inv_distrib]
  rw [← Finset.prod_one_add] at hT_eq
  have hprod_le : ∏ p ∈ P, (1 + (1 : ℝ) / (p : ℝ)) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hsq_le : ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 2 := sum_inv_sq_le_two K
  have hharm_ge : 1 + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (n : ℝ) :=
    harmonic_pow_two_ge m
  have hm_ge : (m_raw : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 m_raw
  have hexp_lt : 2 * Real.exp M < 2 * Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
    have h1 : 2 * Real.exp M < 1 + (m : ℝ) / 2 := by linarith
    have h2 : ∑ sa ∈ T, (1 : ℝ) / (g sa : ℝ) ≤
        Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * 2 := by
      rw [hT_eq]
      exact mul_le_mul hprod_le hsq_le (Finset.sum_nonneg fun _ _ => by positivity)
        (Real.exp_nonneg _)
    linarith
  have hexp_lt' : Real.exp M < Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by linarith
  exact ⟨K, hK2, Real.exp_lt_exp.mp hexp_lt'⟩

private lemma sin_pair_sum (p k : ℕ) (hp : Odd p) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range p,
      Real.sin (2 * Real.pi * ((k * p + r : ℕ) : ℝ) / (p : ℝ)) / ((k * p + r : ℕ) : ℝ) ^ 2 =
    ∑ r ∈ Finset.Icc 1 (p / 2),
      Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) *
        (1 / ((k * p + r : ℕ) : ℝ) ^ 2 - 1 / ((k * p + (p - r) : ℕ) : ℝ) ^ 2) := by
  obtain ⟨s, rfl⟩ := hp
  have hs_div : (2 * s + 1) / 2 = s := by omega
  rw [hs_div]
  have hp_pos : 0 < 2 * s + 1 := by omega
  have hp_ne : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrange : Finset.range (2 * s + 1) =
      insert 0 (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun r => (2 * s + 1) - r)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · intro hx
      rcases eq_or_ne x 0 with rfl | hx0
      · left; rfl
      · right
        by_cases hxs : x ≤ s
        · left; exact ⟨by omega, hxs⟩
        · right; refine ⟨2 * s + 1 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨hx1, hx2⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
  have hdisj0 : 0 ∉ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun r => (2 * s + 1) - r) := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rintro (⟨h1, _⟩ | ⟨r, ⟨_, hr2⟩, heq⟩) <;> omega
  have hdisj1 : Disjoint (Finset.Icc 1 s) ((Finset.Icc 1 s).image (fun r => (2 * s + 1) - r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨r, ⟨_, hr2⟩, rfl⟩
    omega
  have hinj : Set.InjOn (fun r => (2 * s + 1) - r) (Finset.Icc 1 s) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    dsimp only at heq
    omega
  rw [hrange, Finset.sum_insert hdisj0, Finset.sum_union hdisj1, Finset.sum_image hinj]
  have hz : Real.sin (2 * Real.pi * ((k * (2 * s + 1) + 0 : ℕ) : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) /
      ((k * (2 * s + 1) + 0 : ℕ) : ℝ) ^ 2 = 0 := by
    have heq : 2 * Real.pi * ((k * (2 * s + 1) + 0 : ℕ) : ℝ) / ((2 * s + 1 : ℕ) : ℝ) =
        0 + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_zero, zero_div]
  rw [hz, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hsin1 : Real.sin (2 * Real.pi * ((k * (2 * s + 1) + r : ℕ) : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) =
      Real.sin (2 * Real.pi * (r : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) := by
    have heq : 2 * Real.pi * ((k * (2 * s + 1) + r : ℕ) : ℝ) / ((2 * s + 1 : ℕ) : ℝ) =
        2 * Real.pi * (r : ℝ) / ((2 * s + 1 : ℕ) : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    rw [heq, Real.sin_add_nat_mul_two_pi]
  have hsin2 : Real.sin (2 * Real.pi * ((k * (2 * s + 1) + (2 * s + 1 - r) : ℕ) : ℝ) /
      ((2 * s + 1 : ℕ) : ℝ)) =
      -Real.sin (2 * Real.pi * (r : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) := by
    have hsub : ((2 * s + 1 - r : ℕ) : ℝ) = ((2 * s + 1 : ℕ) : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ 2 * s + 1)]
    have heq : 2 * Real.pi * ((k * (2 * s + 1) + (2 * s + 1 - r) : ℕ) : ℝ) /
        ((2 * s + 1 : ℕ) : ℝ) =
        -(2 * Real.pi * (r : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast [hsub]
      field_simp
      ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  rw [hsin1, hsin2]
  ring

private lemma sin_block_nonneg (p k : ℕ) (hp : Odd p) (hk : 1 ≤ k) :
    0 ≤ ∑ r ∈ Finset.range p,
      Real.sin (2 * Real.pi * ((k * p + r : ℕ) : ℝ) / (p : ℝ)) / ((k * p + r : ℕ) : ℝ) ^ 2 := by
  rw [sin_pair_sum p k hp hk]
  refine Finset.sum_nonneg fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hp_pos : 0 < p := by
    obtain ⟨s, rfl⟩ := hp; omega
  have hsin : 0 ≤ Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have h2r : 2 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ p)
    nlinarith [Real.pi_pos]
  have hdiff : 0 ≤ 1 / ((k * p + r : ℕ) : ℝ) ^ 2 - 1 / ((k * p + (p - r) : ℕ) : ℝ) ^ 2 := by
    rw [sub_nonneg]
    have hlt : k * p + r ≤ k * p + (p - r) := by omega
    have hpos : (0 : ℝ) < ((k * p + r : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < k * p + r)
    gcongr
  exact mul_nonneg hsin hdiff

private lemma sin_block_one_ge (p : ℕ) (hp : Odd p) (hp12 : 12 ≤ p) :
    (1 : ℝ) / 100 / (p : ℝ) ≤
      ∑ r ∈ Finset.range p,
        Real.sin (2 * Real.pi * ((1 * p + r : ℕ) : ℝ) / (p : ℝ)) / ((1 * p + r : ℕ) : ℝ) ^ 2 := by
  rw [sin_pair_sum p 1 hp le_rfl]
  let A := Finset.Icc ((p + 5) / 6) (p / 3)
  have hA_sub : A ⊆ Finset.Icc 1 (p / 2) := by
    intro r hr
    simp only [A, Finset.mem_Icc] at hr ⊢
    omega
  have hterm_nonneg : ∀ r ∈ Finset.Icc 1 (p / 2),
      0 ≤ Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) *
        (1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hp_pos : 0 < p := by omega
    have hsin : 0 ≤ Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have h2r : 2 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ p)
      nlinarith [Real.pi_pos]
    have hdiff : 0 ≤ 1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2 := by
      rw [sub_nonneg]
      have hlt : 1 * p + r ≤ 1 * p + (p - r) := by omega
      have hpos : (0 : ℝ) < ((1 * p + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 * p + r)
      gcongr
    exact mul_nonneg hsin hdiff
  have hsum_sub :
      ∑ r ∈ A, Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) *
        (1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2) ≤
      ∑ r ∈ Finset.Icc 1 (p / 2), Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) *
        (1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun r hr _ => hterm_nonneg r hr
  have hA_lb : ∀ r ∈ A,
      (4 : ℝ) / 25 / (p : ℝ) ^ 2 ≤
        Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) *
          (1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2) := by
    intro r hr
    simp only [A, Finset.mem_Icc] at hr
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h6r : (p : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast (by omega : p ≤ 6 * r)
    have h3r : 3 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 * r ≤ p)
    have hsin : (4 : ℝ) / 5 ≤ Real.sin (2 * Real.pi * (r : ℝ) / (p : ℝ)) := by
      have h45 : (4 : ℝ) / 5 ≤ √3 / 2 := by
        have hsq : (0 : ℝ) ≤ 3 := by norm_num
        have hr3 : 0 ≤ √3 := Real.sqrt_nonneg 3
        nlinarith [Real.sq_sqrt hsq]
      refine h45.trans ?_
      rw [← Real.sin_pi_div_three]
      by_cases hle : 2 * Real.pi * (r : ℝ) / (p : ℝ) ≤ Real.pi / 2
      · refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ ?_
        · constructor <;> linarith [Real.pi_pos]
        · constructor <;> [linarith [Real.pi_pos, show (0 : ℝ) ≤ 2 * Real.pi * (r : ℝ) / (p : ℝ) by positivity]; exact hle]
        · rw [le_div_iff₀ hp_pos]
          nlinarith [Real.pi_pos, h6r]
      · rw [← Real.sin_pi_sub (2 * Real.pi * (r : ℝ) / (p : ℝ))]
        have h2pi : 2 * Real.pi * (r : ℝ) / (p : ℝ) ≤ 2 * Real.pi / 3 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]
          nlinarith [Real.pi_pos, h3r]
        refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ ?_
        · constructor <;> linarith [Real.pi_pos]
        · constructor <;> linarith [Real.pi_pos, h2pi]
        · linarith [h2pi]
    have hsub_r : ((1 * p + (p - r) : ℕ) : ℝ) = 2 * (p : ℝ) - (r : ℝ) := by
      have hle : r ≤ p := by omega
      push_cast [Nat.cast_sub hle]
      ring
    have hadd_r : ((1 * p + r : ℕ) : ℝ) = (p : ℝ) + (r : ℝ) := by
      push_cast; ring
    have h1_le : (p : ℝ) + (r : ℝ) ≤ 4 * (p : ℝ) / 3 := by linarith
    have h2_ge : 5 * (p : ℝ) / 3 ≤ 2 * (p : ℝ) - (r : ℝ) := by linarith
    have hinv1 : 9 / (16 * (p : ℝ) ^ 2) ≤ 1 / ((1 * p + r : ℕ) : ℝ) ^ 2 := by
      rw [hadd_r, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hinv2 : 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2 ≤ 9 / (25 * (p : ℝ) ^ 2) := by
      have hpos2 : 0 < 2 * (p : ℝ) - (r : ℝ) := by linarith
      rw [hsub_r, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdiff : 1 / (5 * (p : ℝ) ^ 2) ≤
        1 / ((1 * p + r : ℕ) : ℝ) ^ 2 - 1 / ((1 * p + (p - r) : ℕ) : ℝ) ^ 2 := by
      have h9 : 9 / (16 * (p : ℝ) ^ 2) - 9 / (25 * (p : ℝ) ^ 2) = 81 / (400 * (p : ℝ) ^ 2) := by
        field_simp; ring
      have h81 : 1 / (5 * (p : ℝ) ^ 2) ≤ 81 / (400 * (p : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hp_pos]
      linarith
    have hmul := mul_le_mul hsin hdiff (by positivity) (by positivity)
    linarith [show (4 : ℝ) / 5 * (1 / (5 * (p : ℝ) ^ 2)) = 4 / 25 / (p : ℝ) ^ 2 by ring]
  have hsum_A := Finset.sum_le_sum hA_lb
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_A
  have hcard_A : (p : ℝ) ≤ 12 * (A.card : ℝ) := by
    have hcard_nat : p ≤ 12 * A.card := by
      dsimp [A]
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hcard_nat
  have hfin : (1 : ℝ) / 100 / (p : ℝ) ≤ (A.card : ℝ) * (4 / 25 / (p : ℝ) ^ 2) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h1 : (p : ℝ) / 12 ≤ (A.card : ℝ) := by linarith
    have h2 : ((p : ℝ) / 12) * (4 / 25 / (p : ℝ) ^ 2) ≤ (A.card : ℝ) * (4 / 25 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq : ((p : ℝ) / 12) * (4 / 25 / (p : ℝ) ^ 2) = 1 / 75 / (p : ℝ) := by
      field_simp; ring
    have h75 : (1 : ℝ) / 100 / (p : ℝ) ≤ 1 / 75 / (p : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hp_pos.le
    linarith
  linarith

private lemma tail_sum_sin_ge (N p : ℕ) (hp_mem : p ∈ Nat.primesLE N) :
    (1 : ℝ) / 100 / (p : ℝ) - (if p < 12 then 2 else 6 / (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc p N, Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
  rw [Nat.mem_primesLE] at hp_mem
  rcases hp_mem with ⟨hpN, hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hN2 : 2 ≤ N := hp2.trans hpN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  by_cases hp12 : p < 12
  · rw [if_pos hp12]
    have hterm : ∀ m ∈ Finset.Icc p N,
        -(1 / (m : ℝ) ^ 2) ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hs : -1 ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) :=
        (abs_le.mp (Real.abs_sin_le_one _)).1
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hs (by positivity)
    have hsum_lb := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib] at hsum_lb
    have hsq_le : ∑ m ∈ Finset.Icc p N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (p : ℝ) :=
      sum_inv_sq_le p N hp2 hpN
    have h2p : (2 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      exact_mod_cast hp2
    have h100 : (1 : ℝ) / 100 / (p : ℝ) ≤ 1 := by
      have : (1 : ℝ) / 100 / (p : ℝ) ≤ 2 / (p : ℝ) := by gcongr; norm_num
      linarith
    linarith
  · rw [if_neg hp12]
    have hp_ge12 : 12 ≤ p := by omega
    have hp_odd : Odd p := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    by_cases h2p : N < 2 * p
    · have hterm : ∀ m ∈ Finset.Icc p N,
          -(4 / (N : ℝ) ^ 2) ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hmN : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hs : -1 ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) :=
          (abs_le.mp (Real.abs_sin_le_one _)).1
        have h1 : -(1 / (m : ℝ) ^ 2) ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hs (by positivity)
        have h2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hsum_lb := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_neg] at hsum_lb
      have hcard_le : ((N + 1 - p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - p ≤ N)
      have hmul_le : ((N + 1 - p : ℕ) : ℝ) * (4 / (N : ℝ) ^ 2) ≤ 4 / (N : ℝ) := by
        calc
          ((N + 1 - p : ℕ) : ℝ) * (4 / (N : ℝ) ^ 2) ≤ (N : ℝ) * (4 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 4 / (N : ℝ) := by field_simp
      have h100p : (1 : ℝ) / 100 / (p : ℝ) ≤ 2 / (N : ℝ) := by
        have hNp : (N : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * p)
        rw [div_div, div_le_div_iff₀ (by positivity) hN_pos]
        nlinarith
      calc
        (1 : ℝ) / 100 / (p : ℝ) - 6 / (N : ℝ) ≤ 2 / (N : ℝ) - 6 / (N : ℝ) := by linarith [h100p]
        _ = -(4 / (N : ℝ)) := by ring
        _ ≤ -(((N + 1 - p : ℕ) : ℝ) * (4 / (N : ℝ) ^ 2)) := by linarith [hmul_le]
        _ ≤ ∑ m ∈ Finset.Icc p N, Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
          simpa only [Nat.card_Icc, mul_neg] using hsum_lb
    · have h2p_le : 2 * p ≤ N := by omega
      set q := (N + 1) / p
      have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hqp_le : q * p ≤ N + 1 := Nat.div_mul_le_self (N + 1) p
      have hIcc_eq : Finset.Icc p N =
          (Finset.Icc 1 (q - 1)).biUnion (fun k => (Finset.range p).image (fun r => k * p + r)) ∪
            Finset.Icc (q * p) N := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image]
        constructor
        · intro hm
          by_cases hmq : m < q * p
          · left
            refine ⟨m / p, ⟨?_, ?_⟩, m % p, Nat.mod_lt m (by omega), Nat.div_add_mod' m p⟩
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            · have hlt : m / p < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr hmq
              omega
          · right; exact ⟨by omega, hm.2⟩
        · rintro (⟨k, ⟨hk1, hkq⟩, r, hr, rfl⟩ | ⟨hm1, hm2⟩)
          · constructor
            · nlinarith
            · have : k * p + r < q * p := by
                have hk_le : k + 1 ≤ q := by omega
                nlinarith
              omega
          · exact ⟨by nlinarith, hm2⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 (q - 1)).biUnion (fun k => (Finset.range p).image (fun r => k * p + r)))
          (Finset.Icc (q * p) N) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hm1 hm2
        rcases hm1 with ⟨k, ⟨_, hkq⟩, r, hr, rfl⟩
        have : k * p + r < q * p := by
          have : k + 1 ≤ q := by omega
          nlinarith
        omega
      have hpw_disj : Set.PairwiseDisjoint ↑(Finset.Icc 1 (q - 1))
          (fun k => (Finset.range p).image (fun r => k * p + r)) := by
        intro k₁ _ k₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_image, Finset.mem_range] at hm1 hm2
        rcases hm1 with ⟨r₁, hr₁, rfl⟩
        rcases hm2 with ⟨r₂, hr₂, heq⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k₁ * p + r₁ < k₂ * p := by
            have : k₁ + 1 ≤ k₂ := hlt
            nlinarith
          omega
        · have : k₂ * p + r₂ < k₁ * p := by
            have : k₂ + 1 ≤ k₁ := hgt
            nlinarith
          omega
      rw [hIcc_eq, Finset.sum_union hdisj, Finset.sum_biUnion hpw_disj]
      have hsplit_q : Finset.Icc 1 (q - 1) = insert 1 (Finset.Icc 2 (q - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit_q, Finset.sum_insert (by simp)]
      have hblock_eq : ∀ k : ℕ,
          ∑ m ∈ (Finset.range p).image (fun r => k * p + r),
            Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 =
          ∑ r ∈ Finset.range p,
            Real.sin (2 * Real.pi * ((k * p + r : ℕ) : ℝ) / (p : ℝ)) / ((k * p + r : ℕ) : ℝ) ^ 2 := by
        intro k
        rw [Finset.sum_image]
        intro r₁ _ r₂ _ heq; exact Nat.add_left_cancel heq
      rw [hblock_eq 1]
      have h1_ge : (1 : ℝ) / 100 / (p : ℝ) ≤
          ∑ r ∈ Finset.range p,
            Real.sin (2 * Real.pi * ((1 * p + r : ℕ) : ℝ) / (p : ℝ)) / ((1 * p + r : ℕ) : ℝ) ^ 2 :=
        sin_block_one_ge p hp_odd hp_ge12
      have hrest_ge : 0 ≤ ∑ k ∈ Finset.Icc 2 (q - 1),
          ∑ m ∈ (Finset.range p).image (fun r => k * p + r),
            Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
        refine Finset.sum_nonneg fun k hk => ?_
        rw [hblock_eq k]
        exact sin_block_nonneg p k hp_odd (by rw [Finset.mem_Icc] at hk; omega)
      have htail_ge : -(4 / (N : ℝ)) ≤
          ∑ m ∈ Finset.Icc (q * p) N,
            Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
        have hrem_nat : N + 1 < q * p + p := Nat.lt_div_mul_add (a := N + 1) (b := p) (by omega)
        have hrem : N + 1 < (q + 1) * p := by nlinarith
        have h3qp : 2 * (N + 1) ≤ 3 * (q * p) := by nlinarith
        have hterm : ∀ m ∈ Finset.Icc (q * p) N,
            -(4 / (N : ℝ) ^ 2) ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
          have hNm : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * m)
          have hs : -1 ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) :=
            (abs_le.mp (Real.abs_sin_le_one _)).1
          have h1 : -(1 / (m : ℝ) ^ 2) ≤ Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right hs (by positivity)
          have h2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have hsum_lb := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_neg] at hsum_lb
        have hcard_le : ((N + 1 - q * p : ℕ) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by omega : N + 1 - q * p ≤ p)
        have hpN_r : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
        have hmul_le : ((N + 1 - q * p : ℕ) : ℝ) * (4 / (N : ℝ) ^ 2) ≤ 4 / (N : ℝ) := by
          calc
            ((N + 1 - q * p : ℕ) : ℝ) * (4 / (N : ℝ) ^ 2) ≤ (N : ℝ) * (4 / (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (hcard_le.trans hpN_r) (by positivity)
            _ = 4 / (N : ℝ) := by field_simp
        linarith
      have h46 : (4 : ℝ) / (N : ℝ) ≤ 6 / (N : ℝ) := by gcongr; norm_num
      linarith

theorem solve : ¬ Filter.Tendsto
    (fun X : ℝ => ‖primeExponentialSum X‖ / ((Nat.primesLE ⌊X⌋₊).card : ℝ))
    Filter.atTop (nhds 0) := by
  intro htend
  let ε : ℝ := 1 / 1000
  have hε_pos : 0 < ε := by norm_num
  obtain ⟨X0_raw, hX0_raw⟩ := (Metric.tendsto_atTop.mp htend) ε hε_pos
  obtain ⟨M0, hM0⟩ := exists_nat_ge (max 2 X0_raw)
  have hM0_ge2 : 2 ≤ M0 := by
    have : (2 : ℝ) ≤ (M0 : ℝ) := (le_max_left _ _).trans hM0
    exact_mod_cast this
  have hbd_tail : ∀ m : ℕ, M0 ≤ m →
      (primeExponentialSum (m : ℝ)).im ≤ ε * ((Nat.primesLE m).card : ℝ) := by
    intro m hm
    have hm_r : X0_raw ≤ (m : ℝ) := (le_max_right 2 X0_raw).trans (hM0.trans (by exact_mod_cast hm))
    have hm2 : 2 ≤ m := hM0_ge2.trans hm
    have h2mem : 2 ∈ Nat.primesLE m := Nat.mem_primesLE.mpr ⟨hm2, Nat.prime_two⟩
    have hcard_pos : (0 : ℝ) < ((Nat.primesLE m).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨2, h2mem⟩
    have hdist := hX0_raw (m : ℝ) hm_r
    rw [Nat.floor_natCast, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hcard_pos.le)] at hdist
    have hnorm : ‖primeExponentialSum (m : ℝ)‖ ≤ ε * ((Nat.primesLE m).card : ℝ) :=
      (div_lt_iff₀ hcard_pos).mp hdist |>.le
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)
  let K0 : ℝ := ∑ m ∈ Finset.Icc 2 M0, ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2
  have hK0_nn : 0 ≤ K0 := Finset.sum_nonneg fun _ _ => by positivity
  let target : ℝ := (K0 + 31) / (1 / 100 - 2 * ε)
  obtain ⟨N_raw, _, hN_raw⟩ := primes_sum_large target
  let N := max M0 N_raw
  have hMN : M0 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := hM0_ge2.trans hMN
  let H_N : ℝ := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ)
  have hHN_gt : target < H_N := by
    have hsub : Nat.primesLE N_raw ⊆ Nat.primesLE N := Nat.primesLE_mono (le_max_right _ _)
    have hle : ∑ p ∈ Nat.primesLE N_raw, (1 : ℝ) / (p : ℝ) ≤ H_N :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    exact lt_of_lt_of_le hN_raw hle
  have hswap :
      ∑ m ∈ Finset.Icc 2 N, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 =
        ∑ p ∈ Nat.primesLE N, ∑ m ∈ Finset.Icc p N,
          Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 := by
    have hcongr : ∀ m ∈ Finset.Icc 2 N,
        (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 =
          ∑ p ∈ Nat.primesLE N, if p ≤ m then
            Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) / (m : ℝ) ^ 2 else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hsub : Nat.primesLE m = (Nat.primesLE N).filter (fun p => p ≤ m) := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primesLE]
        constructor
        · rintro ⟨hpm, hp⟩; exact ⟨⟨hpm.trans hm.2, hp⟩, hpm⟩
        · rintro ⟨⟨_, hp⟩, hpm⟩; exact ⟨hpm, hp⟩
      rw [im_primeExponentialSum, Nat.floor_natCast, hsub, div_eq_mul_inv, Finset.sum_mul,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.mem_primesLE] at hp
    have hpN : p ≤ N := hp.1
    have hp2 : 2 ≤ p := hp.2.two_le
    have hsub : Finset.Icc p N = (Finset.Icc 2 N).filter (fun m => p ≤ m) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]
  have hlower : (1 : ℝ) / 100 * H_N - 30 ≤
      ∑ m ∈ Finset.Icc 2 N, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 := by
    rw [hswap]
    have hsum := Finset.sum_le_sum fun p hp => tail_sum_sin_ge N p hp
    have h100_eq : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / 100 / (p : ℝ) = (1 / 100) * H_N := by
      dsimp [H_N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_sub_distrib, h100_eq] at hsum
    have hsplit :
        ∑ p ∈ Nat.primesLE N, (if p < 12 then (2 : ℝ) else 6 / (N : ℝ)) ≤
          (∑ p ∈ (Nat.primesLE N).filter (fun p => p < 12), (2 : ℝ)) +
            ∑ p ∈ Nat.primesLE N, (6 / (N : ℝ)) := by
      have hle : ∀ p ∈ Nat.primesLE N,
          (if p < 12 then (2 : ℝ) else 6 / (N : ℝ)) ≤
            (if p < 12 then (2 : ℝ) else 0) + 6 / (N : ℝ) := by
        intro p _
        split_ifs
        · linarith [show (0 : ℝ) ≤ 6 / (N : ℝ) by positivity]
        · linarith
      calc
        ∑ p ∈ Nat.primesLE N, (if p < 12 then (2 : ℝ) else 6 / (N : ℝ))
            ≤ ∑ p ∈ Nat.primesLE N, ((if p < 12 then (2 : ℝ) else 0) + 6 / (N : ℝ)) :=
              Finset.sum_le_sum hle
        _ = (∑ p ∈ (Nat.primesLE N).filter (fun p => p < 12), (2 : ℝ)) +
              ∑ p ∈ Nat.primesLE N, (6 / (N : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_filter]
    have hsmall : ∑ p ∈ (Nat.primesLE N).filter (fun p => p < 12), (2 : ℝ) ≤ 24 := by
      have hsub : (Nat.primesLE N).filter (fun p => p < 12) ⊆ Finset.range 12 := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr hp.2
      calc
        ∑ p ∈ (Nat.primesLE N).filter (fun p => p < 12), (2 : ℝ)
            ≤ ∑ _ ∈ Finset.range 12, (2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
        _ = 24 := by norm_num
    have hbig : ∑ p ∈ Nat.primesLE N, (6 / (N : ℝ)) ≤ 6 := by
      have hsub : Nat.primesLE N ⊆ Finset.Icc 1 N := by
        intro p hp
        rw [Nat.mem_primesLE] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.pos, hp.1⟩
      have hcard_le : ((Nat.primesLE N).card : ℝ) ≤ (N : ℝ) := by
        have : (Nat.primesLE N).card ≤ N :=
          (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast this
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [mul_div_assoc', div_le_iff₀ hNpos]
      nlinarith
    have h100_eq : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / 100 / (p : ℝ) = (1 / 100) * H_N := by
      dsimp [H_N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith [hsum, hsplit, hsmall, hbig, h100_eq]
  have hupper_split :
      Finset.Icc 2 N = Finset.Icc 2 M0 ∪ Finset.Icc (M0 + 1) N := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 M0) (Finset.Icc (M0 + 1) N) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  have hupper1 :
      ∑ m ∈ Finset.Icc 2 M0, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 ≤ K0 := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [im_primeExponentialSum, Nat.floor_natCast]
    calc
      ∑ p ∈ Nat.primesLE m, Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ Nat.primesLE m, (1 : ℝ) := Finset.sum_le_sum fun p _ => Real.sin_le_one _
      _ = ((Nat.primesLE m).card : ℝ) := by simp
  have hupper2 :
      ∑ m ∈ Finset.Icc (M0 + 1) N, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 ≤
        ε * ∑ m ∈ Finset.Icc 2 N, ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2 := by
    have h1 :
        ∑ m ∈ Finset.Icc (M0 + 1) N, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Finset.Icc (M0 + 1) N, ε * (((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (hbd_tail m (by omega)) (by positivity)
    rw [← Finset.mul_sum] at h1
    have hsub : Finset.Icc (M0 + 1) N ⊆ Finset.Icc 2 N := by
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    have h2 : ∑ m ∈ Finset.Icc (M0 + 1) N, ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 2 N, ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    nlinarith
  have hcard_sum :
      ∑ m ∈ Finset.Icc 2 N, ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2 ≤ 2 * H_N := by
    have hcongr : ∀ m ∈ Finset.Icc 2 N,
        ((Nat.primesLE m).card : ℝ) / (m : ℝ) ^ 2 =
          ∑ p ∈ Nat.primesLE N, if p ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hsub : Nat.primesLE m = (Nat.primesLE N).filter (fun p => p ≤ m) := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primesLE]
        constructor
        · rintro ⟨hpm, hp⟩; exact ⟨⟨hpm.trans hm.2, hp⟩, hpm⟩
        · rintro ⟨⟨_, hp⟩, hpm⟩; exact ⟨hpm, hp⟩
      rw [hsub, Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [div_eq_mul_inv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    have hswap2 :
        ∑ p ∈ Nat.primesLE N, ∑ m ∈ Finset.Icc 2 N, (if p ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
          ∑ p ∈ Nat.primesLE N, ∑ m ∈ Finset.Icc p N, (1 : ℝ) / (m : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.mem_primesLE] at hp
      have hp2 : 2 ≤ p := hp.2.two_le
      have hpN : p ≤ N := hp.1
      have hsub : Finset.Icc p N = (Finset.Icc 2 N).filter (fun m => p ≤ m) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter]
    rw [hswap2]
    have hterm : ∀ p ∈ Nat.primesLE N,
        ∑ m ∈ Finset.Icc p N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact sum_inv_sq_le p N hp.2.two_le hp.1
    have hsum_le := Finset.sum_le_sum hterm
    have heq2 : ∑ p ∈ Nat.primesLE N, (2 : ℝ) / (p : ℝ) = 2 * H_N := by
      dsimp [H_N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hupper : ∑ m ∈ Finset.Icc 2 N, (primeExponentialSum (m : ℝ)).im / (m : ℝ) ^ 2 ≤
      K0 + 2 * ε * H_N := by
    rw [hupper_split, Finset.sum_union hdisj]
    nlinarith [hupper1, hupper2, hcard_sum]
  have hcomb : (1 / 100 - 2 * ε) * H_N ≤ K0 + 30 := by linarith
  have hdiff_pos : 0 < 1 / 100 - 2 * ε := by norm_num [ε]
  have hmul_gt : K0 + 31 < (1 / 100 - 2 * ε) * H_N := by
    rw [show K0 + 31 = (1 / 100 - 2 * ε) * target by dsimp [target]; field_simp; ring]
    exact mul_lt_mul_of_pos_left hHN_gt hdiff_pos
  linarith

end OMA.P_mo_304378

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304378.main) :=
  OMA.P_mo_304378.solve

