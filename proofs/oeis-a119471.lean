import OMAStatements.S_oeis_a119471

namespace OMA.Proof_oeis_a119471

open OMA.S_oeis_a119471
open Polynomial

private lemma X_dvd_G (m : ℕ) : X ∣ G m := by
  induction m with
  | zero => exact dvd_refl X
  | succ m ih => exact dvd_add ih (dvd_pow ih (by omega))

private lemma coeff_G_succ_of_lt {m k : ℕ} (hk : k < m + 2) :
    (G (m + 1)).coeff k = (G m).coeff k := by
  have hdvd : X ^ (m + 2) ∣ G m ^ (m + 2) := pow_dvd_pow_of_dvd (X_dvd_G m) (m + 2)
  rw [G, coeff_add, Polynomial.X_pow_dvd_iff.mp hdvd k hk, add_zero]

private lemma coeff_G_eq_a_of_le {m k : ℕ} (hk : k ≤ m) : (G m).coeff k = a k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [coeff_G_succ_of_lt (by omega), ih (by omega)]

private lemma coeff_G_eq_a {m k : ℕ} (hk : k ≤ m + 1) : (G m).coeff k = a k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · rw [← coeff_G_succ_of_lt (m := m) (k := m + 1) (by omega)]
    rfl
  · exact coeff_G_eq_a_of_le (by omega)

private lemma coeff_G_mono {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    (G m).coeff k ≤ (G n).coeff k := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · calc (G m).coeff k ≤ (G n).coeff k := ih (by omega)
        _ ≤ (G n).coeff k + (G n ^ (n + 2)).coeff k := Nat.le_add_right _ _
        _ = (G (n + 1)).coeff k := by rw [G, coeff_add]

private lemma coeff_G_le_a (m k : ℕ) : (G m).coeff k ≤ a k := by
  by_cases h : k ≤ m + 1
  · rw [coeff_G_eq_a h]
  · rw [a]
    exact coeff_G_mono (by omega) k

private lemma coeff_G_one (m : ℕ) : (G m).coeff 1 = 1 := by
  induction m with
  | zero => simp [G]
  | succ m ih => rw [coeff_G_succ_of_lt (by omega), ih]

private lemma a_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ a k := by
  rcases k with _ | _ | m
  · omega
  · rw [a, coeff_G_one]
  · obtain ⟨Q, hQ⟩ := X_dvd_G m
    have hQ0 : Q.coeff 0 = 1 := by
      have h1 := coeff_G_one m
      rw [hQ, coeff_X_mul] at h1
      exact h1
    have hpow : (G m ^ (m + 2)).coeff (m + 2) = 1 := by
      have hc : (X ^ (m + 2) * Q ^ (m + 2)).coeff (m + 2) = (Q ^ (m + 2)).coeff 0 := by
        simpa using coeff_X_pow_mul (Q ^ (m + 2)) (m + 2) 0
      rw [hQ, mul_pow, hc, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hQ0, one_pow]
    have hle : (G m ^ (m + 2)).coeff (m + 2) ≤ (G (m + 1)).coeff (m + 2) := by
      rw [G, coeff_add]
      exact Nat.le_add_left _ _
    have ha : (G (m + 1)).coeff (m + 2) = a (m + 2) := coeff_G_eq_a le_rfl
    rw [← ha]
    omega

private lemma eval_G_eq_orbit (t : ℝ) (m : ℕ) :
    (G m).eval₂ (Nat.castRingHom ℝ) t = orbit t m := by
  induction m with
  | zero => simp [G, orbit]
  | succ m ih => simp [G, orbit, ih, eval₂_pow]

private lemma orbit_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ orbit t m := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [orbit]
    exact add_nonneg ih (pow_nonneg ih _)

private lemma orbit_mono {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hmn : m ≤ n) :
    orbit t m ≤ orbit t n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · calc orbit t m ≤ orbit t n := ih (by omega)
        _ ≤ orbit t n + orbit t n ^ (n + 2) := le_add_of_nonneg_right (pow_nonneg (orbit_nonneg ht n) _)
        _ = orbit t (n + 1) := rfl

private lemma orbit_continuous (m : ℕ) : Continuous (fun t : ℝ => orbit t m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih => exact ih.add (ih.pow (m + 2))

private lemma sum_range_le_orbit {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * t ^ k ≤ orbit t m := by
  rw [← eval_G_eq_orbit, Polynomial.eval₂_eq_sum_range]
  simp only [eq_natCast]
  set N := max (m + 1) ((G m).natDegree + 1)
  have h1 : ∑ k ∈ Finset.range ((G m).natDegree + 1), ((G m).coeff k : ℝ) * t ^ k =
      ∑ k ∈ Finset.range N, ((G m).coeff k : ℝ) * t ^ k := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
    intro k _ hk
    have hkdeg : (G m).natDegree < k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkdeg]
    simp
  rw [h1]
  calc ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * t ^ k
      = ∑ k ∈ Finset.range (m + 1), ((G m).coeff k : ℝ) * t ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [coeff_G_eq_a (by omega)]
    _ ≤ ∑ k ∈ Finset.range N, ((G m).coeff k : ℝ) * t ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) ?_
        intro k _ _
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)

private lemma orbit_le_sum_range {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∃ N : ℕ, orbit t m ≤ ∑ k ∈ Finset.range N, (a k : ℝ) * t ^ k := by
  refine ⟨(G m).natDegree + 1, ?_⟩
  rw [← eval_G_eq_orbit, Polynomial.eval₂_eq_sum_range]
  simp only [eq_natCast]
  refine Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht _)
  exact Nat.cast_le.mpr (coeff_G_le_a m k)

private lemma geom_one_fourth_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (j + 2) ≤ 1 / 12 := by
  have hgeom : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (j + 2) =
      (1 / 16 : ℝ) * ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hgeom, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hrewrite : (1 / 16 : ℝ) * (((1 / 4 : ℝ) ^ m - 1) / (1 / 4 - 1)) =
      (1 - (1 / 4 : ℝ) ^ m) / 12 := by ring
  rw [hrewrite]
  have hnonneg : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
  linarith

private lemma orbit_one_eighth_le (m : ℕ) :
    orbit (1 / 8) m ≤ 1 / 8 + ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (j + 2) := by
  induction m with
  | zero => simp [orbit]
  | succ m ih =>
    have hsum := geom_one_fourth_le m
    have hm_le : orbit (1 / 8) m ≤ 1 / 4 := by linarith
    have hm_nn : 0 ≤ orbit (1 / 8) m := orbit_nonneg (by norm_num) m
    have hpow : orbit (1 / 8) m ^ (m + 2) ≤ (1 / 4 : ℝ) ^ (m + 2) :=
      pow_le_pow_left₀ hm_nn hm_le _
    rw [orbit, Finset.sum_range_succ]
    linarith

private lemma mem_S_one_eighth :
    (1 / 8 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k)} := by
  refine ⟨by norm_num, ⟨1 / 4, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  have h1 : (a k : ℝ) * (1 / 8 : ℝ) ^ k ≤
      ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * (1 / 8 : ℝ) ^ j :=
    Finset.single_le_sum (f := fun j => (a j : ℝ) * (1 / 8 : ℝ) ^ j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have h2 := sum_range_le_orbit (by norm_num : (0 : ℝ) ≤ 1 / 8) k
  have h3 := orbit_one_eighth_le k
  have hsum := geom_one_fourth_le k
  linarith

private lemma S_bddAbove :
    BddAbove {t : ℝ | 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k)} := by
  refine ⟨1, ?_⟩
  rintro t ⟨_, ⟨C, hC⟩⟩
  by_contra hgt
  push Not at hgt
  have htpow : Filter.Tendsto (fun k : ℕ => t ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt
  obtain ⟨N, hN⟩ := (htpow.eventually (Filter.eventually_gt_atTop C)).exists_forall_of_atTop
  have hk1 : 1 ≤ max N 1 := le_max_right N 1
  have hkC : C < t ^ max N 1 := hN (max N 1) (le_max_left N 1)
  have ha1 : (1 : ℝ) ≤ (a (max N 1) : ℝ) := by exact_mod_cast a_pos hk1
  have hle : t ^ max N 1 ≤ (a (max N 1) : ℝ) * t ^ max N 1 :=
    le_mul_of_one_le_left (by positivity) ha1
  have hmem : (a (max N 1) : ℝ) * t ^ max N 1 ≤ C := hC ⟨max N 1, rfl⟩
  linarith

private lemma radius_pos : 0 < radius := by
  have h : (1 / 8 : ℝ) ≤ radius := le_csSup S_bddAbove mem_S_one_eighth
  linarith

private lemma orbit_lt_one_of_lt_radius {t : ℝ} (ht0 : 0 ≤ t) (htr : t < radius) (m : ℕ) :
    orbit t m < 1 := by
  obtain ⟨t', ⟨ht'0, ⟨C, hC⟩⟩, htt'⟩ :=
    (lt_csSup_iff S_bddAbove ⟨1 / 8, mem_S_one_eighth⟩).mp htr
  have ht'pos : 0 < t' := lt_of_le_of_lt ht0 htt'
  have hC0 : 0 ≤ C := by
    have h0 : (a 0 : ℝ) * t' ^ 0 ≤ C := hC ⟨0, rfl⟩
    have ha0 : a 0 = 0 := by simp [a, G]
    rw [ha0] at h0
    simpa using h0
  have hsum_geom : Summable (fun k : ℕ => C * (t / t') ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg ht0 ht'pos.le) ((div_lt_one ht'pos).mpr htt')).mul_left C
  have hsum : Summable (fun k : ℕ => (a k : ℝ) * t ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
      (fun k => ?_) hsum_geom
    have hk : (a k : ℝ) * t' ^ k ≤ C := hC ⟨k, rfl⟩
    have heq : (a k : ℝ) * t ^ k = ((a k : ℝ) * t' ^ k) * (t / t') ^ k := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht'pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hk (pow_nonneg (div_nonneg ht0 ht'pos.le) _)
  have hbound : ∀ n, orbit t n ≤ ∑' k, (a k : ℝ) * t ^ k := by
    intro n
    obtain ⟨N, hN⟩ := orbit_le_sum_range ht0 n
    exact hN.trans (hsum.sum_le_tsum (Finset.range N) (fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)))
  by_contra hge
  push Not at hge
  have hgrow : ∀ j : ℕ, 1 + (j : ℝ) ≤ orbit t (m + j) := by
    intro j
    induction j with
    | zero => simpa using hge
    | succ j ih =>
      have h1 : 1 ≤ orbit t (m + j) := by linarith [show (0 : ℝ) ≤ j by positivity]
      have hpow : 1 ≤ orbit t (m + j) ^ (m + j + 2) := one_le_pow₀ h1
      rw [show m + (j + 1) = (m + j) + 1 by omega, orbit]
      push_cast
      linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (∑' k, (a k : ℝ) * t ^ k)
  have hb := hbound (m + J)
  have hg := hgrow J
  linarith

private lemma orbit_radius_le_one (m : ℕ) : orbit radius m ≤ 1 := by
  have hlim : Filter.Tendsto (fun n : ℕ => radius - radius / ((n : ℝ) + 2))
      Filter.atTop (nhds radius) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => radius / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hdiv
  have hcomp : Filter.Tendsto (fun n : ℕ => orbit (radius - radius / ((n : ℝ) + 2)) m)
      Filter.atTop (nhds (orbit radius m)) :=
    ((orbit_continuous m).tendsto radius).comp hlim
  refine le_of_tendsto hcomp (Filter.Eventually.of_forall fun n => ?_)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hrpos : 0 < radius := radius_pos
  have ht0 : 0 ≤ radius - radius / ((n : ℝ) + 2) := by
    have : radius / ((n : ℝ) + 2) ≤ radius := div_le_self hrpos.le (by linarith)
    linarith
  have htr : radius - radius / ((n : ℝ) + 2) < radius := by
    have : 0 < radius / ((n : ℝ) + 2) := div_pos hrpos (by linarith)
    linarith
  exact (orbit_lt_one_of_lt_radius ht0 htr m).le

end OMA.Proof_oeis_a119471

open OMA.S_oeis_a119471 OMA.Proof_oeis_a119471 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119471.main := by
  have hr0 : 0 ≤ radius := radius_pos.le
  have hsum : Summable (fun k : ℕ => (a k : ℝ) * radius ^ k) := by
    refine summable_of_sum_range_le (c := 1)
      (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)) ?_
    intro N
    rcases N with _ | m
    · simp
    · exact (sum_range_le_orbit hr0 m).trans (orbit_radius_le_one m)
  set L : ℝ := ∑' k : ℕ, (a k : ℝ) * radius ^ k
  have hL_nonneg : 0 ≤ L := tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  have hL_le_one : L ≤ 1 := by
    refine hsum.tsum_le_of_sum_range_le fun N => ?_
    rcases N with _ | m
    · simp
    · exact (sum_range_le_orbit hr0 m).trans (orbit_radius_le_one m)
  have horbit_le_L : ∀ m : ℕ, orbit radius m ≤ L := by
    intro m
    obtain ⟨N, hN⟩ := orbit_le_sum_range hr0 m
    exact hN.trans (hsum.sum_le_tsum (Finset.range N) fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
  have htend_L : Filter.Tendsto (orbit radius) Filter.atTop (nhds L) := by
    have hlow : Filter.Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m + 1), (a k : ℝ) * radius ^ k)
        Filter.atTop (nhds L) :=
      hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun m => sum_range_le_orbit hr0 m) horbit_le_L
  have hL_eq_one : L = 1 := by
    refine le_antisymm hL_le_one ?_
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (1 - L) / 2
    let B : ℝ := (1 + L) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hB0 : 0 < B := by dsimp [B]; linarith
    have hB1 : B < 1 := by dsimp [B]; linarith
    have hLB : L + δ = B := by dsimp [δ, B]; ring
    have hgeom_lim : Filter.Tendsto (fun M : ℕ => B ^ (M + 2) / (1 - B)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => B ^ (M + 2)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hB0.le hB1).comp (Filter.tendsto_add_atTop_nat 2)
      simpa using h1.div_const (1 - B)
    obtain ⟨M, hM⟩ := (hgeom_lim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))).exists
    have hcont : ContinuousAt (fun t : ℝ => orbit t M) radius := (orbit_continuous M).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hηpos, hη⟩ := hcont (δ / 2) (by linarith)
    let t : ℝ := radius + η / 2
    have htr : radius < t := by dsimp [t]; linarith
    have ht0 : 0 ≤ t := by linarith
    have htM : orbit t M < L + δ / 2 := by
      have hdist : |t - radius| < η := by
        rw [abs_of_pos (by linarith : 0 < t - radius)]
        dsimp [t]
        linarith
      have hdiff := hη hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [horbit_le_L M]
    have htail_lt : ∀ k : ℕ, ∑ i ∈ Finset.range k, B ^ (M + i + 2) < δ / 2 := by
      intro k
      have hfac : ∑ i ∈ Finset.range k, B ^ (M + i + 2) =
          B ^ (M + 2) * ∑ i ∈ Finset.range k, B ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hBm1 : B - 1 ≠ 0 := sub_ne_zero.mpr hB1.ne
      have hsubB : 1 - B ≠ 0 := sub_ne_zero.mpr hB1.ne'
      rw [hfac, geom_sum_eq hB1.ne, show (B ^ k - 1) / (B - 1) = (1 - B ^ k) / (1 - B) by
        rw [div_eq_div_iff hBm1 hsubB]; ring]
      have hsub : 1 - B ^ k ≤ 1 := by linarith [pow_nonneg hB0.le k]
      have hle' : B ^ (M + 2) * ((1 - B ^ k) / (1 - B)) ≤ B ^ (M + 2) / (1 - B) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc B ^ (M + 2) * ((1 - B ^ k) * (1 - B)⁻¹)
            ≤ B ^ (M + 2) * (1 * (1 - B)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (by positivity))
                (pow_nonneg hB0.le _)
          _ = B ^ (M + 2) * (1 - B)⁻¹ := by ring
      linarith
    have hstep : ∀ j : ℕ, orbit t (M + j) ≤ L + δ / 2 + ∑ i ∈ Finset.range j, B ^ (M + i + 2) := by
      intro j
      induction j with
      | zero => simpa using htM.le
      | succ j ih =>
        have hsum_j := htail_lt j
        have hm_lt : orbit t (M + j) < B := by linarith
        have hm_nn : 0 ≤ orbit t (M + j) := orbit_nonneg ht0 (M + j)
        have hpow : orbit t (M + j) ^ (M + j + 2) ≤ B ^ (M + j + 2) :=
          pow_le_pow_left₀ hm_nn hm_lt.le _
        rw [show M + (j + 1) = (M + j) + 1 by omega, orbit, Finset.sum_range_succ]
        linarith
    have horbit_all : ∀ m : ℕ, orbit t m < B := by
      intro m
      have h1 := orbit_mono ht0 (le_max_right M m)
      have h2 := hstep (max M m - M)
      have hadd : M + (max M m - M) = max M m := Nat.add_sub_cancel' (le_max_left M m)
      rw [hadd] at h2
      have hsum_j := htail_lt (max M m - M)
      linarith
    have ht_in_S : t ∈ {s : ℝ | 0 ≤ s ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * s ^ k)} := by
      refine ⟨ht0, ⟨B, ?_⟩⟩
      rintro _ ⟨k, rfl⟩
      have hk1 : (a k : ℝ) * t ^ k ≤ ∑ j ∈ Finset.range (k + 1), (a j : ℝ) * t ^ j :=
        Finset.single_le_sum (f := fun j => (a j : ℝ) * t ^ j)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hk2 := sum_range_le_orbit ht0 k
      have hk3 := (horbit_all k).le
      linarith
    have ht_le_r : t ≤ radius := le_csSup S_bddAbove ht_in_S
    linarith
  refine ⟨?_, ?_⟩
  · rw [← hL_eq_one]
    exact hsum.hasSum
  · rw [← hL_eq_one]
    exact htend_L
