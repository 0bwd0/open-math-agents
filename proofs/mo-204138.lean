import OMAStatements.S_mo_204138
import Mathlib

open OMA.S_mo_204138
open scoped Polynomial

private lemma chebyshev_eval_ge_one (k : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval u := by
  have h1 : u = Real.cosh (Real.arcosh u) := (Real.cosh_arcosh hu).symm
  rw [h1, Polynomial.Chebyshev.T_real_cosh]
  exact Real.one_le_cosh _

private lemma chebyshev_eval_mono (k : ℕ) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval u ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval v := by
  have hv : 1 ≤ v := le_trans hu huv
  rw [← Real.cosh_arcosh hu, ← Real.cosh_arcosh hv,
    Polynomial.Chebyshev.T_real_cosh, Polynomial.Chebyshev.T_real_cosh, Real.cosh_le_cosh]
  have hau : 0 ≤ Real.arcosh u := Real.arcosh_nonneg hu
  have hav : 0 ≤ Real.arcosh v := Real.arcosh_nonneg hv
  have hk : (0 : ℝ) ≤ (k : ℤ) := by positivity
  rw [abs_of_nonneg (mul_nonneg hk hau), abs_of_nonneg (mul_nonneg hk hav)]
  exact mul_le_mul_of_nonneg_left ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr huv) hk

private lemma chebyshev_eval_abs_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t| ≤ 1 := by
  have h1 : t = Real.cos (Real.arccos t) := (Real.cos_arccos ht.1 ht.2).symm
  rw [h1, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private lemma mapsInterval_of_chebyshev {a b c d : ℝ} {k : ℕ}
    (_ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hT : (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) ≥ (d + c) / (d - c)) :
    ∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h a b c d := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  set u : ℝ := (a + b) / (b - a)
  set v : ℝ := (d + c) / (d - c)
  set T_u : ℝ := (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval u
  have hv1 : 1 < v := by
    rw [one_lt_div hdc]
    linarith
  have hTu_pos : 0 < T_u := lt_of_lt_of_le (by linarith) hT
  have hTu_ne : T_u ≠ 0 := ne_of_gt hTu_pos
  set L : Polynomial ℝ := Polynomial.C u - Polynomial.C (2 / (b - a)) * Polynomial.X
  set p : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp L
  set m : ℝ := (c + d) / 2
  set h : Polynomial ℝ := Polynomial.C m * (1 - Polynomial.C T_u⁻¹ * p)
  refine ⟨h, ?_, ?_, ?_⟩
  · have hLdeg : L.natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hpdeg : p.natDegree ≤ k := by
      have h1 := Polynomial.natDegree_comp_le (p := Polynomial.Chebyshev.T ℝ (k : ℤ)) (q := L)
      have h2 : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree = k := by
        simp [Polynomial.Chebyshev.natDegree_T]
      calc p.natDegree ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree * L.natDegree := h1
        _ = k * L.natDegree := by rw [h2]
        _ ≤ k * 1 := Nat.mul_le_mul_left k hLdeg
        _ = k := mul_one k
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) hpdeg
  · have hL0 : L.eval 0 = u := by simp [L]
    have hp0 : p.eval 0 = T_u := by simp [p, Polynomial.eval_comp, hL0, T_u]
    simp [h, hp0, hTu_ne]
  · intro x hx
    have hLx : L.eval x = (a + b - 2 * x) / (b - a) := by
      simp only [L, u, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hLx_mem : L.eval x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [hLx]
      constructor
      · rw [le_div_iff₀ hba]
        linarith [hx.2]
      · rw [div_le_iff₀ hba]
        linarith [hx.1]
    have hpx_abs : |p.eval x| ≤ 1 := by
      rw [Polynomial.eval_comp]
      exact chebyshev_eval_abs_le_one k hLx_mem
    have hinv : T_u⁻¹ ≤ v⁻¹ := inv_anti₀ (by linarith) hT
    have hprod : |T_u⁻¹ * p.eval x| ≤ (d - c) / (d + c) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hTu_pos)]
      calc T_u⁻¹ * |p.eval x| ≤ T_u⁻¹ * 1 := mul_le_mul_of_nonneg_left hpx_abs (inv_nonneg.mpr hTu_pos.le)
        _ = T_u⁻¹ := mul_one _
        _ ≤ v⁻¹ := hinv
        _ = (d - c) / (d + c) := by simp [v]
    have hhex : h.eval x = m - m * (T_u⁻¹ * p.eval x) := by
      simp only [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
      ring
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hbound : |m * (T_u⁻¹ * p.eval x)| ≤ (d - c) / 2 := by
      rw [abs_mul, abs_of_pos hm_pos]
      calc m * |T_u⁻¹ * p.eval x| ≤ m * ((d - c) / (d + c)) :=
            mul_le_mul_of_nonneg_left hprod hm_pos.le
        _ = (d - c) / 2 := by
            have hcd_ne : d + c ≠ 0 := by linarith
            simp only [m]
            field_simp
            ring
    have hbounds := abs_le.mp hbound
    rw [hhex]
    dsimp only [m] at hbounds ⊢
    constructor <;> linarith [hbounds.1, hbounds.2]

private lemma chebyshev_of_mapsInterval {a b c d : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hex : ∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h a b c d) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) ≥ (d + c) / (d - c) := by
  obtain ⟨h, hdeg, h0, hmap⟩ := hex
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  set u : ℝ := (a + b) / (b - a)
  set v : ℝ := (d + c) / (d - c)
  set T_u : ℝ := (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval u
  have hu1 : 1 ≤ u := by
    rw [one_le_div hba]
    linarith
  have hTu_ge1 : 1 ≤ T_u := chebyshev_eval_ge_one k hu1
  have hTu_pos : 0 < T_u := by linarith
  have hTu_ne : T_u ≠ 0 := ne_of_gt hTu_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hdeg0 : h.natDegree = 0 := Nat.le_zero.mp hdeg
    have hC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : h.coeff 0 = 0 := by
      rw [hC, Polynomial.eval_C] at h0
      exact h0
    have hzero : h = 0 := by
      rw [hC, hc0, map_zero]
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hca : c ≤ h.eval a := (hmap a ha_mem).1
    simp [hzero] at hca
    linarith
  · by_contra hlt
    push Not at hlt
    set L : Polynomial ℝ := Polynomial.C u - Polynomial.C (2 / (b - a)) * Polynomial.X
    set p : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp L
    set m : ℝ := (c + d) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    set q : Polynomial ℝ := 1 - Polynomial.C m⁻¹ * h
    set qstar : Polynomial ℝ := Polynomial.C T_u⁻¹ * p
    set r : Polynomial ℝ := qstar - q
    have hr_deg : r.natDegree ≤ k := by
      have hLdeg : L.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hpdeg : p.natDegree ≤ k := by
        have h1 := Polynomial.natDegree_comp_le (p := Polynomial.Chebyshev.T ℝ (k : ℤ)) (q := L)
        have h2 : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree = k := by
          simpa using Polynomial.Chebyshev.natDegree_T (R := ℝ) (k : ℤ)
        calc p.natDegree ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree * L.natDegree := h1
          _ = k * L.natDegree := by rw [h2]
          _ ≤ k * 1 := Nat.mul_le_mul_left k hLdeg
          _ = k := mul_one k
      have hqstar_deg : qstar.natDegree ≤ k := le_trans (Polynomial.natDegree_C_mul_le _ _) hpdeg
      have hq_deg : q.natDegree ≤ k := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hqstar_deg hq_deg)
    have hr0 : r.eval 0 = 0 := by
      have hL0 : L.eval 0 = u := by simp [L]
      have hp0 : p.eval 0 = T_u := by simp [p, Polynomial.eval_comp, hL0, T_u]
      simp [r, qstar, q, hp0, h0, hTu_ne]
    -- Define the k + 1 Chebyshev extrema points in [a, b]
    let x : Fin (k + 1) → ℝ := fun j =>
      (a + b) / 2 - (b - a) / 2 * Real.cos ((j : ℝ) * Real.pi / (k : ℝ))
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hx_strictMono : StrictMono x := by
      intro i j hij
      have hi_mem : (i : ℝ) * Real.pi / (k : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
        constructor
        · positivity
        · rw [div_le_iff₀ hk_real_pos]
          have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
          nlinarith [Real.pi_pos]
      have hj_mem : (j : ℝ) * Real.pi / (k : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
        constructor
        · positivity
        · rw [div_le_iff₀ hk_real_pos]
          have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
          nlinarith [Real.pi_pos]
      have hlt_ang : (i : ℝ) * Real.pi / (k : ℝ) < (j : ℝ) * Real.pi / (k : ℝ) := by
        apply div_lt_div_of_pos_right _ hk_real_pos
        exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos
      have hcos : Real.cos ((j : ℝ) * Real.pi / (k : ℝ)) < Real.cos ((i : ℝ) * Real.pi / (k : ℝ)) :=
        Real.strictAntiOn_cos hi_mem hj_mem hlt_ang
      dsimp only [x]
      nlinarith
    have hx0 : x 0 = a := by
      simp [x]
      ring
    have hxk : x ⟨k, Nat.lt_succ_self k⟩ = b := by
      simp only [x]
      have hdiv : (k : ℝ) * Real.pi / (k : ℝ) = Real.pi := by field_simp
      rw [hdiv, Real.cos_pi]
      ring
    have hx_mem : ∀ j : Fin (k + 1), x j ∈ Set.Icc a b := by
      intro j
      constructor
      · rw [← hx0]
        exact hx_strictMono.monotone (Fin.zero_le j)
      · rw [← hxk]
        exact hx_strictMono.monotone (Fin.le_last j)
    have hq_bound : ∀ y ∈ Set.Icc a b, |q.eval y| < T_u⁻¹ := by
      intro y hy
      have hhy := hmap y hy
      have hq_eq : q.eval y = (m - h.eval y) / m := by
        simp only [q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp
      have hnum : |m - h.eval y| ≤ (d - c) / 2 := by
        rw [abs_le]
        dsimp only [m]
        constructor <;> linarith [hhy.1, hhy.2]
      have hle : |q.eval y| ≤ v⁻¹ := by
        rw [hq_eq, abs_div, abs_of_pos hm_pos]
        calc |m - h.eval y| / m ≤ ((d - c) / 2) / m := div_le_div_of_nonneg_right hnum hm_pos.le
          _ = v⁻¹ := by
              have hcd_ne : d + c ≠ 0 := by linarith
              have hcd_ne' : c + d ≠ 0 := by linarith
              simp only [m, v, inv_div]
              rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
              rw [add_comm c d]
      have hvinv : v⁻¹ < T_u⁻¹ := inv_strictAnti₀ hTu_pos hlt
      exact lt_of_le_of_lt hle hvinv
    have hr_sign : ∀ j : Fin (k + 1),
        (Even (j : ℕ) → 0 < r.eval (x j)) ∧ (Odd (j : ℕ) → r.eval (x j) < 0) := by
      intro j
      have hLx : L.eval (x j) = Real.cos ((j : ℝ) * Real.pi / (k : ℝ)) := by
        simp only [L, u, x, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hba_ne : b - a ≠ 0 := ne_of_gt hba
        field_simp
        ring
      have hpx : p.eval (x j) = (-1 : ℝ) ^ (j : ℕ) := by
        rw [Polynomial.eval_comp, hLx, Polynomial.Chebyshev.T_real_cos]
        have harg : ((k : ℤ) : ℝ) * ((j : ℝ) * Real.pi / (k : ℝ)) = (j : ℝ) * Real.pi := by
          push_cast
          field_simp
        rw [harg, Real.cos_nat_mul_pi]
      have hqstar_x : qstar.eval (x j) = (-1 : ℝ) ^ (j : ℕ) * T_u⁻¹ := by
        simp only [qstar, Polynomial.eval_mul, Polynomial.eval_C, hpx]
        ring
      have hq_abs : |q.eval (x j)| < T_u⁻¹ := hq_bound (x j) (hx_mem j)
      have hq_lt := abs_lt.mp hq_abs
      have hr_eq : r.eval (x j) = qstar.eval (x j) - q.eval (x j) := by simp [r]
      constructor
      · intro hev
        rw [hr_eq, hqstar_x, Even.neg_one_pow hev, one_mul]
        linarith [hq_lt.2]
      · intro hodd
        rw [hr_eq, hqstar_x, Odd.neg_one_pow hodd, neg_one_mul]
        linarith [hq_lt.1]
    have hr_ne : r ≠ 0 := by
      intro hzero
      have hpos : 0 < r.eval (x 0) := (hr_sign 0).1 (by simp)
      simp [hzero] at hpos
    -- By IVT, r has a root strictly between x j and x (j + 1) for each j : Fin k
    have hex_root : ∀ j : Fin k, ∃ z ∈ Set.Ioo (x j.castSucc) (x j.succ), r.eval z = 0 := by
      intro j
      have hlt_x : x j.castSucc < x j.succ := hx_strictMono Fin.castSucc_lt_succ
      have hcont : ContinuousOn (fun t => r.eval t) (Set.Icc (x j.castSucc) (x j.succ)) :=
        r.continuous.continuousOn
      rcases Nat.even_or_odd (j : ℕ) with hev | hodd
      · have h1 : 0 < r.eval (x j.castSucc) := (hr_sign j.castSucc).1 hev
        have h2 : r.eval (x j.succ) < 0 := (hr_sign j.succ).2 (hev.add_one)
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (r.eval (x j.succ)) (r.eval (x j.castSucc)) := ⟨h2, h1⟩
        exact intermediate_value_Ioo' hlt_x.le hcont h0_mem
      · have h1 : r.eval (x j.castSucc) < 0 := (hr_sign j.castSucc).2 hodd
        have h2 : 0 < r.eval (x j.succ) := (hr_sign j.succ).1 (hodd.add_one)
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (r.eval (x j.castSucc)) (r.eval (x j.succ)) := ⟨h1, h2⟩
        exact intermediate_value_Ioo hlt_x.le hcont h0_mem
    choose z hz_mem hz_root using hex_root
    -- Collect the k + 1 strictly increasing roots: 0, z 0, ..., z (k - 1)
    let f : Fin (k + 1) → ℝ := Fin.cases 0 z
    have hf_strictMono : StrictMono f := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _
          simp only [f, Fin.cases_zero, Fin.cases_succ]
          have h0a : (0 : ℝ) < x j'.castSucc := lt_of_lt_of_le ha (hx_mem j'.castSucc).1
          exact lt_trans h0a (hz_mem j').1
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (Nat.not_lt_zero _)
        · intro hij
          simp only [f, Fin.cases_succ]
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          have hle : i'.succ ≤ j'.castSucc := by
            change (i' : ℕ) + 1 ≤ (j' : ℕ)
            exact hij'
          exact lt_of_lt_of_le (hz_mem i').2
            (le_trans (hx_strictMono.monotone hle) (hz_mem j').1.le)
    have hf_root : ∀ i : Fin (k + 1), f i ∈ r.roots.toFinset := by
      intro i
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [f] using hr0
      · simpa [f] using hz_root i'
    have hcard_le : (Finset.univ.image f).card ≤ r.roots.toFinset.card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hf_root i
    have hcard_img : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf_strictMono.injective, Finset.card_fin]
    have hcard_roots : r.roots.toFinset.card ≤ k :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' r) hr_deg)
    omega

private lemma mapsInterval_iff_chebyshev {a b c d : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    (∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h a b c d) ↔
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) ≥ (d + c) / (d - c) :=
  ⟨chebyshev_of_mapsInterval ha hab hc hcd, mapsInterval_of_chebyshev ha hab hc hcd⟩

private lemma M_props {ε : ℝ} (hε : ε ∈ Set.Ico ((1 : ℝ) / 2) 1) :
    1 < M ε ∧ M ε ≤ 9 ∧ M ε - 1 = 8 * ε * (1 - ε) / (3 * ε - 1) ^ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ ε := hε.1
  have h2 : ε < 1 := hε.2
  have hden_pos : 0 < 3 * ε - 1 := by linarith
  have hden_ne : 3 * ε - 1 ≠ 0 := ne_of_gt hden_pos
  have hdiff : M ε - 1 = 8 * ε * (1 - ε) / (3 * ε - 1) ^ 2 := by
    simp only [M]
    rw [div_pow, div_sub_one (pow_ne_zero 2 hden_ne)]
    ring
  have hM_gt1 : 1 < M ε := by
    have hpos : 0 < 8 * ε * (1 - ε) / (3 * ε - 1) ^ 2 := by
      apply div_pos
      · nlinarith
      · positivity
    linarith
  have hM_le9 : M ε ≤ 9 := by
    have hfrac : (1 + ε) / (3 * ε - 1) ≤ 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hfrac_nonneg : 0 ≤ (1 + ε) / (3 * ε - 1) := by positivity
    simp only [M]
    nlinarith
  exact ⟨hM_gt1, hM_le9, hdiff⟩

theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  have hQ1 : ∀ ε ∈ Set.Ico ((1 : ℝ) / 2) 1, ∀ k : ℕ,
      (∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h (1 - ε) (1 + ε) 1 (M ε)) ↔
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 / ε) ≥ (M ε + 1) / (M ε - 1) := by
    intro ε hε k
    have hM := M_props hε
    have ha : 0 < 1 - ε := by linarith [hε.2]
    have hab : 1 - ε < 1 + ε := by linarith [hε.1]
    have hiff := mapsInterval_iff_chebyshev (k := k) ha hab (by norm_num : (0 : ℝ) < 1) hM.1
    have hu : ((1 - ε) + (1 + ε)) / ((1 + ε) - (1 - ε)) = 1 / ε := by
      have h1 : (1 - ε) + (1 + ε) = 2 * 1 := by ring
      have h2 : (1 + ε) - (1 - ε) = 2 * ε := by ring
      rw [h1, h2, mul_div_mul_left 1 ε (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [hu] using hiff
  have hQ2 : ∀ ε ∈ Set.Ico ((1 : ℝ) / 2) 1, ∀ k : ℕ,
      (∃ h : Polynomial ℝ, h.natDegree ≤ k ∧ MapsInterval h 1 (M ε) (1 - ε) (1 + ε)) ↔
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval ((M ε + 1) / (M ε - 1)) ≥ 1 / ε := by
    intro ε hε k
    have hM := M_props hε
    have hc : 0 < 1 - ε := by linarith [hε.2]
    have hcd : 1 - ε < 1 + ε := by linarith [hε.1]
    have hiff := mapsInterval_iff_chebyshev (k := k) (by norm_num : (0 : ℝ) < 1) hM.1 hc hcd
    have hu : (1 + M ε) / (M ε - 1) = (M ε + 1) / (M ε - 1) := by ring
    have hv : ((1 + ε) + (1 - ε)) / ((1 + ε) - (1 - ε)) = 1 / ε := by
      have h1 : (1 + ε) + (1 - ε) = 2 * 1 := by ring
      have h2 : (1 + ε) - (1 - ε) = 2 * ε := by ring
      rw [h1, h2, mul_div_mul_left 1 ε (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [hu, hv] using hiff
  refine ⟨hQ1, hQ2, ?_, ?_⟩
  · -- Part 3: Unboundedness of required degree in Q1 as ε → 1⁻
    intro D
    set B : ℝ := (Polynomial.Chebyshev.T ℝ (D : ℤ)).eval 2
    have hB_ge1 : 1 ≤ B := chebyshev_eval_ge_one D (by norm_num)
    set δ : ℝ := 1 / (16 * (B + 1))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      simp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine ⟨max (1 / 2) (1 - δ), ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩, ?_⟩
    intro ε hε
    have hε_mem : ε ∈ Set.Ico ((1 : ℝ) / 2) 1 := ⟨le_trans (le_max_left _ _) hε.1, hε.2⟩
    rw [hQ1 ε hε_mem D]
    push Not
    have hM := M_props hε_mem
    have h1ε_ge1 : 1 ≤ 1 / ε := by
      rw [one_le_div (by linarith [hε_mem.1])]
      exact hε_mem.2.le
    have h1ε_le2 : 1 / ε ≤ 2 := by
      rw [div_le_iff₀ (by linarith [hε_mem.1])]
      linarith [hε_mem.1]
    have hT_le_B : (Polynomial.Chebyshev.T ℝ (D : ℤ)).eval (1 / ε) ≤ B :=
      chebyshev_eval_mono D h1ε_ge1 h1ε_le2
    have hMsub_pos : 0 < M ε - 1 := sub_pos.mpr hM.1
    have hMsub_le : M ε - 1 ≤ 32 * (1 - ε) := by
      rw [hM.2.2]
      have hden_ge : (1 : ℝ) / 4 ≤ (3 * ε - 1) ^ 2 := by nlinarith [hε_mem.1]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hε_mem.1, hε_mem.2]
    have h1sub_le : 1 - ε ≤ δ := by
      have : 1 - δ ≤ ε := le_trans (le_max_right _ _) hε.1
      linarith
    have hMsub_le2 : M ε - 1 ≤ 2 / (B + 1) := by
      calc M ε - 1 ≤ 32 * (1 - ε) := hMsub_le
        _ ≤ 32 * δ := by linarith
        _ = 2 / (B + 1) := by simp only [δ]; field_simp; ring
    have hrhs_gt : B + 1 < (M ε + 1) / (M ε - 1) := by
      rw [lt_div_iff₀ hMsub_pos]
      have hprod : (B + 1) * (M ε - 1) ≤ 2 := by
        calc (B + 1) * (M ε - 1) ≤ (B + 1) * (2 / (B + 1)) :=
              mul_le_mul_of_nonneg_left hMsub_le2 (by linarith)
          _ = 2 := by field_simp
      linarith [hM.1]
    linarith
  · -- Part 4: Uniform degree ≤ 2 in Q2, and degree ≤ 1 iff 3/5 ≤ ε
    intro ε hε
    have hM := M_props hε
    have hMsub_pos : 0 < M ε - 1 := sub_pos.mpr hM.1
    constructor
    · rw [hQ2 ε hε 2]
      have hT2 : (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval ((M ε + 1) / (M ε - 1)) =
          2 * ((M ε + 1) / (M ε - 1)) ^ 2 - 1 := by
        change (Polynomial.Chebyshev.T ℝ 2).eval ((M ε + 1) / (M ε - 1)) = _
        rw [Polynomial.Chebyshev.T_two]
        simp
      rw [hT2]
      have hu_ge : (5 : ℝ) / 4 ≤ (M ε + 1) / (M ε - 1) := by
        rw [div_le_div_iff₀ (by norm_num) hMsub_pos]
        linarith [hM.2.1]
      have h1ε_le2 : 1 / ε ≤ 2 := by
        rw [div_le_iff₀ (by linarith [hε.1])]
        linarith [hε.1]
      nlinarith
    · rw [hQ2 ε hε 1]
      have hT1 : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval ((M ε + 1) / (M ε - 1)) =
          (M ε + 1) / (M ε - 1) := by
        change (Polynomial.Chebyshev.T ℝ 1).eval ((M ε + 1) / (M ε - 1)) = _
        rw [Polynomial.Chebyshev.T_one]
        simp
      rw [hT1]
      have hε_pos : 0 < ε := by linarith [hε.1]
      have hden_pos : 0 < (3 * ε - 1) ^ 2 := by
        have : 0 < 3 * ε - 1 := by linarith [hε.1]
        positivity
      rw [ge_iff_le, div_le_div_iff₀ hε_pos hMsub_pos]
      have hident : (M ε + 1) * ε - 1 * (M ε - 1) =
          (1 + ε) * (2 * ε * (5 * ε - 3)) / (3 * ε - 1) ^ 2 := by
        simp only [M]
        rw [div_pow, eq_div_iff (ne_of_gt hden_pos)]
        have hden2 : (3 * ε - 1) ^ 2 ≠ 0 := ne_of_gt hden_pos
        calc (((1 + ε) ^ 2 / (3 * ε - 1) ^ 2 + 1) * ε -
              1 * ((1 + ε) ^ 2 / (3 * ε - 1) ^ 2 - 1)) * (3 * ε - 1) ^ 2
            = ((1 + ε) ^ 2 / (3 * ε - 1) ^ 2 * (3 * ε - 1) ^ 2) * (ε - 1) +
              (ε + 1) * (3 * ε - 1) ^ 2 := by ring
          _ = (1 + ε) ^ 2 * (ε - 1) + (ε + 1) * (3 * ε - 1) ^ 2 := by rw [div_mul_cancel₀ _ hden2]
          _ = (1 + ε) * (2 * ε * (5 * ε - 3)) := by ring
      constructor
      · intro hle
        have hnonneg : 0 ≤ (1 + ε) * (2 * ε * (5 * ε - 3)) / (3 * ε - 1) ^ 2 := by linarith
        have hnum : 0 ≤ (1 + ε) * (2 * ε * (5 * ε - 3)) := by
          by_contra hneg
          push Not at hneg
          have : (1 + ε) * (2 * ε * (5 * ε - 3)) / (3 * ε - 1) ^ 2 < 0 :=
            div_neg_of_neg_of_pos hneg hden_pos
          linarith
        nlinarith [hε.1]
      · intro h35
        have hnonneg : 0 ≤ (1 + ε) * (2 * ε * (5 * ε - 3)) / (3 * ε - 1) ^ 2 := by
          apply div_nonneg
          · nlinarith [hε.1]
          · exact hden_pos.le
        linarith
