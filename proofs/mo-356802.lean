import OMAStatements.S_mo_356802
import Mathlib
namespace OMA.P356802
open OMA.S_mo_356802

noncomputable def hh (p p' : ℕ) : ℝ := if p' = p then 0 else 1 / ((p : ℝ) - p') ^ 2

lemma hh_nonneg (p p' : ℕ) : 0 ≤ hh p p' := by
  unfold hh; split_ifs <;> positivity

lemma aux (k : ℝ) (hk : 1 ≤ k) : 1 / k ^ 2 ≤ 2 / k - 2 / (k + 1) := by
  have h0 : 0 < k := by linarith
  rw [div_sub_div _ _ (ne_of_gt h0) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

noncomputable def Phi (p x : ℕ) : ℝ :=
  if x ≤ p then 2 / ((p : ℝ) - x + 1) else 4 - 2 / ((x : ℝ) - p)

lemma step (p p' : ℕ) : hh p p' ≤ Phi p (p' + 1) - Phi p p' := by
  unfold hh Phi
  rcases lt_trichotomy p' p with hlt | heq | hgt
  · have h1 : p' + 1 ≤ p := hlt
    rw [if_neg (by omega), if_pos h1, if_pos hlt.le]
    have hk : (1 : ℝ) ≤ (p : ℝ) - p' := by
      have : ((p' : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast h1
      linarith
    have e1 : (p : ℝ) - ((p' + 1 : ℕ) : ℝ) + 1 = (p : ℝ) - p' := by push_cast; ring
    have e2 : (p : ℝ) - p' + 1 = ((p : ℝ) - p') + 1 := rfl
    rw [e1]
    exact aux _ hk
  · subst heq
    rw [if_pos rfl, if_neg (by omega), if_pos le_rfl]
    have e1 : ((p' + 1 : ℕ) : ℝ) - p' = 1 := by push_cast; ring
    rw [e1]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hk : (1 : ℝ) ≤ (p' : ℝ) - p := by
      have : ((p : ℕ) : ℝ) + 1 ≤ p' := by exact_mod_cast hgt
      linarith
    have e1 : ((p' + 1 : ℕ) : ℝ) - p = ((p' : ℝ) - p) + 1 := by push_cast; ring
    have e2 : ((p : ℝ) - p') ^ 2 = ((p' : ℝ) - p) ^ 2 := by ring
    rw [e1, e2]
    have := aux _ hk
    linarith

lemma sum_hh (p m : ℕ) : ∑ p' ∈ Finset.range m, hh p p' ≤ 4 := by
  have h1 : ∑ p' ∈ Finset.range m, hh p p' ≤
      ∑ p' ∈ Finset.range m, (Phi p (p' + 1) - Phi p p') :=
    Finset.sum_le_sum (fun i _ => step p i)
  rw [Finset.sum_range_sub (Phi p)] at h1
  have h2 : Phi p m ≤ 4 := by
    unfold Phi; split_ifs with h
    · have : (1 : ℝ) ≤ (p : ℝ) - m + 1 := by
        have : (m : ℝ) ≤ p := by exact_mod_cast h
        linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    · have : (0 : ℝ) < (m : ℝ) - p := by
        have : (p : ℝ) < m := by exact_mod_cast (not_le.mp h)
        linarith
      have : 0 ≤ 2 / ((m : ℝ) - p) := by positivity
      linarith
  have h3 : 0 ≤ Phi p 0 := by
    unfold Phi; rw [if_pos (Nat.zero_le _), Nat.cast_zero, sub_zero]; positivity
  linarith

lemma sum_hh_fin (p m : ℕ) : ∑ p' : Fin m, hh p p'.val ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => hh p i) m]
  exact sum_hh p m

noncomputable def pt (a : ℝ) {m : ℕ} (u : Fin m × Fin m) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * (u.1.val : ℝ), a * (u.2.val : ℝ)]

lemma pt_dist (a : ℝ) {m : ℕ} (u v : Fin m × Fin m) :
    ‖pt a u - pt a v‖ ^ 2 =
      a ^ 2 * (((u.1.val : ℝ) - v.1.val) ^ 2 + ((u.2.val : ℝ) - v.2.val) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [pt]
  ring

lemma pt_norm (a : ℝ) {m : ℕ} (u : Fin m × Fin m) :
    ‖pt a u‖ ^ 2 = a ^ 2 * ((u.1.val : ℝ) ^ 2 + (u.2.val : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [pt]
  ring

lemma pair_bound (a : ℝ) (ha : 0 < a) {m : ℕ} (u v : Fin m × Fin m) (huv : u ≠ v) :
    (‖pt a u - pt a v‖ ^ 2)⁻¹ ≤ (1 / a ^ 2) * (hh u.1.val v.1.val + hh u.2.val v.2.val) := by
  rw [pt_dist]
  have ha2 : 0 < a ^ 2 := by positivity
  by_cases h1 : v.1.val = u.1.val
  · have h2 : v.2.val ≠ u.2.val := by
      intro h2; apply huv; exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    have hd : ((u.2.val : ℝ) - v.2.val) ≠ 0 := by
      intro h; apply h2; exact_mod_cast (sub_eq_zero.mp h).symm
    have hd2 : 0 < ((u.2.val : ℝ) - v.2.val) ^ 2 := by positivity
    unfold hh
    rw [if_pos h1, if_neg h2, h1, sub_self]
    rw [show (0 : ℝ) ^ 2 + ((u.2.val : ℝ) - v.2.val) ^ 2 = ((u.2.val : ℝ) - v.2.val) ^ 2 by ring]
    rw [mul_inv, zero_add, one_div, one_div]
  · have hd : ((u.1.val : ℝ) - v.1.val) ≠ 0 := by
      intro h; apply h1; exact_mod_cast (sub_eq_zero.mp h).symm
    have hd2 : 0 < ((u.1.val : ℝ) - v.1.val) ^ 2 := by positivity
    have hq := hh_nonneg u.2.val v.2.val
    have : hh u.1.val v.1.val = 1 / ((u.1.val : ℝ) - v.1.val) ^ 2 := by
      unfold hh; rw [if_neg h1]
    rw [this]
    have hle : (a ^ 2 * (((u.1.val : ℝ) - v.1.val) ^ 2 + ((u.2.val : ℝ) - v.2.val) ^ 2))⁻¹
        ≤ (a ^ 2 * ((u.1.val : ℝ) - v.1.val) ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have : 0 ≤ ((u.2.val : ℝ) - v.2.val) ^ 2 := sq_nonneg _
      nlinarith
    refine hle.trans ?_
    rw [mul_inv, one_div, one_div, mul_add]
    have : 0 ≤ (a ^ 2)⁻¹ * hh u.2.val v.2.val := by positivity
    linarith

lemma sol : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  obtain ⟨s, hs⟩ := exists_nat_gt (max (N₀ : ℝ) (5 / c))
  have hs1 : (N₀ : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : 5 / c < s := lt_of_le_of_lt (le_max_right _ _) hs
  have hspos : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) hs2
  have hsN : 0 < s := by exact_mod_cast hspos
  set m := s * s with hm
  set a : ℝ := 3 / s with ha
  have hapos : 0 < a := by positivity
  let e := (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m))
  let x : Fin (m * m) → EuclideanSpace ℝ (Fin 2) := fun k => pt a (e.symm k)
  have hmR : (m : ℝ) = (s : ℝ) * s := by rw [hm]; push_cast; ring
  have hNR : ((m * m : ℕ) : ℝ) = (s : ℝ) ^ 4 := by push_cast; rw [hmR]; ring
  have hNge : N₀ ≤ m * m := by
    have h1 : N₀ < s := by exact_mod_cast hs1
    have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hsN hsN
    calc N₀ ≤ s := h1.le
      _ ≤ s * s := Nat.le_mul_of_pos_right s hsN
      _ = m := hm.symm
      _ ≤ m * m := Nat.le_mul_of_pos_right m hm0
  have hinj : Function.Injective x := by
    intro k k' hkk
    by_contra hne
    have hne' : e.symm k ≠ e.symm k' := fun h' => hne (e.symm.injective h')
    have hb := pair_bound a hapos (e.symm k) (e.symm k') hne'
    have h0 : ‖pt a (e.symm k) - pt a (e.symm k')‖ = 0 := by
      have : x k - x k' = 0 := sub_eq_zero.mpr hkk
      simpa [x] using this
    rw [h0] at hb
    -- (0^2)⁻¹ = 0 does not contradict; use the distance formula instead
    have hd := pt_dist a (e.symm k) (e.symm k')
    rw [h0] at hd
    have hpos : 0 < a ^ 2 * ((((e.symm k).1.val : ℝ) - (e.symm k').1.val) ^ 2 +
        (((e.symm k).2.val : ℝ) - (e.symm k').2.val) ^ 2) := by
      apply mul_pos (by positivity)
      by_cases h1 : (e.symm k).1.val = (e.symm k').1.val
      · have h2 : (e.symm k).2.val ≠ (e.symm k').2.val := by
          intro h2; exact hne' (Prod.ext (Fin.ext h1) (Fin.ext h2))
        have : ((e.symm k).2.val : ℝ) - (e.symm k').2.val ≠ 0 := by
          intro h; apply h2; exact_mod_cast sub_eq_zero.mp h
        have := sq_pos_of_ne_zero this
        nlinarith [sq_nonneg (((e.symm k).1.val : ℝ) - (e.symm k').1.val)]
      · have : ((e.symm k).1.val : ℝ) - (e.symm k').1.val ≠ 0 := by
          intro h; apply h1; exact_mod_cast sub_eq_zero.mp h
        have := sq_pos_of_ne_zero this
        nlinarith [sq_nonneg (((e.symm k).2.val : ℝ) - (e.symm k').2.val)]
    rw [← hd] at hpos
    norm_num at hpos
  -- row bound
  have hrow : ∀ i : Fin (m * m),
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤ 8 * m / a ^ 2 := by
    intro i
    have hB : ∀ j, 0 ≤ (1 / a ^ 2) * (hh (e.symm i).1.val (e.symm j).1.val +
        hh (e.symm i).2.val (e.symm j).2.val) := fun j => by
      have := hh_nonneg (e.symm i).1.val (e.symm j).1.val
      have := hh_nonneg (e.symm i).2.val (e.symm j).2.val
      positivity
    calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
        ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (1 / a ^ 2) *
            (hh (e.symm i).1.val (e.symm j).1.val + hh (e.symm i).2.val (e.symm j).2.val) := by
          apply Finset.sum_le_sum
          intro j hj
          have hji : j ≠ i := (Finset.mem_filter.mp hj).2
          exact pair_bound a hapos _ _ (fun h' => hji (e.symm.injective h'.symm))
      _ ≤ ∑ j, (1 / a ^ 2) *
            (hh (e.symm i).1.val (e.symm j).1.val + hh (e.symm i).2.val (e.symm j).2.val) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => hB j)
      _ = ∑ v : Fin m × Fin m, (1 / a ^ 2) *
            (hh (e.symm i).1.val v.1.val + hh (e.symm i).2.val v.2.val) := by
          rw [← e.sum_comp]; simp
      _ = (1 / a ^ 2) * ((m : ℝ) * ∑ p' : Fin m, hh (e.symm i).1.val p'.val +
            (m : ℝ) * ∑ q' : Fin m, hh (e.symm i).2.val q'.val) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
      _ ≤ (1 / a ^ 2) * ((m : ℝ) * 4 + (m : ℝ) * 4) := by
          gcongr
          · exact sum_hh_fin _ m
          · exact sum_hh_fin _ m
      _ = 8 * m / a ^ 2 := by ring
  have hF : F x ≤ 1 := by
    unfold F
    have hsum : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
        ≤ ((m * m : ℕ) : ℝ) * (8 * m / a ^ 2) := by
      calc _ ≤ ∑ _i : Fin (m * m), 8 * (m : ℝ) / a ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)
        _ = _ := by simp
    have hN2 : (0 : ℝ) < ((m * m : ℕ) : ℝ) ^ 2 := by rw [hNR]; positivity
    rw [one_div, inv_mul_le_iff₀ hN2, mul_one]
    refine hsum.trans ?_
    rw [hNR, hmR, ha]
    field_simp
    have : (1 : ℝ) ≤ s := by exact_mod_cast hsN
    nlinarith [pow_pos hspos 8, pow_pos hspos 6, pow_pos hspos 7]
  have hge := h (m * m) hNge x hinj hF
  -- confNorm is small
  have hnorm : ∑ i, ‖x i‖ ^ 2 ≤ ((m * m : ℕ) : ℝ) * (a ^ 2 * (2 * (m : ℝ) ^ 2)) := by
    calc _ ≤ ∑ _i : Fin (m * m), a ^ 2 * (2 * (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [x]
          rw [pt_norm]
          have h1 : ((e.symm i).1.val : ℝ) ≤ m := by exact_mod_cast (e.symm i).1.isLt.le
          have h2 : ((e.symm i).2.val : ℝ) ≤ m := by exact_mod_cast (e.symm i).2.isLt.le
          have h3 : (0 : ℝ) ≤ (e.symm i).1.val := by positivity
          have h4 : (0 : ℝ) ≤ (e.symm i).2.val := by positivity
          gcongr
          nlinarith
      _ = _ := by simp
  have hlt : confNorm x < c * ((m * m : ℕ) : ℝ) := by
    unfold confNorm
    rw [Real.sqrt_lt' (by rw [hNR]; positivity)]
    refine lt_of_le_of_lt hnorm ?_
    rw [hNR, hmR, ha]
    have hcs : 5 < c * s := by rw [div_lt_iff₀ hc] at hs2; linarith
    field_simp
    have hcs2 : 25 < (c * s) ^ 2 := by nlinarith
    have : 0 < (s : ℝ) ^ 6 := by positivity
    nlinarith
  linarith

end OMA.P356802

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := OMA.P356802.sol
