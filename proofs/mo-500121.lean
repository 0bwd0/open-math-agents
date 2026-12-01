import OMAStatements.S_mo_500121

open OMA.S_mo_500121
open scoped BigOperators

section Helpers

private noncomputable def mk3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[simp] private lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] private lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] private lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

private noncomputable def dot3 (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, u i * v i

private lemma dot3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot3, Fin.sum_univ_three]

private lemma norm_sq_eq_dot3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = dot3 v v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dot3, Real.norm_eq_abs, sq]

private lemma dot3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp [dot3_eq]; ring

private lemma dot3_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp [dot3_eq]; ring

private lemma dot3_continuous (a : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 3) => dot3 a v) := by
  unfold dot3
  fun_prop

private lemma dot3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp [dot3_eq]; ring

private lemma dot3_smul_right (u v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    dot3 u (r • v) = r * dot3 u v := by
  simp [dot3_eq]; ring

private lemma dot3_smul_left (u v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    dot3 (r • u) v = r * dot3 u v := by
  simp [dot3_eq]; ring

private lemma dot3_comm (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 u v = dot3 v u := by
  simp [dot3_eq]; ring

private lemma dot3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    dot3 u (-v) = -dot3 u v := by
  simp [dot3_eq]; ring

private lemma cross_identity (a b r : EuclideanSpace ℝ (Fin 3)) :
    let c := mk3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)
    (dot3 a r) ^ 2 * dot3 b b + (dot3 b r) ^ 2 * dot3 a a -
        2 * dot3 a r * dot3 b r * dot3 a b + (dot3 c r) ^ 2 =
      (dot3 a a * dot3 b b - (dot3 a b) ^ 2) * dot3 r r := by
  simp [dot3_eq]
  ring

private noncomputable def gFun (z x y : ℝ) : ℝ :=
  z ^ 2 + x ^ 2 + y ^ 2 + Real.sqrt (x ^ 2 + y ^ 4)

private lemma gFun_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => gFun p.1 p.2.1 p.2.2) := by
  unfold gFun
  fun_prop

private lemma gFun_convex_bound (z₁ x₁ y₁ z₂ x₂ y₂ a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gFun (a * z₁ + b * z₂) (a * x₁ + b * x₂) (a * y₁ + b * y₂) ≤
      a * gFun z₁ x₁ y₁ + b * gFun z₂ x₂ y₂ -
        a * b * ((z₁ - z₂) ^ 2 + (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  set z := a * z₁ + b * z₂
  set x := a * x₁ + b * x₂
  set y := a * y₁ + b * y₂
  have hz : z ^ 2 = a * z₁ ^ 2 + b * z₂ ^ 2 - a * b * (z₁ - z₂) ^ 2 := by
    have : b = 1 - a := by linarith
    subst this; dsimp [z]; ring
  have hx : x ^ 2 = a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * (x₁ - x₂) ^ 2 := by
    have : b = 1 - a := by linarith
    subst this; dsimp [x]; ring
  have hy : y ^ 2 = a * y₁ ^ 2 + b * y₂ ^ 2 - a * b * (y₁ - y₂) ^ 2 := by
    have : b = 1 - a := by linarith
    subst this; dsimp [y]; ring
  have hsqrt : Real.sqrt (x ^ 2 + y ^ 4) ≤
      a * Real.sqrt (x₁ ^ 2 + y₁ ^ 4) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 4) := by
    by_cases hxy : x ^ 2 + y ^ 4 = 0
    · rw [hxy, Real.sqrt_zero]
      positivity
    · have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 4) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hxy))
      set r := Real.sqrt (x ^ 2 + y ^ 4)
      set α := x / r
      set β := y ^ 2 / r
      have hr2 : r ^ 2 = x ^ 2 + y ^ 4 := Real.sq_sqrt (by positivity)
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        dsimp [α, β]
        have hy4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
        rw [div_pow, div_pow, ← add_div, hy4, ← hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
      have hβ_nn : 0 ≤ β := by positivity
      have hcs : ∀ x' y' : ℝ, α * x' + β * y' ^ 2 ≤ Real.sqrt (x' ^ 2 + y' ^ 4) := by
        intro x' y'
        by_cases hnonneg : α * x' + β * y' ^ 2 ≤ 0
        · exact hnonneg.trans (Real.sqrt_nonneg _)
        · push Not at hnonneg
          refine Real.le_sqrt_of_sq_le ?_
          have hsq : (α * x' + β * y' ^ 2) ^ 2 ≤ (α ^ 2 + β ^ 2) * (x' ^ 2 + y' ^ 4) := by
            nlinarith [sq_nonneg (α * y' ^ 2 - β * x')]
          rwa [hαβ, one_mul] at hsq
      have hlin : r = α * x + β * y ^ 2 := by
        dsimp [α, β]
        field_simp [hr_pos.ne']
        nlinarith [hr2]
      have hy2_conv : y ^ 2 ≤ a * y₁ ^ 2 + b * y₂ ^ 2 := by
        nlinarith [hy, sq_nonneg (y₁ - y₂), mul_nonneg ha hb]
      calc r = α * (a * x₁ + b * x₂) + β * y ^ 2 := hlin
        _ ≤ α * (a * x₁ + b * x₂) + β * (a * y₁ ^ 2 + b * y₂ ^ 2) := by gcongr
        _ = a * (α * x₁ + β * y₁ ^ 2) + b * (α * x₂ + β * y₂ ^ 2) := by ring
        _ ≤ a * Real.sqrt (x₁ ^ 2 + y₁ ^ 4) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 4) := by
            gcongr
            · exact hcs x₁ y₁
            · exact hcs x₂ y₂
  unfold gFun
  linarith

private lemma quad_roots_finite (a b c : ℝ) (hnonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {t : ℝ | a + b * t + c * t ^ 2 = 0}.Finite := by
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun h => hnonzero ⟨h, rfl, rfl⟩
      convert Set.finite_empty
      ext t
      simp [ha]
    · refine (Set.finite_singleton (-a / b)).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq, zero_mul, add_zero] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [hb]
      linarith
  · set d := b ^ 2 - 4 * a * c
    refine ((Set.finite_singleton ((-b - Real.sqrt d) / (2 * c))).insert
      ((-b + Real.sqrt d) / (2 * c))).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hd : (2 * c * t + b) ^ 2 = d := by
      dsimp [d]
      linear_combination (4 * c) * ht
    have hd_nn : 0 ≤ d := hd ▸ sq_nonneg _
    have hsqrt : (2 * c * t + b) ^ 2 = (Real.sqrt d) ^ 2 := by
      rw [hd, Real.sq_sqrt hd_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt with h | h
    · left
      field_simp [hc]
      linarith
    · right
      simp only [Set.mem_singleton_iff]
      field_simp [hc]
      linarith

private lemma norm_sub_smul_sq (v n : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    ‖v - r • n‖ ^ 2 = ‖v‖ ^ 2 - 2 * r * dot3 n v + r ^ 2 * ‖n‖ ^ 2 := by
  rw [norm_sq_eq_dot3, norm_sq_eq_dot3, norm_sq_eq_dot3]
  simp only [dot3_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma norm_add_smul_sq (v n : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    ‖v + r • n‖ ^ 2 = ‖v‖ ^ 2 + 2 * r * dot3 n v + r ^ 2 * ‖n‖ ^ 2 := by
  rw [norm_sq_eq_dot3, norm_sq_eq_dot3, norm_sq_eq_dot3]
  simp only [dot3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma decomp_of_orthonormal (e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (he₁ : e₁ = mk3 (e₂ 1 * e₀ 2 - e₂ 2 * e₀ 1) (e₂ 2 * e₀ 0 - e₂ 0 * e₀ 2)
      (e₂ 0 * e₀ 1 - e₂ 1 * e₀ 0))
    (hdot00 : dot3 e₀ e₀ = 1) (hdot11 : dot3 e₁ e₁ = 1) (hdot22 : dot3 e₂ e₂ = 1)
    (hdot01 : dot3 e₀ e₁ = 0) (hdot02 : dot3 e₀ e₂ = 0) (hdot12 : dot3 e₁ e₂ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = dot3 e₀ v • e₀ + dot3 e₁ v • e₁ + dot3 e₂ v • e₂ := by
  have hdot10 : dot3 e₁ e₀ = 0 := by rw [dot3_comm, hdot01]
  have hdot20 : dot3 e₂ e₀ = 0 := by rw [dot3_comm, hdot02]
  have hdot21 : dot3 e₂ e₁ = 0 := by rw [dot3_comm, hdot12]
  set r := v - (dot3 e₀ v • e₀ + dot3 e₁ v • e₁ + dot3 e₂ v • e₂)
  have hr0 : dot3 e₀ r = 0 := by
    dsimp [r]
    rw [dot3_sub_right, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right,
      dot3_smul_right, hdot00, hdot01, hdot02]
    ring
  have hr1 : dot3 e₁ r = 0 := by
    dsimp [r]
    rw [dot3_sub_right, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right,
      dot3_smul_right, hdot10, hdot11, hdot12]
    ring
  have hr2 : dot3 e₂ r = 0 := by
    dsimp [r]
    rw [dot3_sub_right, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right,
      dot3_smul_right, hdot20, hdot21, hdot22]
    ring
  have hcross := cross_identity e₂ e₀ r
  have hdot_rr : dot3 r r = 0 := by
    dsimp only at hcross
    rw [← he₁, hr0, hr1, hr2, hdot00, hdot22, hdot20] at hcross
    linarith
  have hr_norm : ‖r‖ = 0 := by
    have : ‖r‖ ^ 2 = 0 := by rw [norm_sq_eq_dot3, hdot_rr]
    nlinarith [norm_nonneg r]
  exact sub_eq_zero.mp (norm_eq_zero.mp hr_norm)

private lemma hasDerivAt_aff (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  have h : HasDerivAt (fun t : ℝ => a + t * b) (0 + 1 * b) 0 :=
    (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_gFun_line (z₀ x₀ y₀ wz wx wy : ℝ) (hxy : x₀ ^ 2 + y₀ ^ 4 ≠ 0) :
    HasDerivAt (fun t : ℝ => gFun (z₀ + t * wz) (x₀ + t * wx) (y₀ + t * wy))
      (2 * z₀ * wz + 2 * x₀ * wx + 2 * y₀ * wy +
        (2 * x₀ * wx + 4 * y₀ ^ 3 * wy) / (2 * Real.sqrt (x₀ ^ 2 + y₀ ^ 4))) 0 := by
  have hz : HasDerivAt (fun t : ℝ => (z₀ + t * wz) ^ 2) (2 * z₀ * wz) 0 := by
    have h := (hasDerivAt_aff z₀ wz).pow 2
    exact h.congr_deriv (by ring)
  have hx : HasDerivAt (fun t : ℝ => (x₀ + t * wx) ^ 2) (2 * x₀ * wx) 0 := by
    have h := (hasDerivAt_aff x₀ wx).pow 2
    exact h.congr_deriv (by ring)
  have hy2 : HasDerivAt (fun t : ℝ => (y₀ + t * wy) ^ 2) (2 * y₀ * wy) 0 := by
    have h := (hasDerivAt_aff y₀ wy).pow 2
    exact h.congr_deriv (by ring)
  have hy4 : HasDerivAt (fun t : ℝ => (y₀ + t * wy) ^ 4) (4 * y₀ ^ 3 * wy) 0 := by
    have h := (hasDerivAt_aff y₀ wy).pow 4
    exact h.congr_deriv (by ring)
  have hrad : HasDerivAt (fun t : ℝ => (x₀ + t * wx) ^ 2 + (y₀ + t * wy) ^ 4)
      (2 * x₀ * wx + 4 * y₀ ^ 3 * wy) 0 := hx.add hy4
  have hrad0 : (x₀ + 0 * wx) ^ 2 + (y₀ + 0 * wy) ^ 4 ≠ 0 := by
    simpa using hxy
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt ((x₀ + t * wx) ^ 2 + (y₀ + t * wy) ^ 4))
      ((2 * x₀ * wx + 4 * y₀ ^ 3 * wy) / (2 * Real.sqrt (x₀ ^ 2 + y₀ ^ 4))) 0 := by
    have h := hrad.sqrt hrad0
    simpa only [zero_mul, add_zero] using h
  exact ((hz.add hx).add hy2).add hsqrt

private lemma unit_collinear_of_normal_cone (n v : EuclideanSpace ℝ (Fin 3))
    (hn_ne : n ≠ 0) (hv_norm : ‖v‖ = 1)
    (hcone : ∀ w : EuclideanSpace ℝ (Fin 3), dot3 n w < 0 → dot3 v w ≤ 0) :
    v = (‖n‖⁻¹) • n ∨ v = -((‖n‖⁻¹) • n) := by
  have hker : ∀ w : EuclideanSpace ℝ (Fin 3), dot3 n w = 0 → dot3 v w = 0 := by
    intro w hnw0
    have hle0 : dot3 v w ≤ 0 := by
      by_contra hgt
      push Not at hgt
      set ε : ℝ := dot3 v w / (2 * (|dot3 v n| + 1))
      have hε_pos : 0 < ε := by positivity
      have hn_neg : dot3 n (w - ε • n) < 0 := by
        rw [dot3_sub_right, dot3_smul_right, hnw0, ← norm_sq_eq_dot3]
        have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have hprod : 0 < ε * ‖n‖ ^ 2 := by positivity
        linarith only [hprod]
      have hv_le := hcone (w - ε • n) hn_neg
      rw [dot3_sub_right, dot3_smul_right] at hv_le
      have hbound : ε * dot3 v n ≤ ε * |dot3 v n| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have hbound2 : ε * |dot3 v n| < dot3 v w := by
        dsimp [ε]
        calc (dot3 v w / (2 * (|dot3 v n| + 1))) * |dot3 v n|
            < (dot3 v w / (2 * (|dot3 v n| + 1))) * (2 * (|dot3 v n| + 1)) := by
              gcongr; linarith only [abs_nonneg (dot3 v n)]
          _ = dot3 v w := div_mul_cancel₀ _ (by positivity)
      linarith only [hv_le, hbound, hbound2]
    have hge0 : 0 ≤ dot3 v w := by
      have hnw_neg : dot3 n (-w) = 0 := by rw [dot3_neg_right, hnw0, neg_zero]
      have hle_neg : dot3 v (-w) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        set ε : ℝ := dot3 v (-w) / (2 * (|dot3 v n| + 1))
        have hε_pos : 0 < ε := by positivity
        have hn_neg : dot3 n (-w - ε • n) < 0 := by
          rw [dot3_sub_right, dot3_smul_right, hnw_neg, ← norm_sq_eq_dot3]
          have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
          have hprod : 0 < ε * ‖n‖ ^ 2 := by positivity
          linarith only [hprod]
        have hv_le := hcone (-w - ε • n) hn_neg
        rw [dot3_sub_right, dot3_smul_right] at hv_le
        have hbound : ε * dot3 v n ≤ ε * |dot3 v n| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        have hbound2 : ε * |dot3 v n| < dot3 v (-w) := by
          dsimp [ε]
          calc (dot3 v (-w) / (2 * (|dot3 v n| + 1))) * |dot3 v n|
              < (dot3 v (-w) / (2 * (|dot3 v n| + 1))) * (2 * (|dot3 v n| + 1)) := by
                gcongr; linarith only [abs_nonneg (dot3 v n)]
            _ = dot3 v (-w) := div_mul_cancel₀ _ (by positivity)
        linarith only [hv_le, hbound, hbound2]
      rw [dot3_neg_right] at hle_neg
      linarith only [hle_neg]
    linarith only [hle0, hge0]
  let w : EuclideanSpace ℝ (Fin 3) := (dot3 n n) • v - (dot3 n v) • n
  have hnw : dot3 n w = 0 := by
    dsimp [w]
    rw [dot3_sub_right, dot3_smul_right, dot3_smul_right]
    ring
  have hvw : dot3 v w = 0 := hker w hnw
  have hvw' : dot3 n n * dot3 v v - (dot3 n v) ^ 2 = 0 := by
    have hcalc : dot3 v w = dot3 n n * dot3 v v - (dot3 n v) ^ 2 := by
      dsimp [w]
      rw [dot3_sub_right, dot3_smul_right, dot3_smul_right, dot3_comm v n]
      ring
    linarith only [hvw, hcalc]
  have hcs_eq : (dot3 n v) ^ 2 = ‖n‖ ^ 2 := by
    rw [← norm_sq_eq_dot3 n, ← norm_sq_eq_dot3 v, hv_norm, one_pow, mul_one] at hvw'
    linarith only [hvw']
  have hc_eq : (dot3 n v / ‖n‖) ^ 2 = 1 := by
    rw [div_pow, hcs_eq, div_self (pow_ne_zero 2 (norm_pos_iff.mpr hn_ne).ne')]
  have hc_cases : dot3 n v = ‖n‖ ∨ dot3 n v = -‖n‖ := by
    have h1 : dot3 n v / ‖n‖ = 1 ∨ dot3 n v / ‖n‖ = -1 := sq_eq_one_iff.mp hc_eq
    rcases h1 with h | h
    · left; exact (div_eq_one_iff_eq (norm_pos_iff.mpr hn_ne).ne').mp h
    · right; field_simp [(norm_pos_iff.mpr hn_ne).ne'] at h; linarith only [h]
  rcases hc_cases with hc | hc
  · left
    have hnorm_diff : ‖v - (‖n‖⁻¹) • n‖ ^ 2 = 0 := by
      rw [norm_sub_smul_sq, hv_norm, one_pow, hc]
      have hn0 : ‖n‖ ≠ 0 := (norm_pos_iff.mpr hn_ne).ne'
      field_simp [hn0]
      ring
    have hzero : ‖v - (‖n‖⁻¹) • n‖ = 0 := by
      nlinarith only [hnorm_diff, norm_nonneg (v - (‖n‖⁻¹) • n)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · right
    have hnorm_diff : ‖v + (‖n‖⁻¹) • n‖ ^ 2 = 0 := by
      rw [norm_add_smul_sq, hv_norm, one_pow, hc]
      have hn0 : ‖n‖ ≠ 0 := (norm_pos_iff.mpr hn_ne).ne'
      field_simp [hn0]
      ring
    have hzero : ‖v + (‖n‖⁻¹) • n‖ = 0 := by
      nlinarith only [hnorm_diff, norm_nonneg (v + (‖n‖⁻¹) • n)]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hzero)

private lemma counterexample_of_orthonormal
    (D : Set (EuclideanSpace ℝ (Fin 3)))
    (hD_unit : ∀ u ∈ D, ‖u‖ = 1)
    (hD_imp : ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → Convex ℝ K →
      (∀ u ∈ D, ∃ x, directionalFace K u = {x} ∧ uniqueSupportingPlane K x u) →
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
        ∀ x, directionalFace K u = {x} → uniqueSupportingPlane K x u)
    (e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3))
    (hdot00 : dot3 e₀ e₀ = 1) (hdot11 : dot3 e₁ e₁ = 1) (hdot22 : dot3 e₂ e₂ = 1)
    (hdot01 : dot3 e₀ e₁ = 0) (hdot02 : dot3 e₀ e₂ = 0) (hdot12 : dot3 e₁ e₂ = 0)
    (hdecomp : ∀ v : EuclideanSpace ℝ (Fin 3),
      v = dot3 e₀ v • e₀ + dot3 e₁ v • e₁ + dot3 e₂ v • e₂)
    (hc₂_ne : ∀ u ∈ D, dot3 e₂ u ≠ 0) : False := by
  have hdot10 : dot3 e₁ e₀ = 0 := by rw [dot3_comm, hdot01]
  have hdot20 : dot3 e₂ e₀ = 0 := by rw [dot3_comm, hdot02]
  have hdot21 : dot3 e₂ e₁ = 0 := by rw [dot3_comm, hdot12]
  have he₀_norm : ‖e₀‖ = 1 := by
    have : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_eq_dot3, hdot00]
    nlinarith [norm_nonneg e₀]
  let c₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => dot3 e₀ v
  let c₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => dot3 e₁ v
  let c₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => dot3 e₂ v
  have hdot_coords : ∀ u v : EuclideanSpace ℝ (Fin 3),
      dot3 u v = c₀ u * c₀ v + c₁ u * c₁ v + c₂ u * c₂ v := by
    intro u v
    conv_lhs => rw [hdecomp u, hdecomp v]
    simp only [c₀, c₁, c₂, dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right,
      hdot00, hdot01, hdot02, hdot10, hdot11, hdot12, hdot20, hdot21, hdot22]
    ring
  have hnorm_coords : ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖v‖ ^ 2 = (c₀ v) ^ 2 + (c₁ v) ^ 2 + (c₂ v) ^ 2 := by
    intro v
    rw [norm_sq_eq_dot3, hdot_coords, sq, sq, sq]
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | gFun (c₀ v) (c₁ v) (c₂ v) ≤ 1}
  have hc₀_cont : Continuous c₀ := dot3_continuous e₀
  have hc₁_cont : Continuous c₁ := dot3_continuous e₁
  have hc₂_cont : Continuous c₂ := dot3_continuous e₂
  have hK_closed : IsClosed K := by
    refine isClosed_le ?_ continuous_const
    exact gFun_continuous.comp (hc₀_cont.prodMk (hc₁_cont.prodMk hc₂_cont))
  have hK_sub_ball : K ⊆ Metric.closedBall 0 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hg : gFun (c₀ v) (c₁ v) (c₂ v) ≤ 1 := hv
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      rw [hnorm_coords]
      have hsr : 0 ≤ Real.sqrt ((c₁ v) ^ 2 + (c₂ v) ^ 4) := Real.sqrt_nonneg _
      unfold gFun at hg
      linarith
    nlinarith [norm_nonneg v]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset hK_closed hK_sub_ball
  have hc_add : ∀ a b : ℝ, ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 3),
      c₀ (a • v₁ + b • v₂) = a * c₀ v₁ + b * c₀ v₂ ∧
      c₁ (a • v₁ + b • v₂) = a * c₁ v₁ + b * c₁ v₂ ∧
      c₂ (a • v₁ + b • v₂) = a * c₂ v₁ + b * c₂ v₂ := by
    intro a b v₁ v₂
    refine ⟨?_, ?_, ?_⟩ <;> simp only [c₀, c₁, c₂, dot3_add_right, dot3_smul_right]
  have hg_conv : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      gFun (c₀ (a • v₁ + b • v₂)) (c₁ (a • v₁ + b • v₂)) (c₂ (a • v₁ + b • v₂)) ≤
        1 - a * b * ‖v₁ - v₂‖ ^ 2 := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    rcases hc_add a b v₁ v₂ with ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    have hbound := gFun_convex_bound (c₀ v₁) (c₁ v₁) (c₂ v₁) (c₀ v₂) (c₁ v₂) (c₂ v₂) a b ha hb hab
    have hdiff : ‖v₁ - v₂‖ ^ 2 = (c₀ v₁ - c₀ v₂) ^ 2 + (c₁ v₁ - c₁ v₂) ^ 2 + (c₂ v₁ - c₂ v₂) ^ 2 := by
      rw [hnorm_coords]
      have hd0 : c₀ (v₁ - v₂) = c₀ v₁ - c₀ v₂ := by simp [c₀, dot3_sub_right]
      have hd1 : c₁ (v₁ - v₂) = c₁ v₁ - c₁ v₂ := by simp [c₁, dot3_sub_right]
      have hd2 : c₂ (v₁ - v₂) = c₂ v₁ - c₂ v₂ := by simp [c₂, dot3_sub_right]
      rw [hd0, hd1, hd2]
    rw [hdiff]
    have hle1 : gFun (c₀ v₁) (c₁ v₁) (c₂ v₁) ≤ 1 := hv₁
    have hle2 : gFun (c₀ v₂) (c₁ v₂) (c₂ v₂) ≤ 1 := hv₂
    nlinarith
  have hK_convex : Convex ℝ K := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hle := hg_conv v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hnn : 0 ≤ a * b * ‖v₁ - v₂‖ ^ 2 := by positivity
    change gFun (c₀ (a • v₁ + b • v₂)) (c₁ (a • v₁ + b • v₂)) (c₂ (a • v₁ + b • v₂)) ≤ 1
    linarith
  have h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K := by
    change gFun (c₀ 0) (c₁ 0) (c₂ 0) ≤ 1
    have hc0_0 : c₀ 0 = 0 := by simp [c₀, dot3_eq]
    have hc1_0 : c₁ 0 = 0 := by simp [c₁, dot3_eq]
    have hc2_0 : c₂ 0 = 0 := by simp [c₂, dot3_eq]
    rw [hc0_0, hc1_0, hc2_0]
    norm_num [gFun]
  have hface_singleton : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
      ∃ x, directionalFace K u = {x} := by
    intro u hu
    have hne : K.Nonempty := ⟨0, h0K⟩
    obtain ⟨x, hxK, hxmax⟩ := hK_compact.exists_isMaxOn hne
      (show Continuous (fun y : EuclideanSpace ℝ (Fin 3) => ∑ i, u i * y i) from by fun_prop).continuousOn
    refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hxK, fun y hy => hxmax hy⟩, ?_⟩⟩
    intro y ⟨hyK, hymax⟩
    by_contra hne_xy
    set m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm_lt : gFun (c₀ m) (c₁ m) (c₂ m) < 1 := by
      have hle := hg_conv x hxK y hyK (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 < (1 / 2 : ℝ) * (1 / 2) * ‖x - y‖ ^ 2 := by
        have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_xy)
        have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hdiff_ne
        positivity
      linarith
    have hcont_g : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => gFun (c₀ v) (c₁ v) (c₂ v)) :=
      gFun_continuous.comp (hc₀_cont.prodMk (hc₁_cont.prodMk hc₂_cont))
    have hcont_t : Continuous (fun t : ℝ => gFun (c₀ (m + t • u)) (c₁ (m + t • u)) (c₂ (m + t • u))) :=
      hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hnhds : ∀ᶠ t in nhds (0 : ℝ),
        gFun (c₀ (m + t • u)) (c₁ (m + t • u)) (c₂ (m + t • u)) < 1 :=
      hcont_t.continuousAt.eventually_lt continuousAt_const (by simpa using hm_lt)
    rw [Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨δ, hδ_pos, hδ⟩
    set t := δ / 2
    have ht_pos : 0 < t := by positivity
    have ht_mem : m + t • u ∈ K :=
      (hδ (by simp [t, abs_of_pos hδ_pos]; linarith only [hδ_pos])).le
    have hdot_le : dot3 u (m + t • u) ≤ dot3 u y := hymax (m + t • u) ht_mem
    have hdot_xy : dot3 u y ≤ dot3 u x := show (∑ i, u i * y i) ≤ ∑ i, u i * x i from hxmax hyK
    have hdot_yx : dot3 u x ≤ dot3 u y := hymax x hxK
    have hdot_m : dot3 u m = dot3 u x := by
      dsimp [m]
      rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
      linarith only [hdot_xy, hdot_yx]
    have hdot_uu : dot3 u u = 1 := by rw [← norm_sq_eq_dot3, hu, one_pow]
    have hdot_mt : dot3 u (m + t • u) = dot3 u m + t * dot3 u u := by
      rw [dot3_add_right, dot3_smul_right]
    rw [hdot_mt, hdot_m, hdot_uu, mul_one] at hdot_le
    linarith only [hdot_le, hdot_xy, ht_pos]
  have hD_sat : ∀ u ∈ D, ∃ x, directionalFace K u = {x} ∧ uniqueSupportingPlane K x u := by
    intro u huD
    have hu_unit := hD_unit u huD
    rcases hface_singleton u hu_unit with ⟨p, hp_face⟩
    refine ⟨p, hp_face, ?_⟩
    have hp_mem : p ∈ directionalFace K u := by rw [hp_face]; exact rfl
    have hpK : p ∈ K := hp_mem.1
    have hp_g1 : gFun (c₀ p) (c₁ p) (c₂ p) = 1 := by
      by_contra hne1
      have hlt : gFun (c₀ p) (c₁ p) (c₂ p) < 1 := lt_of_le_of_ne hpK hne1
      have hcont_g : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => gFun (c₀ v) (c₁ v) (c₂ v)) :=
        gFun_continuous.comp (hc₀_cont.prodMk (hc₁_cont.prodMk hc₂_cont))
      have hcont_t : Continuous (fun t : ℝ => gFun (c₀ (p + t • u)) (c₁ (p + t • u)) (c₂ (p + t • u))) :=
        hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hnhds : ∀ᶠ t in nhds (0 : ℝ),
          gFun (c₀ (p + t • u)) (c₁ (p + t • u)) (c₂ (p + t • u)) < 1 :=
        hcont_t.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      rw [Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨δ, hδ_pos, hδ⟩
      set t := δ / 2
      have ht_pos : 0 < t := by positivity
      have htK : p + t • u ∈ K := (hδ (by simp [t, abs_of_pos hδ_pos]; linarith only [hδ_pos])).le
      have hle := hp_mem.2 (p + t • u) htK
      change dot3 u (p + t • u) ≤ dot3 u p at hle
      rw [dot3_add_right, dot3_smul_right, ← norm_sq_eq_dot3, hu_unit, one_pow, mul_one] at hle
      linarith only [hle, ht_pos]
    have hxy_ne : ¬ (c₁ p = 0 ∧ c₂ p = 0) := by
      rintro ⟨hc1_0, hc2_0⟩
      have hz2 : (c₀ p) ^ 2 = 1 := by
        have := hp_g1
        unfold gFun at this
        rw [hc1_0, hc2_0] at this
        simpa using this
      have hc2u : c₂ u ≠ 0 := hc₂_ne u huD
      set s : ℝ := if 0 < c₂ u then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> simp
      have hs_pos : 0 < s * c₂ u := by
        dsimp [s]
        split_ifs with h
        · simpa using h
        · have hneg : c₂ u < 0 := lt_of_le_of_ne (not_lt.mp h) hc2u
          nlinarith only [hneg]
      set δ : ℝ := min (1 / 2) ((s * c₂ u) / (2 * |c₀ u| + 1))
      have hδ_pos : 0 < δ := by positivity
      set t : ℝ := s * δ
      have ht_sq : t ^ 2 = δ ^ 2 := by
        dsimp [t]
        rw [mul_pow, ← sq_abs s, hs_abs, one_pow, one_mul]
      have ht_le : δ ≤ 1 / 2 := min_le_left _ _
      set q : EuclideanSpace ℝ (Fin 3) := (c₀ p * (1 - 2 * t ^ 2)) • e₀ + t • e₂
      have hq0 : c₀ q = c₀ p * (1 - 2 * t ^ 2) := by
        simp [q, c₀, dot3_add_right, dot3_smul_right, hdot00, hdot02]
      have hq1 : c₁ q = 0 := by
        simp [q, c₁, dot3_add_right, dot3_smul_right, hdot10, hdot12]
      have hq2 : c₂ q = t := by
        simp [q, c₂, dot3_add_right, dot3_smul_right, hdot20, hdot22]
      have hqK : q ∈ K := by
        change gFun (c₀ q) (c₁ q) (c₂ q) ≤ 1
        rw [hq0, hq1, hq2]
        unfold gFun
        rw [zero_pow (by norm_num), zero_add]
        have hsr : Real.sqrt (t ^ 4) = t ^ 2 := by
          have : t ^ 4 = (t ^ 2) ^ 2 := by ring
          rw [this, Real.sqrt_sq (sq_nonneg t)]
        rw [hsr]
        have hquad : (c₀ p * (1 - 2 * t ^ 2)) ^ 2 = (1 - 2 * t ^ 2) ^ 2 := by
          rw [mul_pow, hz2, one_mul]
        rw [hquad]
        have hle1 : 2 * t ^ 2 ≤ 1 := by nlinarith only [ht_sq, ht_le, hδ_pos]
        nlinarith only [sq_nonneg t, hle1]
      have hdot_le : dot3 u q ≤ dot3 u p := hp_mem.2 q hqK
      have hdot_p : dot3 u p = c₀ u * c₀ p := by
        rw [hdot_coords, hc1_0, hc2_0]
        ring
      have hdot_q : dot3 u q = c₀ u * c₀ p * (1 - 2 * t ^ 2) + c₂ u * t := by
        rw [hdot_coords, hq0, hq1, hq2]
        ring
      have hgain : 0 < c₂ u * t - 2 * c₀ u * c₀ p * t ^ 2 := by
        have h1 : c₂ u * t = (s * c₂ u) * δ := by dsimp [t]; ring
        have h2 : |c₀ p| = 1 := by
          nlinarith only [hz2, sq_abs (c₀ p), abs_nonneg (c₀ p)]
        have h3 : 2 * c₀ u * c₀ p * t ^ 2 ≤ 2 * |c₀ u| * δ ^ 2 := by
          rw [ht_sq]
          have habs : c₀ u * c₀ p ≤ |c₀ u| := by
            calc c₀ u * c₀ p ≤ |c₀ u * c₀ p| := le_abs_self _
              _ = |c₀ u| * |c₀ p| := abs_mul _ _
              _ = |c₀ u| := by rw [h2, mul_one]
          nlinarith only [habs, sq_nonneg δ]
        have h4 : δ ≤ (s * c₂ u) / (2 * |c₀ u| + 1) := min_le_right _ _
        have h5 : δ * (2 * |c₀ u| + 1) ≤ s * c₂ u := (le_div_iff₀ (by positivity)).mp h4
        have h6 : 2 * |c₀ u| * δ ^ 2 < (s * c₂ u) * δ := by
          nlinarith only [h5, hδ_pos, ht_le, abs_nonneg (c₀ u)]
        linarith only [h1, h3, h6]
      linarith only [hdot_le, hdot_p, hdot_q, hgain]
    set z₀ := c₀ p
    set x₀ := c₁ p
    set y₀ := c₂ p
    set r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 4)
    have hr₀_pos : 0 < r₀ := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle
      have heq0 : x₀ ^ 2 + y₀ ^ 4 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hx0 : x₀ = 0 := by nlinarith only [heq0, sq_nonneg x₀, sq_nonneg (y₀ ^ 2)]
      have hy0_sq : y₀ ^ 2 = 0 := by nlinarith only [heq0, sq_nonneg x₀, sq_nonneg (y₀ ^ 2)]
      have hy0 : y₀ = 0 := by nlinarith only [hy0_sq]
      exact hxy_ne ⟨hx0, hy0⟩
    let n : EuclideanSpace ℝ (Fin 3) :=
      (2 * z₀) • e₀ + (2 * x₀ + x₀ / r₀) • e₁ + (2 * y₀ + 2 * y₀ ^ 3 / r₀) • e₂
    have hn_coords : c₀ n = 2 * z₀ ∧ c₁ n = 2 * x₀ + x₀ / r₀ ∧ c₂ n = 2 * y₀ + 2 * y₀ ^ 3 / r₀ := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [n, c₀, c₁, c₂, dot3_add_right, dot3_smul_right,
          hdot00, hdot01, hdot02, hdot10, hdot11, hdot12, hdot20, hdot21, hdot22]
    have hn_ne : n ≠ 0 := by
      intro h0
      have hdot_np : dot3 n p = 0 := by rw [h0]; simp [dot3_eq]
      have hdot_np2 : dot3 n p = 2 * (z₀ ^ 2 + x₀ ^ 2 + y₀ ^ 2) + (x₀ ^ 2 + 2 * y₀ ^ 4) / r₀ := by
        rw [hdot_coords, hn_coords.1, hn_coords.2.1, hn_coords.2.2]
        ring
      have hpos : 0 < dot3 n p := by
        rw [hdot_np2]
        have hr2 : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 4 := Real.sq_sqrt (by positivity)
        have hge : r₀ ≤ (x₀ ^ 2 + 2 * y₀ ^ 4) / r₀ := by
          rw [le_div_iff₀ hr₀_pos, ← sq, hr2]
          have hy4_nn : 0 ≤ y₀ ^ 4 := by positivity
          linarith only [hy4_nn]
        have hsum : 1 ≤ 2 * (z₀ ^ 2 + x₀ ^ 2 + y₀ ^ 2) + (x₀ ^ 2 + 2 * y₀ ^ 4) / r₀ := by
          have : z₀ ^ 2 + x₀ ^ 2 + y₀ ^ 2 + r₀ = 1 := hp_g1
          linarith only [this, hge, sq_nonneg z₀, sq_nonneg x₀, sq_nonneg y₀]
        linarith only [hsum]
      linarith only [hdot_np, hpos]
    have hnormal_cone : ∀ v : EuclideanSpace ℝ (Fin 3), p ∈ directionalFace K v →
        ∀ w : EuclideanSpace ℝ (Fin 3), dot3 n w < 0 → dot3 v w ≤ 0 := by
      intro v hv w hnw
      set wz := c₀ w
      set wx := c₁ w
      set wy := c₂ w
      let φ : ℝ → ℝ := fun t => gFun (z₀ + t * wz) (x₀ + t * wx) (y₀ + t * wy)
      have hxy0 : x₀ ^ 2 + y₀ ^ 4 ≠ 0 := by
        have hsq0 : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 4 := Real.sq_sqrt (by positivity)
        nlinarith only [hsq0, hr₀_pos]
      have hderiv_φ : HasDerivAt φ (dot3 n w) 0 := by
        have hval : 2 * z₀ * wz + 2 * x₀ * wx + 2 * y₀ * wy +
            (2 * x₀ * wx + 4 * y₀ ^ 3 * wy) / (2 * Real.sqrt (x₀ ^ 2 + y₀ ^ 4)) = dot3 n w := by
          rw [hdot_coords, hn_coords.1, hn_coords.2.1, hn_coords.2.2]
          dsimp [wz, wx, wy, r₀]
          ring
        exact (hasDerivAt_gFun_line z₀ x₀ y₀ wz wx wy hxy0).congr_deriv hval
      have htend := hderiv_φ.tendsto_slope_zero_right
      have hlt0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (φ (0 + t) - φ 0) < 0 :=
        htend.eventually (Iio_mem_nhds hnw)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt0
      rcases hlt0 with ⟨δ, hδ_pos, hδ⟩
      set t := δ / 2
      have ht_pos : 0 < t := by positivity
      have hslope : t⁻¹ * (φ t - φ 0) < 0 := by
        simpa only [smul_eq_mul, zero_add] using
          hδ (by simp [t, abs_of_pos hδ_pos]; linarith only [hδ_pos]) ht_pos
      have hsub_neg : φ t - φ 0 < 0 := by
        by_contra hge
        push Not at hge
        have hnn : 0 ≤ t⁻¹ * (φ t - φ 0) := mul_nonneg (inv_nonneg.mpr ht_pos.le) hge
        linarith only [hslope, hnn]
      have hφ0 : φ 0 = 1 := by simpa [φ] using hp_g1
      have hφt : φ t < 1 := by linarith only [hsub_neg, hφ0]
      have hmemK : p + t • w ∈ K := by
        change gFun (c₀ (p + t • w)) (c₁ (p + t • w)) (c₂ (p + t • w)) ≤ 1
        have h0 : c₀ (p + t • w) = z₀ + t * wz := by simp [c₀, dot3_add_right, dot3_smul_right, z₀, wz]
        have h1 : c₁ (p + t • w) = x₀ + t * wx := by simp [c₁, dot3_add_right, dot3_smul_right, x₀, wx]
        have h2 : c₂ (p + t • w) = y₀ + t * wy := by simp [c₂, dot3_add_right, dot3_smul_right, y₀, wy]
        rw [h0, h1, h2]
        exact hφt.le
      have hv_le : dot3 v (p + t • w) ≤ dot3 v p := hv.2 (p + t • w) hmemK
      rw [dot3_add_right, dot3_smul_right] at hv_le
      nlinarith only [hv_le, ht_pos]
    have hunit_collinear : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → p ∈ directionalFace K v →
        v = (‖n‖⁻¹) • n ∨ v = -((‖n‖⁻¹) • n) :=
      fun v hv_norm hv_face =>
        unit_collinear_of_normal_cone n v hn_ne hv_norm (hnormal_cone v hv_face)
    intro v hv_norm hv_face
    rcases hunit_collinear u hu_unit hp_mem with rfl | rfl <;>
      rcases hunit_collinear v hv_norm hv_face with rfl | rfl <;>
      simp
  have hconc := hD_imp K hK_compact hK_convex hD_sat
  have he₀K : e₀ ∈ K := by
    change gFun (c₀ e₀) (c₁ e₀) (c₂ e₀) ≤ 1
    change gFun (dot3 e₀ e₀) (dot3 e₁ e₀) (dot3 e₂ e₀) ≤ 1
    rw [hdot00, hdot10, hdot20]
    norm_num [gFun]
  have he₀_face : directionalFace K e₀ = {e₀} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨he₀K, ?_⟩, ?_⟩
    · intro y hyK
      change dot3 e₀ y ≤ dot3 e₀ e₀
      rw [hdot00]
      have hy_g : gFun (c₀ y) (c₁ y) (c₂ y) ≤ 1 := hyK
      have hy0_sq : (c₀ y) ^ 2 ≤ 1 := by
        have hsr : 0 ≤ Real.sqrt ((c₁ y) ^ 2 + (c₂ y) ^ 4) := Real.sqrt_nonneg _
        unfold gFun at hy_g
        nlinarith only [hy_g, hsr, sq_nonneg (c₁ y), sq_nonneg (c₂ y)]
      change c₀ y ≤ 1
      nlinarith only [hy0_sq]
    · intro y ⟨hyK, hymax⟩
      have hge := hymax e₀ he₀K
      change dot3 e₀ e₀ ≤ dot3 e₀ y at hge
      rw [hdot00] at hge
      have hy_g : gFun (c₀ y) (c₁ y) (c₂ y) ≤ 1 := hyK
      have hy0_le : c₀ y ≤ 1 := by
        have hsr : 0 ≤ Real.sqrt ((c₁ y) ^ 2 + (c₂ y) ^ 4) := Real.sqrt_nonneg _
        unfold gFun at hy_g
        nlinarith only [hy_g, hsr, sq_nonneg (c₁ y), sq_nonneg (c₂ y)]
      have hy0_eq : c₀ y = 1 := le_antisymm hy0_le hge
      have hy1_eq : c₁ y = 0 := by
        have hsr : 0 ≤ Real.sqrt ((c₁ y) ^ 2 + (c₂ y) ^ 4) := Real.sqrt_nonneg _
        unfold gFun at hy_g
        rw [hy0_eq] at hy_g
        nlinarith only [hy_g, hsr, sq_nonneg (c₁ y), sq_nonneg (c₂ y)]
      have hy2_eq : c₂ y = 0 := by
        have hsr : 0 ≤ Real.sqrt (0 ^ 2 + (c₂ y) ^ 4) := Real.sqrt_nonneg _
        unfold gFun at hy_g
        rw [hy0_eq, hy1_eq] at hy_g
        nlinarith only [hy_g, hsr, sq_nonneg (c₂ y)]
      rw [hdecomp y]
      change c₀ y • e₀ + c₁ y • e₁ + c₂ y • e₂ = e₀
      rw [hy0_eq, hy1_eq, hy2_eq]
      simp
  have huniq := hconc e₀ he₀_norm e₀ he₀_face
  let v : EuclideanSpace ℝ (Fin 3) := (2 / Real.sqrt 5) • e₀ + (1 / Real.sqrt 5) • e₁
  have hv0 : c₀ v = 2 / Real.sqrt 5 := by
    simp [v, c₀, dot3_add_right, dot3_smul_right, hdot00, hdot01]
  have hv1 : c₁ v = 1 / Real.sqrt 5 := by
    simp [v, c₁, dot3_add_right, dot3_smul_right, hdot10, hdot11]
  have hv2 : c₂ v = 0 := by
    simp [v, c₂, dot3_add_right, dot3_smul_right, hdot20, hdot21]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [hnorm_coords, hv0, hv1, hv2, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hsq, norm_nonneg v]
  have he₀_v_face : e₀ ∈ directionalFace K v := by
    refine ⟨he₀K, ?_⟩
    intro y hyK
    change dot3 v y ≤ dot3 v e₀
    rw [hdot_coords v y, hdot_coords v e₀, hv0, hv1, hv2]
    change (2 / Real.sqrt 5) * c₀ y + (1 / Real.sqrt 5) * c₁ y + 0 * c₂ y ≤
      (2 / Real.sqrt 5) * dot3 e₀ e₀ + (1 / Real.sqrt 5) * dot3 e₁ e₀ + 0 * dot3 e₂ e₀
    rw [hdot00, hdot10, hdot20]
    have hy_g : gFun (c₀ y) (c₁ y) (c₂ y) ≤ 1 := hyK
    have hc1_le : c₁ y ≤ Real.sqrt ((c₁ y) ^ 2 + (c₂ y) ^ 4) := by
      by_cases hnonneg : c₁ y ≤ 0
      · exact hnonneg.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
    have h2z_x : 2 * c₀ y + c₁ y ≤ 2 := by
      unfold gFun at hy_g
      have h1 : c₁ y ≤ 1 - (c₀ y) ^ 2 := by
        nlinarith only [hy_g, hc1_le, sq_nonneg (c₁ y), sq_nonneg (c₂ y)]
      nlinarith only [h1, sq_nonneg (1 - c₀ y)]
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have : (2 / Real.sqrt 5) * c₀ y + (1 / Real.sqrt 5) * c₁ y + 0 * c₂ y =
        (2 * c₀ y + c₁ y) / Real.sqrt 5 := by ring
    rw [this]
    have : (2 / Real.sqrt 5) * 1 + (1 / Real.sqrt 5) * 0 + 0 * 0 = 2 / Real.sqrt 5 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right h2z_x hsqrt5_pos.le
  rcases huniq v hv_norm he₀_v_face with hEq | hEq
  · have := congrArg c₁ hEq
    rw [hv1] at this
    change 1 / Real.sqrt 5 = dot3 e₁ e₀ at this
    rw [hdot10] at this
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith only [this, div_pos one_pos hsqrt5_pos]
  · have := congrArg c₁ hEq
    have hneg : c₁ (-e₀) = - dot3 e₁ e₀ := by simp [c₁, dot3_neg_right]
    rw [hv1, hneg, hdot10] at this
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith only [this, div_pos one_pos hsqrt5_pos]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_500121.main := by
  intro hAll
  rcases hAll 3 with ⟨D, hD_count, hD_unit, hD_imp⟩
  have hbad_fin : ∀ u ∈ D, {t : ℝ | u 0 + u 1 * t + u 2 * t ^ 2 = 0}.Finite := by
    intro u hu
    apply quad_roots_finite
    rintro ⟨h0, h1, h2⟩
    have hnorm := hD_unit u hu
    have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
      rw [norm_sq_eq_dot3, dot3_eq]
      ring
    rw [hnorm, h0, h1, h2] at hsq
    norm_num at hsq
  have hunion_count : (⋃ u ∈ D, {t : ℝ | u 0 + u 1 * t + u 2 * t ^ 2 = 0}).Countable :=
    hD_count.biUnion fun u hu => (hbad_fin u hu).countable
  have hnot_univ : (⋃ u ∈ D, {t : ℝ | u 0 + u 1 * t + u 2 * t ^ 2 = 0}) ≠ Set.univ := by
    intro heq
    have hcu : (Set.univ : Set ℝ).Countable := heq ▸ hunion_count
    exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hcu)
  have hex_t : ∃ t₀ : ℝ, ∀ u ∈ D, u 0 + u 1 * t₀ + u 2 * t₀ ^ 2 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot_univ
    ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_univ, iff_true]
    exact hnone t
  rcases hex_t with ⟨t₀, ht₀⟩
  let w₂ : EuclideanSpace ℝ (Fin 3) := mk3 1 t₀ (t₀ ^ 2)
  have hw₂_ne : w₂ ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp [w₂] at this
  have hN₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  let e₂ : EuclideanSpace ℝ (Fin 3) := ‖w₂‖⁻¹ • w₂
  let w₀ : EuclideanSpace ℝ (Fin 3) := mk3 (-t₀) 1 0
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    simp [w₀] at this
  have hN₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let e₀ : EuclideanSpace ℝ (Fin 3) := ‖w₀‖⁻¹ • w₀
  let e₁ : EuclideanSpace ℝ (Fin 3) :=
    mk3 (e₂ 1 * e₀ 2 - e₂ 2 * e₀ 1) (e₂ 2 * e₀ 0 - e₂ 0 * e₀ 2) (e₂ 0 * e₀ 1 - e₂ 1 * e₀ 0)
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₂_pos.le), inv_mul_cancel₀ hN₂_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀_pos.le), inv_mul_cancel₀ hN₀_pos.ne']
  have hdot00 : dot3 e₀ e₀ = 1 := by rw [← norm_sq_eq_dot3, he₀_norm, one_pow]
  have hdot22 : dot3 e₂ e₂ = 1 := by rw [← norm_sq_eq_dot3, he₂_norm, one_pow]
  have hdot02 : dot3 e₀ e₂ = 0 := by
    dsimp [e₀, e₂]
    rw [dot3_smul_left, dot3_smul_right]
    have h02 : dot3 w₀ w₂ = 0 := by simp [dot3_eq, w₀, w₂]
    rw [h02, mul_zero, mul_zero]
  have hdot20 : dot3 e₂ e₀ = 0 := by rw [dot3_comm, hdot02]
  have hdot10 : dot3 e₁ e₀ = 0 := by simp [dot3_eq, e₁]; ring
  have hdot01 : dot3 e₀ e₁ = 0 := by rw [dot3_comm, hdot10]
  have hdot12 : dot3 e₁ e₂ = 0 := by simp [dot3_eq, e₁]; ring
  have hdot11 : dot3 e₁ e₁ = 1 := by
    have hlag : dot3 e₁ e₁ = dot3 e₂ e₂ * dot3 e₀ e₀ - (dot3 e₂ e₀) ^ 2 := by
      simp [dot3_eq, e₁]; ring
    rw [hlag, hdot22, hdot00, hdot20]
    norm_num
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 3),
      v = dot3 e₀ v • e₀ + dot3 e₁ v • e₁ + dot3 e₂ v • e₂ :=
    decomp_of_orthonormal e₀ e₁ e₂ rfl hdot00 hdot11 hdot22 hdot01 hdot02 hdot12
  have hc₂_ne : ∀ u ∈ D, dot3 e₂ u ≠ 0 := by
    intro u hu
    dsimp [e₂]
    rw [dot3_smul_left]
    refine mul_ne_zero (inv_ne_zero hN₂_pos.ne') ?_
    have hdot : dot3 w₂ u = u 0 + u 1 * t₀ + u 2 * t₀ ^ 2 := by
      simp [dot3_eq, w₂]
      ring
    rw [hdot]
    exact ht₀ u hu
  exact counterexample_of_orthonormal D hD_unit hD_imp e₀ e₁ e₂
    hdot00 hdot11 hdot22 hdot01 hdot02 hdot12 hdecomp hc₂_ne
