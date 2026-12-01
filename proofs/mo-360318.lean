import OMAStatements.S_mo_360318
import Mathlib

open Filter Topology

namespace OMA.S_mo_360318_proof

private def quad (p q w u v : ℝ) : ℝ :=
  p * u ^ 2 + 2 * q * u * v + w * v ^ 2

private lemma quad_scale (p q w k u v : ℝ) :
    quad p q w (k * u) (k * v) = k ^ 2 * quad p q w u v := by
  dsimp [quad]
  ring

private lemma quad_zero_at_one_zero {B C : ℝ}
    (h : ∀ u v : ℝ, 0 ≤ 2 * B * u * v + C * v ^ 2) : B = 0 := by
  have h1 := h (-(C + 1)) (2 * B)
  nlinarith

private lemma quad_le_left_eq {p q w p₀ q₀ w₀ : ℝ}
    (h : ∀ u v : ℝ, quad p₀ q₀ w₀ u v ≤ quad p q w u v) (hp : p = p₀) :
    q = q₀ := by
  have h' : ∀ u v : ℝ, 0 ≤ 2 * (q - q₀) * u * v + (w - w₀) * v ^ 2 := by
    intro u v
    have huv := h u v
    simp only [quad, hp] at huv
    linarith
  linarith [quad_zero_at_one_zero h']

private lemma quad_step (c α a' p q w u v : ℝ) :
    quad (c ^ 2 * p - 2 * α * c * q + α ^ 2 * w + a') (c * p - α * q) p u v =
      quad p q w (c * u + v) (-α * u) + a' * u ^ 2 := by
  dsimp [quad]
  ring

private noncomputable def stepMap (c α L : ℝ) (M : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (c ^ 2 * M.1 - 2 * α * c * M.2.1 + α ^ 2 * M.2.2 + L / M.1,
    c * M.1 - α * M.2.1, M.1)

private lemma continuousAt_stepMap (c α L : ℝ) (M : ℝ × ℝ × ℝ) (hM : M.1 ≠ 0) :
    ContinuousAt (stepMap c α L) M := by
  unfold stepMap
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ continuousAt_fst)
  · have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ =>
        c ^ 2 * x.1 - 2 * α * c * x.2.1 + α ^ 2 * x.2.2) M := by
      fun_prop
    exact h1.add (continuousAt_const.div continuousAt_fst hM)
  · fun_prop

private def InBounds (s r t : ℝ) (M : ℝ × ℝ × ℝ) : Prop :=
  ∀ u v : ℝ, quad s (r * s) s u v ≤ t * quad M.1 M.2.1 M.2.2 u v ∧
    quad M.1 M.2.1 M.2.2 u v ≤ t * quad s (r * s) s u v

private lemma inBounds_one_sub_mul_le {s r t : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1)
    (ht : 1 ≤ t) (M : ℝ × ℝ × ℝ) (hM : InBounds s r t M) :
    s / t ≤ M.1 ∧ M.1 ≤ t * s ∧ s / t ≤ M.2.2 ∧ M.2.2 ≤ t * s ∧ |M.2.1| ≤ t * s := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h10 := hM 1 0
  have h01 := hM 0 1
  have h11 := hM 1 1
  have h1m1 := hM 1 (-1)
  simp only [quad, one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_add] at h10 h01 h11 h1m1
  have hM1_lo : s / t ≤ M.1 := (div_le_iff₀' ht0).mpr h10.1
  have hM22_lo : s / t ≤ M.2.2 := (div_le_iff₀' ht0).mpr h01.1
  have hpos11 : 0 ≤ M.1 + 2 * M.2.1 + M.2.2 := by nlinarith [h11.1]
  have hpos1m1 : 0 ≤ M.1 + -(2 * M.2.1) + M.2.2 := by nlinarith [h1m1.1]
  refine ⟨hM1_lo, h10.2, hM22_lo, h01.2, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private lemma quad_star_bounds {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (u v : ℝ) :
    s * (1 - r) * (u ^ 2 + v ^ 2) ≤ quad s (r * s) s u v ∧
      quad s (r * s) s u v ≤ s * (1 + r) * (u ^ 2 + v ^ 2) := by
  dsimp [quad]
  constructor
  · have : s * (u ^ 2 + 2 * r * u * v + v ^ 2) - s * (1 - r) * (u ^ 2 + v ^ 2) =
        s * r * (u + v) ^ 2 := by ring
    nlinarith [sq_nonneg (u + v), mul_pos hs hr0]
  · have : s * (1 + r) * (u ^ 2 + v ^ 2) - (s * u ^ 2 + 2 * (r * s) * u * v + s * v ^ 2) =
        s * r * (u - v) ^ 2 := by ring
    nlinarith [sq_nonneg (u - v), mul_pos hs hr0]

private lemma quad_star_pos {s r : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1)
    {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) : 0 < quad s (r * s) s u v := by
  have hlo := (quad_star_bounds hs hr0 u v).1
  have huv2 : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)
  have hsr : 0 < s * (1 - r) := mul_pos hs (sub_pos.mpr hr1)
  exact lt_of_lt_of_le (mul_pos hsr huv2) hlo

private lemma quad_star_step {α β L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    let c := 1 + α - β
    let r := c / (1 + α)
    let s := Real.sqrt (L / ((1 - α ^ 2) * (1 - r ^ 2)))
    ∀ u v : ℝ, quad s (r * s) s u v =
      quad s (r * s) s (c * u + v) (-α * u) + (L / s) * u ^ 2 := by
  intro c r s u v
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 + α := by dsimp [c]; linarith
  have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hc1
  have h1a : 0 < 1 - α ^ 2 := by nlinarith
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hsq : s ^ 2 = L / ((1 - α ^ 2) * (1 - r ^ 2)) :=
    Real.sq_sqrt (le_of_lt (div_pos hL (mul_pos h1a h1r)))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hL (mul_pos h1a h1r))
  have hLs : L / s = (1 - α ^ 2) * (1 - r ^ 2) * s := by
    rw [div_eq_iff hs0.ne']
    have hL_eq : L = s ^ 2 * ((1 - α ^ 2) * (1 - r ^ 2)) := by
      rw [hsq, div_mul_cancel₀ _ (mul_pos h1a h1r).ne']
    nlinarith [sq s]
  rw [hLs]
  have hr_eq : c = (1 + α) * r := by
    dsimp [r]
    rw [mul_div_cancel₀ _ (by linarith)]
  dsimp [quad]
  rw [hr_eq]
  ring

private lemma inBounds_step {α β L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    {t : ℝ} (ht : 1 ≤ t) {M : ℝ × ℝ × ℝ}
    (hM : InBounds (Real.sqrt (L / ((1 - α ^ 2) * (1 - ((1 + α - β) / (1 + α)) ^ 2))))
      ((1 + α - β) / (1 + α)) t M) :
    InBounds (Real.sqrt (L / ((1 - α ^ 2) * (1 - ((1 + α - β) / (1 + α)) ^ 2))))
      ((1 + α - β) / (1 + α)) t (stepMap (1 + α - β) α L M) := by
  set c := 1 + α - β
  set r := c / (1 + α)
  set s := Real.sqrt (L / ((1 - α ^ 2) * (1 - r ^ 2)))
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 + α := by dsimp [c]; linarith
  have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hc1
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hL (mul_pos (by nlinarith) (by nlinarith)))
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  obtain ⟨hM1_lo, hM1_hi, _⟩ := inBounds_one_sub_mul_le hs0 hr0 hr1 ht M hM
  have hM1_pos : 0 < M.1 := lt_of_lt_of_le (div_pos hs0 ht0) hM1_lo
  have hL_lo : L / s ≤ t * (L / M.1) := by
    rw [mul_div_assoc', le_div_iff₀ hM1_pos, div_mul_eq_mul_div, div_le_iff₀ hs0]
    nlinarith
  have hL_hi : L / M.1 ≤ t * (L / s) := by
    rw [mul_div_assoc', div_le_iff₀ hM1_pos, div_mul_eq_mul_div, le_div_iff₀ hs0]
    have hs_le : s ≤ t * M.1 := (div_le_iff₀' ht0).mp hM1_lo
    nlinarith
  have hstar := quad_star_step hα0 hα1 hβ0 hβ1 hL
  intro u v
  have hM_uv := hM (c * u + v) (-α * u)
  dsimp [stepMap]
  rw [quad_step c α (L / M.1) M.1 M.2.1 M.2.2 u v, hstar u v]
  constructor
  · nlinarith [sq_nonneg u]
  · nlinarith [sq_nonneg u]

private lemma inBounds_strict_two_step {α β L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    {t : ℝ} (ht : 1 < t) {M : ℝ × ℝ × ℝ}
    (hM0 : InBounds (Real.sqrt (L / ((1 - α ^ 2) * (1 - ((1 + α - β) / (1 + α)) ^ 2))))
      ((1 + α - β) / (1 + α)) t M) :
    let c := 1 + α - β
    let r := c / (1 + α)
    let s := Real.sqrt (L / ((1 - α ^ 2) * (1 - r ^ 2)))
    let M₁ := stepMap c α L M
    let M₂ := stepMap c α L M₁
    ∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 →
      quad s (r * s) s u v < t * quad M₂.1 M₂.2.1 M₂.2.2 u v ∧
        quad M₂.1 M₂.2.1 M₂.2.2 u v < t * quad s (r * s) s u v := by
  intro c r s M₁ M₂ u v huv
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 + α := by dsimp [c]; linarith
  have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hc1
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hL (mul_pos (by nlinarith) (by nlinarith)))
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have ht_le : 1 ≤ t := ht.le
  have hM1 : InBounds s r t M₁ := inBounds_step hα0 hα1 hβ0 hβ1 hL ht_le hM0
  have hM2 : InBounds s r t M₂ := inBounds_step hα0 hα1 hβ0 hβ1 hL ht_le hM1
  obtain ⟨hM0_lo, hM0_hi, _⟩ := inBounds_one_sub_mul_le hs0 hr0 hr1 ht_le M hM0
  obtain ⟨hM1_lo, hM1_hi, _⟩ := inBounds_one_sub_mul_le hs0 hr0 hr1 ht_le M₁ hM1
  have hM0_pos : 0 < M.1 := lt_of_lt_of_le (div_pos hs0 ht0) hM0_lo
  have hM1_pos : 0 < M₁.1 := lt_of_lt_of_le (div_pos hs0 ht0) hM1_lo
  have hstar := quad_star_step hα0 hα1 hβ0 hβ1 hL
  have hM1_not_ts : M₁.1 ≠ t * s := by
    intro hM1_eq
    have hM0_eq : M.1 = s / t := by
      by_contra hne
      have hgt : s / t < M.1 := lt_of_le_of_ne hM0_lo (Ne.symm hne)
      have hs_lt : s < t * M.1 := (div_lt_iff₀' ht0).mp hgt
      have hL_lt : L / M.1 < t * (L / s) := by
        rw [mul_div_assoc', div_lt_iff₀ hM0_pos, div_mul_eq_mul_div, lt_div_iff₀ hs0]
        nlinarith
      have hstep_le : M₁.1 = quad M.1 M.2.1 M.2.2 c (-α) + L / M.1 := by
        dsimp [M₁, stepMap, quad]; ring
      have hq := (hM0 c (-α)).2
      have hst : s = quad s (r * s) s c (-α) + L / s := by
        have h := hstar 1 0
        have h1 : quad s (r * s) s 1 0 = s := by dsimp [quad]; ring
        have h2 : c * 1 + 0 = c := by ring
        have h3 : -α * 1 = -α := by ring
        have h4 : (L / s) * 1 ^ 2 = L / s := by ring
        rwa [h1, h2, h3, h4] at h
      have h_ts : t * s = t * quad s (r * s) s c (-α) + t * (L / s) := by
        conv_lhs => rw [hst]
        ring
      linarith
    have hq0 : ∀ a b, quad (s / t) (r * (s / t)) (s / t) a b ≤ quad M.1 M.2.1 M.2.2 a b := by
      intro a b
      have h := (hM0 a b).1
      rw [div_eq_mul_inv]
      dsimp [quad] at h ⊢
      have h1 : (s * t⁻¹) * a ^ 2 + 2 * (r * (s * t⁻¹)) * a * b + (s * t⁻¹) * b ^ 2 =
          t⁻¹ * (s * a ^ 2 + 2 * (r * s) * a * b + s * b ^ 2) := by ring
      rw [h1, inv_mul_le_iff₀ ht0]
      exact h
    have hM0_21 : M.2.1 = r * (s / t) := quad_le_left_eq hq0 hM0_eq
    have hM1_21 : M₁.2.1 = r * (s / t) := by
      dsimp [M₁, stepMap]
      rw [hM0_eq, hM0_21]
      have hr_rel : c - α * r = r := by dsimp [r]; field_simp; ring
      calc c * (s / t) - α * (r * (s / t)) = (c - α * r) * (s / t) := by ring
        _ = r * (s / t) := by rw [hr_rel]
    have hq1 : ∀ a b, quad M₁.1 M₁.2.1 M₁.2.2 a b ≤ quad (t * s) (t * (r * s)) (t * s) a b := by
      intro a b
      have h := (hM1 a b).2
      dsimp [quad] at h ⊢
      nlinarith
    have hM1_21' : M₁.2.1 = t * (r * s) := by
      have := quad_le_left_eq hq1 hM1_eq.symm
      exact this.symm
    have h_lt : r * (s / t) < t * (r * s) := by
      have : r * (s / t) < r * s := mul_lt_mul_of_pos_left (div_lt_self hs0 ht) hr0
      have : r * s < t * (r * s) := lt_mul_of_one_lt_left (mul_pos hr0 hs0) ht
      linarith
    linarith
  have hM1_not_st : M₁.1 ≠ s / t := by
    intro hM1_eq
    have hM0_eq : M.1 = t * s := by
      by_contra hne
      have hlt : M.1 < t * s := lt_of_le_of_ne hM0_hi hne
      have hL_gt : L / s < t * (L / M.1) := by
        rw [mul_div_assoc', lt_div_iff₀ hM0_pos, div_mul_eq_mul_div, div_lt_iff₀ hs0]
        nlinarith
      have hstep_le : M₁.1 = quad M.1 M.2.1 M.2.2 c (-α) + L / M.1 := by
        dsimp [M₁, stepMap, quad]; ring
      have hq := (hM0 c (-α)).1
      have hst : s = quad s (r * s) s c (-α) + L / s := by
        have h := hstar 1 0
        have h1 : quad s (r * s) s 1 0 = s := by dsimp [quad]; ring
        have h2 : c * 1 + 0 = c := by ring
        have h3 : -α * 1 = -α := by ring
        have h4 : (L / s) * 1 ^ 2 = L / s := by ring
        rwa [h1, h2, h3, h4] at h
      have h_ts : t * M₁.1 = t * quad M.1 M.2.1 M.2.2 c (-α) + t * (L / M.1) := by
        rw [hstep_le]; ring
      have h_st : t * M₁.1 = s := by rw [hM1_eq]; field_simp [ht0.ne']
      linarith
    have hq0 : ∀ a b, quad M.1 M.2.1 M.2.2 a b ≤ quad (t * s) (t * (r * s)) (t * s) a b := by
      intro a b
      have h := (hM0 a b).2
      dsimp [quad] at h ⊢
      nlinarith
    have hM0_21 : M.2.1 = t * (r * s) := by
      have := quad_le_left_eq hq0 hM0_eq.symm
      exact this.symm
    have hM1_21 : M₁.2.1 = t * (r * s) := by
      dsimp [M₁, stepMap]
      rw [hM0_eq, hM0_21]
      have hr_rel : c - α * r = r := by dsimp [r]; field_simp; ring
      calc c * (t * s) - α * (t * (r * s)) = t * ((c - α * r) * s) := by ring
        _ = t * (r * s) := by rw [hr_rel]
    have hq1 : ∀ a b, quad (s / t) (r * (s / t)) (s / t) a b ≤ quad M₁.1 M₁.2.1 M₁.2.2 a b := by
      intro a b
      have h := (hM1 a b).1
      rw [div_eq_mul_inv]
      dsimp [quad] at h ⊢
      have h1 : (s * t⁻¹) * a ^ 2 + 2 * (r * (s * t⁻¹)) * a * b + (s * t⁻¹) * b ^ 2 =
          t⁻¹ * (s * a ^ 2 + 2 * (r * s) * a * b + s * b ^ 2) := by ring
      rw [h1, inv_mul_le_iff₀ ht0]
      exact h
    have hM1_21' : M₁.2.1 = r * (s / t) := quad_le_left_eq hq1 hM1_eq
    have h_lt : r * (s / t) < t * (r * s) := by
      have : r * (s / t) < r * s := mul_lt_mul_of_pos_left (div_lt_self hs0 ht) hr0
      have : r * s < t * (r * s) := lt_mul_of_one_lt_left (mul_pos hr0 hs0) ht
      linarith
    linarith
  have hM2_uv := hM2 u v
  constructor
  · refine lt_of_le_of_ne hM2_uv.1 ?_
    intro heq
    have hq1 := (hM1 (c * u + v) (-α * u)).1
    have hL1 : L / s ≤ t * (L / M₁.1) := by
      rw [mul_div_assoc', le_div_iff₀ hM1_pos, div_mul_eq_mul_div, div_le_iff₀ hs0]
      nlinarith
    have hM2_eq : quad M₂.1 M₂.2.1 M₂.2.2 u v =
        quad M₁.1 M₁.2.1 M₁.2.2 (c * u + v) (-α * u) + (L / M₁.1) * u ^ 2 := by
      dsimp [M₂, stepMap]
      exact quad_step c α (L / M₁.1) M₁.1 M₁.2.1 M₁.2.2 u v
    have hst_eq := hstar u v
    rw [hM2_eq, hst_eq] at heq
    have hL1_u : (L / s) * u ^ 2 ≤ t * (L / M₁.1) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_right hL1 (sq_nonneg u)
      linarith
    have hq1_t : quad s (r * s) s (c * u + v) (-α * u) ≤
        t * quad M₁.1 M₁.2.1 M₁.2.2 (c * u + v) (-α * u) := hq1
    have hquad_eq : quad s (r * s) s (c * u + v) (-α * u) =
        t * quad M₁.1 M₁.2.1 M₁.2.2 (c * u + v) (-α * u) := by
      linarith
    have hL_eq : (L / s) * u ^ 2 = t * (L / M₁.1) * u ^ 2 := by
      linarith
    by_cases hu : u = 0
    · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
      simp only [hu, mul_zero, zero_add] at hquad_eq
      simp only [quad, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hquad_eq
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
      have hquad_eq' : s * v ^ 2 = (t * M₁.1) * v ^ 2 := by linarith
      have h_st : s = t * M₁.1 := mul_right_cancel₀ hv2 hquad_eq'
      exact hM1_not_st (eq_div_of_mul_eq ht0.ne' (by linarith))
    · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have h_L : L / s = t * (L / M₁.1) := mul_right_cancel₀ hu2 hL_eq
      have hM1_eq : M₁.1 = t * s := by
        have hpos : 0 < L / M₁.1 := div_pos hL hM1_pos
        have h1 : M₁.1 * (L / M₁.1) = L := mul_div_cancel₀ L hM1_pos.ne'
        have h2 : s * (L / s) = L := mul_div_cancel₀ L hs0.ne'
        rw [h_L] at h2
        have h3 : (t * s) * (L / M₁.1) = M₁.1 * (L / M₁.1) := by linarith
        exact (mul_right_cancel₀ hpos.ne' h3).symm
      exact hM1_not_ts hM1_eq
  · refine lt_of_le_of_ne hM2_uv.2 ?_
    intro heq
    have hq1 := (hM1 (c * u + v) (-α * u)).2
    have hL1 : L / M₁.1 ≤ t * (L / s) := by
      rw [mul_div_assoc', div_le_iff₀ hM1_pos, div_mul_eq_mul_div, le_div_iff₀ hs0]
      have hs_le : s ≤ t * M₁.1 := (div_le_iff₀' ht0).mp hM1_lo
      nlinarith
    have hM2_eq : quad M₂.1 M₂.2.1 M₂.2.2 u v =
        quad M₁.1 M₁.2.1 M₁.2.2 (c * u + v) (-α * u) + (L / M₁.1) * u ^ 2 := by
      dsimp [M₂, stepMap]
      exact quad_step c α (L / M₁.1) M₁.1 M₁.2.1 M₁.2.2 u v
    have hst_eq := hstar u v
    rw [hM2_eq, hst_eq] at heq
    have hL1_u : (L / M₁.1) * u ^ 2 ≤ t * (L / s) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_right hL1 (sq_nonneg u)
      linarith
    have hquad_eq : quad M₁.1 M₁.2.1 M₁.2.2 (c * u + v) (-α * u) =
        t * quad s (r * s) s (c * u + v) (-α * u) := by
      linarith
    have hL_eq : (L / M₁.1) * u ^ 2 = t * (L / s) * u ^ 2 := by
      linarith
    by_cases hu : u = 0
    · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
      simp only [hu, mul_zero, zero_add] at hquad_eq
      simp only [quad, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hquad_eq
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
      have hquad_eq' : M₁.1 * v ^ 2 = (t * s) * v ^ 2 := by linarith
      exact hM1_not_ts (mul_right_cancel₀ hv2 hquad_eq')
    · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have h_L : L / M₁.1 = t * (L / s) := mul_right_cancel₀ hu2 hL_eq
      have hM1_eq : M₁.1 = s / t := by
        have hpos : 0 < L / s := div_pos hL hs0
        have h1 : M₁.1 * (L / M₁.1) = L := mul_div_cancel₀ L hM1_pos.ne'
        have h2 : s * (L / s) = L := mul_div_cancel₀ L hs0.ne'
        rw [h_L] at h1
        have h3 : (M₁.1 * t) * (L / s) = s * (L / s) := by linarith
        exact eq_div_of_mul_eq ht0.ne' (mul_right_cancel₀ hpos.ne' h3)
      exact hM1_not_st hM1_eq

private lemma inBounds_perturb {s r t_inf δ : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1)
    (ht1 : 1 < t_inf) (hδ : 0 < δ) (M₂ M_k : ℝ × ℝ × ℝ)
    (hM2_in : InBounds s r t_inf M₂)
    (h_lo : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 →
      δ ≤ t_inf * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 - quad s (r * s) s x.1 x.2)
    (h_hi : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 →
      δ ≤ t_inf * quad s (r * s) s x.1 x.2 - quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2)
    (hk : |M_k.1 - M₂.1| + 2 * |M_k.2.1 - M₂.2.1| + |M_k.2.2 - M₂.2.2| <
      δ / (2 * (t_inf + 1))) :
    ∃ t' : ℝ, 1 ≤ t' ∧ t' < t_inf ∧ InBounds s r t' M_k := by
  have ht_ge1 : 1 ≤ t_inf := ht1.le
  have h_q_upper_on_S : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 →
      quad s (r * s) s x.1 x.2 ≤ 2 * s := by
    intro x hx
    have hb := (quad_star_bounds hs hr0 x.1 x.2).2
    rw [hx, mul_one] at hb
    nlinarith [hr1, hs]
  have h_q2_upper_on_S : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 →
      quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 ≤ t_inf * (2 * s) := by
    intro x hx
    exact le_trans (hM2_in x.1 x.2).2
      (mul_le_mul_of_nonneg_left (h_q_upper_on_S x hx) (le_trans zero_le_one ht_ge1))
  let B_S : ℝ := max (2 * s) (t_inf * (2 * s)) + 1
  have hB_S_pos : 0 < B_S := by linarith [le_max_left (2 * s) (t_inf * (2 * s)), hs]
  let η : ℝ := min ((t_inf - 1) / 2) (δ / (2 * B_S))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hδ (by linarith))
  let t' : ℝ := t_inf - η
  have ht'_ge1 : 1 ≤ t' := by
    have : η ≤ (t_inf - 1) / 2 := min_le_left _ _
    linarith
  have ht'_lt : t' < t_inf := by linarith
  have hηB : η * B_S ≤ δ / 2 := by
    have h1 : η ≤ δ / (2 * B_S) := min_le_right _ _
    calc η * B_S ≤ (δ / (2 * B_S)) * B_S := mul_le_mul_of_nonneg_right h1 hB_S_pos.le
      _ = δ / 2 := by field_simp
  refine ⟨t', ht'_ge1, ht'_lt, ?_⟩
  have h_S_bound : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 →
      quad s (r * s) s x.1 x.2 ≤ t' * quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 ∧
      quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 ≤ t' * quad s (r * s) s x.1 x.2 := by
    intro x hx
    have hx1 : x.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.2]
    have hx2 : x.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.1]
    have hx12 : |x.1 * x.2| ≤ 1 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x.1| - |x.2|), sq_abs x.1, sq_abs x.2]
    have hdiff : |quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 - quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2| <
        δ / (2 * (t_inf + 1)) := by
      have hsub : quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 - quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 =
          (M_k.1 - M₂.1) * x.1 ^ 2 + 2 * (M_k.2.1 - M₂.2.1) * (x.1 * x.2) +
            (M_k.2.2 - M₂.2.2) * x.2 ^ 2 := by
        dsimp [quad]; ring
      rw [hsub]
      have htri : |(M_k.1 - M₂.1) * x.1 ^ 2 + 2 * (M_k.2.1 - M₂.2.1) * (x.1 * x.2) +
            (M_k.2.2 - M₂.2.2) * x.2 ^ 2| ≤
          |M_k.1 - M₂.1| * x.1 ^ 2 + 2 * |M_k.2.1 - M₂.2.1| * |x.1 * x.2| +
            |M_k.2.2 - M₂.2.2| * x.2 ^ 2 := by
        have ha := abs_add_three ((M_k.1 - M₂.1) * x.1 ^ 2)
          (2 * (M_k.2.1 - M₂.2.1) * (x.1 * x.2)) ((M_k.2.2 - M₂.2.2) * x.2 ^ 2)
        simpa [abs_mul, abs_sq] using ha
      have h1' : |M_k.1 - M₂.1| * x.1 ^ 2 ≤ |M_k.1 - M₂.1| * 1 :=
        mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      have h2' : 2 * |M_k.2.1 - M₂.2.1| * |x.1 * x.2| ≤ 2 * |M_k.2.1 - M₂.2.1| * 1 :=
        mul_le_mul_of_nonneg_left hx12 (mul_nonneg zero_le_two (abs_nonneg _))
      have h3' : |M_k.2.2 - M₂.2.2| * x.2 ^ 2 ≤ |M_k.2.2 - M₂.2.2| * 1 :=
        mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      linarith
    have hdiff_ab := abs_lt.mp hdiff
    have h_lo_min := h_lo x hx
    have h_hi_min := h_hi x hx
    have hq2_B : quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 ≤ B_S := by
      have := h_q2_upper_on_S x hx
      have : t_inf * (2 * s) ≤ B_S := le_trans (le_max_right _ _) (by linarith)
      linarith
    have hq_B : quad s (r * s) s x.1 x.2 ≤ B_S := by
      have := h_q_upper_on_S x hx
      have : 2 * s ≤ B_S := le_trans (le_max_left _ _) (by linarith)
      linarith
    have ht_prod1 : t' * (δ / (2 * (t_inf + 1))) ≤ δ / 2 := by
      have : t' ≤ t_inf + 1 := by linarith
      calc t' * (δ / (2 * (t_inf + 1))) ≤ (t_inf + 1) * (δ / (2 * (t_inf + 1))) :=
            mul_le_mul_of_nonneg_right this (div_nonneg hδ.le (by linarith))
        _ = δ / 2 := by field_simp
    have hη_q2 : (t_inf - t') * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 ≤ δ / 2 := by
      have h_eq : t_inf - t' = η := by dsimp [t']; ring
      rw [h_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hq2_B hη_pos.le) hηB
    have hη_q : (t_inf - t') * quad s (r * s) s x.1 x.2 ≤ δ / 2 := by
      have h_eq : t_inf - t' = η := by dsimp [t']; ring
      rw [h_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hq_B hη_pos.le) hηB
    have h_sub1 : t' * (quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 -
        quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2) ≤ δ / 2 := by
      have h1 : quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 - quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 ≤
          δ / (2 * (t_inf + 1)) := by linarith [hdiff_ab.1]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one ht'_ge1)) ht_prod1
    have h_sub2 : quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 - quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 ≤ δ / 2 := by
      have h2 : δ / (2 * (t_inf + 1)) ≤ δ / 2 := by
        have h_le : (2 : ℝ) ≤ 2 * (t_inf + 1) := by linarith
        exact div_le_div_of_nonneg_left hδ.le zero_lt_two h_le
      linarith [hdiff_ab.2]
    constructor
    · have he1 : t_inf * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 -
          t' * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 =
          (t_inf - t') * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 := by ring
      have he2 : t' * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 -
          t' * quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 =
          t' * (quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 - quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2) := by ring
      linarith
    · have he1 : t_inf * quad s (r * s) s x.1 x.2 - t' * quad s (r * s) s x.1 x.2 =
          (t_inf - t') * quad s (r * s) s x.1 x.2 := by ring
      linarith
  intro u v
  by_cases huv0 : u = 0 ∧ v = 0
  · simp [huv0.1, huv0.2, quad]
  · have huv_ne : 0 < u ^ 2 + v ^ 2 := by
      by_contra h0
      have hle : u ^ 2 + v ^ 2 ≤ 0 := not_lt.mp h0
      have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      exact huv0 ⟨hu0, hv0⟩
    let R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr huv_ne
    let x : ℝ × ℝ := (u / R, v / R)
    have hxS : x.1 ^ 2 + x.2 ^ 2 = 1 := by
      dsimp [x]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt huv_ne.le, div_self huv_ne.ne']
    have hx_b := h_S_bound x hxS
    have hsc1 := quad_scale s (r * s) s R x.1 x.2
    have hsc2 := quad_scale M_k.1 M_k.2.1 M_k.2.2 R x.1 x.2
    have hRx1 : R * x.1 = u := mul_div_cancel₀ u hR_pos.ne'
    have hRx2 : R * x.2 = v := mul_div_cancel₀ v hR_pos.ne'
    rw [hRx1, hRx2] at hsc1 hsc2
    rw [hsc1, hsc2]
    constructor
    · calc R ^ 2 * quad s (r * s) s x.1 x.2 ≤ R ^ 2 * (t' * quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2) :=
            mul_le_mul_of_nonneg_left hx_b.1 (sq_nonneg R)
        _ = t' * (R ^ 2 * quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2) := by ring
    · calc R ^ 2 * quad M_k.1 M_k.2.1 M_k.2.2 x.1 x.2 ≤ R ^ 2 * (t' * quad s (r * s) s x.1 x.2) :=
            mul_le_mul_of_nonneg_left hx_b.2 (sq_nonneg R)
        _ = t' * (R ^ 2 * quad s (r * s) s x.1 x.2) := by ring

end OMA.S_mo_360318_proof

open OMA.S_mo_360318_proof in
theorem OMA.solution : type_of% @OMA.S_mo_360318.main := by
  intro α β L a b hα0 hα1 hβ0 hβ1 hL ha0_pos ha0_b0 ha0_a1 ha_rec hb_rec r s
  set c := 1 + α - β
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 + α := by dsimp [c]; linarith
  have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hc1
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos hL (mul_pos (by nlinarith) (by nlinarith)))
  let M : ℕ → ℝ × ℝ × ℝ := fun n => (a (n + 1), b (n + 1), a n)
  have hM_rec : ∀ n, M (n + 1) = stepMap c α L (M n) := by
    intro n
    dsimp [M, stepMap]
    ext <;> simp [ha_rec n, hb_rec (n + 1), c]
  have hb1 : b 1 = (1 - β) * a 0 := by
    rw [hb_rec 0, ← ha0_b0]
    ring
  have hQ0_bounds : ∀ u v : ℝ,
      a 0 * β * (u ^ 2 + v ^ 2) ≤ quad (M 0).1 (M 0).2.1 (M 0).2.2 u v ∧
        quad (M 0).1 (M 0).2.1 (M 0).2.2 u v ≤ a 0 * (2 - β) * (u ^ 2 + v ^ 2) := by
    intro u v
    dsimp [M, quad]
    rw [← ha0_a1, hb1]
    constructor
    · have : a 0 * u ^ 2 + 2 * ((1 - β) * a 0) * u * v + a 0 * v ^ 2 -
          a 0 * β * (u ^ 2 + v ^ 2) = a 0 * (1 - β) * (u + v) ^ 2 := by ring
      nlinarith [sq_nonneg (u + v), mul_pos ha0_pos (sub_pos.mpr hβ1)]
    · have : a 0 * (2 - β) * (u ^ 2 + v ^ 2) -
          (a 0 * u ^ 2 + 2 * ((1 - β) * a 0) * u * v + a 0 * v ^ 2) =
          a 0 * (1 - β) * (u - v) ^ 2 := by ring
      nlinarith [sq_nonneg (u - v), mul_pos ha0_pos (sub_pos.mpr hβ1)]
  let t0 : ℝ := max (max ((s * (1 + r)) / (a 0 * β)) ((a 0 * (2 - β)) / (s * (1 - r)))) 1
  have ht0_1 : 1 ≤ t0 := le_max_right _ _
  have hM0_in : InBounds s r t0 (M 0) := by
    have haβ : 0 < a 0 * β := mul_pos ha0_pos hβ0
    have hsr : 0 < s * (1 - r) := mul_pos hs0 (sub_pos.mpr hr1)
    have h_t1 : s * (1 + r) / (a 0 * β) ≤ t0 := le_trans (le_max_left _ _) (le_max_left _ _)
    have h_t2 : a 0 * (2 - β) / (s * (1 - r)) ≤ t0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : s * (1 + r) ≤ t0 * (a 0 * β) := (div_le_iff₀ haβ).mp h_t1
    have h2 : a 0 * (2 - β) ≤ t0 * (s * (1 - r)) := (div_le_iff₀ hsr).mp h_t2
    intro u v
    have hs_b := quad_star_bounds hs0 hr0 u v
    have h0_b := hQ0_bounds u v
    have huv2 : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
    constructor
    · calc quad s (r * s) s u v ≤ s * (1 + r) * (u ^ 2 + v ^ 2) := hs_b.2
        _ ≤ (t0 * (a 0 * β)) * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right h1 huv2
        _ = t0 * (a 0 * β * (u ^ 2 + v ^ 2)) := by ring
        _ ≤ t0 * quad (M 0).1 (M 0).2.1 (M 0).2.2 u v :=
            mul_le_mul_of_nonneg_left h0_b.1 (le_trans zero_le_one ht0_1)
    · calc quad (M 0).1 (M 0).2.1 (M 0).2.2 u v ≤ a 0 * (2 - β) * (u ^ 2 + v ^ 2) := h0_b.2
        _ ≤ (t0 * (s * (1 - r))) * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right h2 huv2
        _ = t0 * (s * (1 - r) * (u ^ 2 + v ^ 2)) := by ring
        _ ≤ t0 * quad s (r * s) s u v :=
            mul_le_mul_of_nonneg_left hs_b.1 (le_trans zero_le_one ht0_1)
  have hMn_in0 : ∀ n, InBounds s r t0 (M n) := by
    intro n
    induction n with
    | zero => exact hM0_in
    | succ n ih => rw [hM_rec n]; exact inBounds_step hα0 hα1 hβ0 hβ1 hL ht0_1 ih
  let T : ℕ → Set ℝ := fun n => { t : ℝ | 1 ≤ t ∧ InBounds s r t (M n) }
  let τ : ℕ → ℝ := fun n => sInf (T n)
  have hT_nonempty : ∀ n, (T n).Nonempty := fun n => ⟨t0, ht0_1, hMn_in0 n⟩
  have hT_bdd : ∀ n, BddBelow (T n) := fun n => ⟨1, fun _ ht => ht.1⟩
  have hτ_ge1 : ∀ n, 1 ≤ τ n := fun n => le_csInf (hT_nonempty n) (fun _ ht => ht.1)
  have hτ_le_t0 : ∀ n, τ n ≤ t0 := fun n => csInf_le (hT_bdd n) ⟨ht0_1, hMn_in0 n⟩
  have hτ_in : ∀ n, InBounds s r (τ n) (M n) := by
    intro n u v
    have hq_nonneg : 0 ≤ quad s (r * s) s u v := by
      have := (quad_star_bounds hs0 hr0 u v).1
      nlinarith [sq_nonneg u, sq_nonneg v, mul_pos hs0 (sub_pos.mpr hr1)]
    have hM_nonneg : 0 ≤ quad (M n).1 (M n).2.1 (M n).2.2 u v := by
      have := (hMn_in0 n u v).1
      nlinarith [ht0_1]
    constructor
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      set δ := ε / (quad (M n).1 (M n).2.1 (M n).2.2 u v + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt (hT_nonempty n) (lt_add_of_pos_right (τ n) hδ)
      have hδM : δ * quad (M n).1 (M n).2.1 (M n).2.2 u v < ε := by
        have h1 : δ * quad (M n).1 (M n).2.1 (M n).2.2 u v ≤
            δ * (quad (M n).1 (M n).2.1 (M n).2.2 u v + 1) := by
          nlinarith
        have h2 : δ * (quad (M n).1 (M n).2.1 (M n).2.2 u v + 1) = ε := by
          dsimp [δ]; field_simp
        linarith [mul_pos hδ (by linarith : 0 < quad (M n).1 (M n).2.1 (M n).2.2 u v + 1),
          (by nlinarith : δ * quad (M n).1 (M n).2.1 (M n).2.2 u v < δ * (quad (M n).1 (M n).2.1 (M n).2.2 u v + 1))]
      calc quad s (r * s) s u v ≤ t * quad (M n).1 (M n).2.1 (M n).2.2 u v := (ht_mem.2 u v).1
        _ ≤ (τ n + δ) * quad (M n).1 (M n).2.1 (M n).2.2 u v :=
            mul_le_mul_of_nonneg_right ht_lt.le hM_nonneg
        _ = τ n * quad (M n).1 (M n).2.1 (M n).2.2 u v + δ * quad (M n).1 (M n).2.1 (M n).2.2 u v := by ring
        _ < τ n * quad (M n).1 (M n).2.1 (M n).2.2 u v + ε := by linarith
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      set δ := ε / (quad s (r * s) s u v + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt (hT_nonempty n) (lt_add_of_pos_right (τ n) hδ)
      have hδq : δ * quad s (r * s) s u v < ε := by
        have h2 : δ * (quad s (r * s) s u v + 1) = ε := by dsimp [δ]; field_simp
        nlinarith [hδ]
      calc quad (M n).1 (M n).2.1 (M n).2.2 u v ≤ t * quad s (r * s) s u v := (ht_mem.2 u v).2
        _ ≤ (τ n + δ) * quad s (r * s) s u v := mul_le_mul_of_nonneg_right ht_lt.le hq_nonneg
        _ = τ n * quad s (r * s) s u v + δ * quad s (r * s) s u v := by ring
        _ < τ n * quad s (r * s) s u v + ε := by linarith
  have hτ_anti : Antitone τ := by
    refine antitone_nat_of_succ_le fun n => ?_
    refine csInf_le (hT_bdd (n + 1)) ⟨hτ_ge1 n, ?_⟩
    rw [hM_rec n]
    exact inBounds_step hα0 hα1 hβ0 hβ1 hL (hτ_ge1 n) (hτ_in n)
  let t_inf : ℝ := ⨅ n, τ n
  have hτ_tendsto : Tendsto τ atTop (nhds t_inf) :=
    tendsto_atTop_ciInf hτ_anti ⟨1, Set.forall_mem_range.mpr hτ_ge1⟩
  have ht_inf_ge1 : 1 ≤ t_inf := le_ciInf hτ_ge1
  have ht_inf_le_τ : ∀ n, t_inf ≤ τ n := fun n => ciInf_le ⟨1, Set.forall_mem_range.mpr hτ_ge1⟩ n
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (s / t0) (t0 * s) ×ˢ (Set.Icc (-(t0 * s)) (t0 * s) ×ˢ Set.Icc (s / t0) (t0 * s))
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hM_mem_K : ∀ n, M n ∈ K := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5⟩ := inBounds_one_sub_mul_le hs0 hr0 hr1 ht0_1 (M n) (hMn_in0 n)
    exact ⟨⟨h1, h2⟩, ⟨abs_le.mp h5, ⟨h3, h4⟩⟩⟩
  have hM_tendsto : Tendsto M atTop (nhds (s, r * s, s)) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, h_ex⟩ := hnot
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (h_ex 0))
      (fun _ prev => Classical.choose (h_ex (prev + 1)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (h_ex (ψ k + 1))).1
    have hψ_not : ∀ k, ε ≤ dist (M (ψ k)) (s, r * s, s) := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (h_ex 0)).2
      | succ k => exact (Classical.choose_spec (h_ex (ψ k + 1))).2
    obtain ⟨M_inf, hM_inf_K, θ, hθ_mono, hθ_lim⟩ :=
      IsCompact.tendsto_subseq hK_compact (fun k => hM_mem_K (ψ k))
    let φ : ℕ → ℕ := ψ ∘ θ
    have hφ_mono : StrictMono φ := hψ_mono.comp hθ_mono
    have hφ_lim : Tendsto (fun k => M (φ k)) atTop (nhds M_inf) := hθ_lim
    have hM_inf_in : InBounds s r t_inf M_inf := by
      intro u v
      have h_ev1 : ∀ k, quad s (r * s) s u v ≤ τ (φ k) * quad (M (φ k)).1 (M (φ k)).2.1 (M (φ k)).2.2 u v :=
        fun k => (hτ_in (φ k) u v).1
      have h_ev2 : ∀ k, quad (M (φ k)).1 (M (φ k)).2.1 (M (φ k)).2.2 u v ≤ τ (φ k) * quad s (r * s) s u v :=
        fun k => (hτ_in (φ k) u v).2
      have h_lim_q : Tendsto (fun k => quad (M (φ k)).1 (M (φ k)).2.1 (M (φ k)).2.2 u v) atTop
          (nhds (quad M_inf.1 M_inf.2.1 M_inf.2.2 u v)) := by
        dsimp [quad]
        have h1 := (continuous_fst.continuousAt.tendsto).comp hφ_lim
        have h21 := ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hφ_lim
        have h22 := ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp hφ_lim
        exact ((h1.mul_const (u ^ 2)).add (((h21.const_mul 2).mul_const u).mul_const v)).add
          (h22.mul_const (v ^ 2))
      have hτ_φ : Tendsto (fun k => τ (φ k)) atTop (nhds t_inf) :=
        hτ_tendsto.comp hφ_mono.tendsto_atTop
      exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hτ_φ.mul h_lim_q) (Eventually.of_forall h_ev1),
        le_of_tendsto_of_tendsto h_lim_q (hτ_φ.mul tendsto_const_nhds) (Eventually.of_forall h_ev2)⟩
    have ht_inf_eq1 : t_inf = 1 := by
      by_contra hne
      have ht_gt1 : 1 < t_inf := lt_of_le_of_ne ht_inf_ge1 (Ne.symm hne)
      have hMinf_pos : M_inf.1 ≠ 0 := by
        have hlo := (inBounds_one_sub_mul_le hs0 hr0 hr1 ht_inf_ge1 M_inf hM_inf_in).1
        exact (lt_of_lt_of_le (div_pos hs0 (lt_trans zero_lt_one ht_gt1)) hlo).ne'
      let M₁ := stepMap c α L M_inf
      have hM1_pos : M₁.1 ≠ 0 := by
        have h1_in := inBounds_step hα0 hα1 hβ0 hβ1 hL ht_inf_ge1 hM_inf_in
        have hlo := (inBounds_one_sub_mul_le hs0 hr0 hr1 ht_inf_ge1 M₁ h1_in).1
        exact (lt_of_lt_of_le (div_pos hs0 (lt_trans zero_lt_one ht_gt1)) hlo).ne'
      let M₂ := stepMap c α L M₁
      have hM_φ2 : Tendsto (fun k => M (φ k + 2)) atTop (nhds M₂) := by
        have h_eq : (fun k => M (φ k + 2)) = fun k => stepMap c α L (stepMap c α L (M (φ k))) := by
          ext k <;> simp [hM_rec]
        rw [h_eq]
        exact (continuousAt_stepMap c α L M₁ hM1_pos).tendsto.comp
          ((continuousAt_stepMap c α L M_inf hMinf_pos).tendsto.comp hφ_lim)
      let S : Set (ℝ × ℝ) := { x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1 }
      have hS_compact : IsCompact S := by
        refine IsCompact.of_isClosed_subset
          ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
            (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_ ?_
        · exact isClosed_eq (by fun_prop) continuous_const
        · intro x hx
          simp only [S, Set.mem_ofPred_eq] at hx
          have hx1 : x.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.2]
          have hx2 : x.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.1]
          exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      have hS_ne : S.Nonempty := ⟨(1, 0), by simp [S]⟩
      let f_lo : ℝ × ℝ → ℝ := fun x =>
        t_inf * quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2 - quad s (r * s) s x.1 x.2
      let f_hi : ℝ × ℝ → ℝ := fun x =>
        t_inf * quad s (r * s) s x.1 x.2 - quad M₂.1 M₂.2.1 M₂.2.2 x.1 x.2
      have hf_lo_cont : Continuous f_lo := by dsimp [f_lo, quad]; fun_prop
      have hf_hi_cont : Continuous f_hi := by dsimp [f_hi, quad]; fun_prop
      obtain ⟨x_lo, hx_lo_S, hx_lo_min⟩ := hS_compact.exists_isMinOn hS_ne hf_lo_cont.continuousOn
      obtain ⟨x_hi, hx_hi_S, hx_hi_min⟩ := hS_compact.exists_isMinOn hS_ne hf_hi_cont.continuousOn
      have hx_lo_ne : x_lo.1 ≠ 0 ∨ x_lo.2 ≠ 0 := by
        by_contra h0
        push Not at h0
        simp only [S, Set.mem_ofPred_eq, h0.1, h0.2, zero_pow (by decide : 2 ≠ 0), add_zero] at hx_lo_S
        linarith
      have hx_hi_ne : x_hi.1 ≠ 0 ∨ x_hi.2 ≠ 0 := by
        by_contra h0
        push Not at h0
        simp only [S, Set.mem_ofPred_eq, h0.1, h0.2, zero_pow (by decide : 2 ≠ 0), add_zero] at hx_hi_S
        linarith
      have h_strict_lo := (inBounds_strict_two_step hα0 hα1 hβ0 hβ1 hL ht_gt1 hM_inf_in x_lo.1 x_lo.2 hx_lo_ne).1
      have h_strict_hi := (inBounds_strict_two_step hα0 hα1 hβ0 hβ1 hL ht_gt1 hM_inf_in x_hi.1 x_hi.2 hx_hi_ne).2
      set δ := min (f_lo x_lo) (f_hi x_hi)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr h_strict_lo) (sub_pos.mpr h_strict_hi)
      have hM2_in := inBounds_step hα0 hα1 hβ0 hβ1 hL ht_inf_ge1
        (inBounds_step hα0 hα1 hβ0 hβ1 hL ht_inf_ge1 hM_inf_in)
      have h_err_small : ∀ᶠ k in atTop,
          |((M (φ k + 2)).1 - M₂.1)| + 2 * |((M (φ k + 2)).2.1 - M₂.2.1)| +
            |((M (φ k + 2)).2.2 - M₂.2.2)| < δ / (2 * (t_inf + 1)) := by
        have h1 : Tendsto (fun k => |(M (φ k + 2)).1 - M₂.1|) atTop (nhds 0) := by
          simpa using ((continuous_fst.continuousAt.tendsto.comp hM_φ2).sub_const M₂.1).abs
        have h21 : Tendsto (fun k => |(M (φ k + 2)).2.1 - M₂.2.1|) atTop (nhds 0) := by
          simpa using (((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hM_φ2).sub_const
            M₂.2.1).abs
        have h22 : Tendsto (fun k => |(M (φ k + 2)).2.2 - M₂.2.2|) atTop (nhds 0) := by
          simpa using (((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hM_φ2).sub_const
            M₂.2.2).abs
        have hsum : Tendsto (fun k => |((M (φ k + 2)).1 - M₂.1)| +
            2 * |((M (φ k + 2)).2.1 - M₂.2.1)| + |((M (φ k + 2)).2.2 - M₂.2.2)|) atTop (nhds 0) := by
          simpa using (h1.add (tendsto_const_nhds.mul h21)).add h22
        exact hsum.eventually (gt_mem_nhds (div_pos hδ_pos (by linarith [ht_inf_ge1])))
      obtain ⟨k, hk⟩ := h_err_small.exists
      obtain ⟨t', ht'_ge1, ht'_lt, hk_in⟩ := inBounds_perturb hs0 hr0 hr1 ht_gt1 hδ_pos M₂
        (M (φ k + 2)) hM2_in (fun x hx => le_trans (min_le_left _ _) (hx_lo_min hx))
        (fun x hx => le_trans (min_le_right _ _) (hx_hi_min hx)) hk
      have hτ_le : τ (φ k + 2) ≤ t' := csInf_le (hT_bdd (φ k + 2)) ⟨ht'_ge1, hk_in⟩
      linarith [ht_inf_le_τ (φ k + 2)]
    rw [ht_inf_eq1] at hM_inf_in
    have h10 := hM_inf_in 1 0
    have h01 := hM_inf_in 0 1
    have h11 := hM_inf_in 1 1
    simp only [one_mul, quad, one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_add] at h10 h01 h11
    have h_p : M_inf.1 = s := le_antisymm h10.2 h10.1
    have h_w : M_inf.2.2 = s := le_antisymm h01.2 h01.1
    have h_q : M_inf.2.1 = r * s := by linarith
    have hM_inf_eq : M_inf = (s, r * s, s) := by ext <;> simp [h_p, h_q, h_w]
    rw [hM_inf_eq, Metric.tendsto_atTop] at hφ_lim
    obtain ⟨K₀, hK₀⟩ := hφ_lim ε hε
    exact absurd (hK₀ K₀ le_rfl) (not_lt.mpr (hψ_not (θ K₀)))
  exact Tendsto.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hM_tendsto)
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hM_tendsto)
