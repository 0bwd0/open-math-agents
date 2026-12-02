import OMAStatements.S_mo_438057
import Mathlib

open OMA.S_mo_438057

theorem OMA.prof_mono (c r s : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hrs : r ≤ s) :
    profile c r ≤ profile c s := by
  unfold profile
  have hs : 0 ≤ s := le_trans hr hrs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (s - r) * (c * (s + r) + 2 * r * s) := by
    apply mul_nonneg <;> nlinarith
  nlinarith [mul_nonneg hc.le h1]

theorem OMA.prof_eq (c r : ℝ) (hc : 0 < c) (hr : 0 ≤ r) :
    profile c r = c / 4 * r - c ^ 2 / 8 + c ^ 3 / 8 * (1 / (c + 2 * r)) := by
  unfold profile
  have : 0 < c + 2 * r := by linarith
  field_simp
  ring

theorem OMA.inv_conv (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 1 / (a * p + b * q) ≤ a * (1 / p) + b * (1 / q) := by
  have hpq : 0 < a * p + b * q := by
    have hm : 0 < min p q := lt_min hp hq
    have h1 : a * min p q ≤ a * p := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h2 : b * min p q ≤ b * q := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    have h3 : a * min p q + b * min p q = min p q := by rw [← add_mul, hab, one_mul]
    linarith
  rw [mul_one_div, mul_one_div, div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ hpq (by positivity)]
  have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p - q)), mul_pos hp hq]

theorem OMA.prof_conv (c x y a b : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    profile c (a * x + b * y) ≤ a * profile c x + b * profile c y := by
  have hxy : 0 ≤ a * x + b * y := by positivity
  rw [OMA.prof_eq c _ hc hxy, OMA.prof_eq c _ hc hx, OMA.prof_eq c _ hc hy]
  have key := OMA.inv_conv (c + 2 * x) (c + 2 * y) a b (by linarith) (by linarith) ha hb hab
  have e : a * (c + 2 * x) + b * (c + 2 * y) = c + 2 * (a * x + b * y) := by
    have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [this]
  rw [e] at key
  have hc3 : 0 ≤ c ^ 3 / 8 := by positivity
  have := mul_le_mul_of_nonneg_left key hc3
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [this]

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hVc hVlow
  have key : ∀ y, ∀ t : ℝ, 0 < t → t ≤ 1 → t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6 ≤ V y := by
    intro y t ht0 ht1
    have h1 := hVlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    have h2 : V (t • y) ≤ t * V y := by
      have := hVc.2 (Set.mem_univ y) (Set.mem_univ 0) ht0.le (by linarith : 0 ≤ 1 - t) (by ring)
      simpa [hV0] using this
    have e : t * (t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6)
        = (t * ‖A y‖) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 := by ring
    have h3 : t * (t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6) ≤ t * V y := by
      rw [e]; linarith
    exact le_of_mul_le_mul_left h3 ht0
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hn : ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖ := by
      rw [map_add, map_smul, map_smul]
      calc _ ≤ ‖a • A x‖ + ‖b • A y‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc profile c ‖A (a • x + b • y)‖ ≤ profile c (a * ‖A x‖ + b * ‖A y‖) :=
          OMA.prof_mono c _ _ hc (norm_nonneg _) hn
      _ ≤ a * profile c ‖A x‖ + b * profile c ‖A y‖ :=
          OMA.prof_conv c _ _ a b hc (norm_nonneg _) (norm_nonneg _) ha hb hab
  · intro y
    have hy := hA y
    set r := ‖A y‖ with hr
    set u := ‖y‖ with hu
    have hr0 : 0 ≤ r := norm_nonneg _
    have hu0 : 0 ≤ u := norm_nonneg _
    rcases hr0.eq_or_lt with h | h
    · have hu3 : u ^ 3 = 0 := by
        rw [← h] at hy
        have : 0 ≤ u ^ 3 := by positivity
        nlinarith
      have := key y 1 one_pos le_rfl
      rw [← hr, ← hu, hu3, ← h] at this
      unfold profile
      rw [← h]
      simpa using this
    · rcases le_or_gt r (3 * c / 2) with h2 | h2
      · have k := key y 1 one_pos le_rfl
        rw [← hr, ← hu] at k
        have hX : profile c r ≤ r ^ 2 / 2 - u ^ 3 / 6 := by
          unfold profile
          rw [div_le_iff₀ (by positivity)]
          have ha' : 0 ≤ (r ^ 3 - c * u ^ 3) * (c + 2 * r) := by
            apply mul_nonneg <;> nlinarith
          have hb' : 0 ≤ r ^ 3 * (5 * c - 2 * r) := by
            apply mul_nonneg <;> [positivity; linarith]
          have hcx : 0 ≤ c * ((r ^ 2 / 2 - u ^ 3 / 6) * (2 * (c + 2 * r)) - c * r ^ 2) := by
            nlinarith
          have := nonneg_of_mul_nonneg_right (by linarith [hcx] : 0 ≤ c * ((r ^ 2 / 2 - u ^ 3 / 6) * (2 * (c + 2 * r)) - c * r ^ 2)) hc
          linarith
        linarith
      · set t := 3 * c / (2 * r) with ht
        have ht0 : 0 < t := by positivity
        have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
        have k := key y t ht0 ht1
        rw [← hr, ← hu] at k
        have e : t * r ^ 2 / 2 - t ^ 2 * u ^ 3 / 6 = 3 * c * r / 4 - 3 * c ^ 2 * u ^ 3 / (8 * r ^ 2) := by
          rw [ht]; field_simp; ring
        have f1 : 3 * c ^ 2 * u ^ 3 / (8 * r ^ 2) ≤ 3 * c * r / 8 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 3 * c)]
        have f2 : profile c r ≤ 3 * c * r / 8 := by
          unfold profile
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hc h, mul_pos (mul_pos hc h) h]
        linarith
