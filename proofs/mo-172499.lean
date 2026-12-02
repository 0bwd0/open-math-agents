import OMAStatements.S_mo_172499
import Mathlib

open OMA.S_mo_172499 intervalIntegral Filter Topology

namespace OMA.W172499

lemma anti {g : ℝ → ℝ → ℝ} (hg : Allocation g) {x : ℝ} (hx : x ∈ OMA.S_mo_172499.unitInterval) :
    AntitoneOn (fun t => g x t) OMA.S_mo_172499.unitInterval := by
  intro a ha b hb hab
  have h1 := hg.2.1 x hx a ha
  have h2 := hg.2.1 x hx b hb
  have h3 := hg.2.2 x hx ha hb hab
  simp only at h3 ⊢
  linarith

lemma ii1 {g : ℝ → ℝ → ℝ} (hg : Allocation g) {y a b : ℝ} (hy : y ∈ OMA.S_mo_172499.unitInterval)
    (ha : a ∈ OMA.S_mo_172499.unitInterval) (hb : b ∈ OMA.S_mo_172499.unitInterval) :
    IntervalIntegrable (fun t => g t y) MeasureTheory.volume a b :=
  ((hg.2.2 y hy).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma ii2 {g : ℝ → ℝ → ℝ} (hg : Allocation g) {x a b : ℝ} (hx : x ∈ OMA.S_mo_172499.unitInterval)
    (ha : a ∈ OMA.S_mo_172499.unitInterval) (hb : b ∈ OMA.S_mo_172499.unitInterval) :
    IntervalIntegrable (fun t => g x t) MeasureTheory.volume a b :=
  ((anti hg hx).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma m0 : (0 : ℝ) ∈ OMA.S_mo_172499.unitInterval := by simp [OMA.S_mo_172499.unitInterval]
lemma m1 : (1 : ℝ) ∈ OMA.S_mo_172499.unitInterval := by simp [OMA.S_mo_172499.unitInterval]

/-- integral of g t x over 0..y, for y ≤ x, under C1 -/
lemma L {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    (C1 : ∀ x ∈ OMA.S_mo_172499.unitInterval, ∀ y ∈ OMA.S_mo_172499.unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0)
    {x y : ℝ} (hx : x ∈ OMA.S_mo_172499.unitInterval) (hy : y ∈ OMA.S_mo_172499.unitInterval) (hyx : y ≤ x) :
    (∫ t in (0:ℝ)..y, g t x) = -(y * g x 0 + (∫ t in (0:ℝ)..y, g 1 t) - y * g 1 0) := by
  have hy0 : 0 ≤ y := hy.1
  have e : (∫ t in (0:ℝ)..y, g t x) = ∫ t in (0:ℝ)..y, -(g x 0 + g 1 t - g 1 0) := by
    apply integral_congr_ae
    filter_upwards [MeasureTheory.volume.ae_ne x] with t hne ht
    rw [Set.uIoc_of_le hy0] at ht
    have ht' : t ∈ OMA.S_mo_172499.unitInterval := ⟨ht.1.le, by linarith [ht.2, hx.2]⟩
    have hlt : t < x := lt_of_le_of_ne (ht.2.trans hyx) hne
    rw [hg.2.1 t ht' x hx, C1 x hx t ht' hlt]
  rw [e, integral_neg, integral_sub ((intervalIntegrable_const).add (ii2 hg m1 m0 hy))
    intervalIntegrable_const, integral_add intervalIntegrable_const (ii2 hg m1 m0 hy)]
  simp only [integral_const, smul_eq_mul, sub_zero]

def d (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := g x y - g x 0 - g 1 y + g 1 0

lemma key {g : ℝ → ℝ → ℝ} (hg : Allocation g) (hB : Balanced g) {x y : ℝ}
    (hx : x ∈ OMA.S_mo_172499.unitInterval) (hy : y ∈ OMA.S_mo_172499.unitInterval) :
    (x - y) * d g x y + (∫ t in x..1, d g t y) + (∫ t in (0:ℝ)..y, d g x t) = 0 := by
  obtain ⟨a, b, h⟩ := hB
  have E1 := h x hx y hy
  have E2 := h x hx 0 m0
  have E3 := h 1 m1 y hy
  have E4 := h 1 m1 0 m0
  simp only [payment, integral_same, zero_mul, sub_zero, one_mul] at E1 E2 E3 E4
  have I1 : (∫ t in x..1, d g t y) = (∫ t in (0:ℝ)..1, g t y) - (∫ t in (0:ℝ)..x, g t y)
      - ((∫ t in (0:ℝ)..1, g t 0) - (∫ t in (0:ℝ)..x, g t 0)) - (1 - x) * (g 1 y - g 1 0) := by
    rw [integral_interval_sub_left (ii1 hg hy m0 m1) (ii1 hg hy m0 hx),
      integral_interval_sub_left (ii1 hg m0 m0 m1) (ii1 hg m0 m0 hx)]
    unfold d
    rw [integral_add (((ii1 hg hy hx m1).sub (ii1 hg m0 hx m1)).sub intervalIntegrable_const)
      intervalIntegrable_const, integral_sub ((ii1 hg hy hx m1).sub (ii1 hg m0 hx m1))
      intervalIntegrable_const, integral_sub (ii1 hg hy hx m1) (ii1 hg m0 hx m1)]
    simp only [integral_const, smul_eq_mul]
    ring
  have I2 : (∫ t in (0:ℝ)..y, d g x t) = -(∫ t in (0:ℝ)..y, g t x) - y * g x 0
      + (∫ t in (0:ℝ)..y, g t 1) + y * g 1 0 := by
    have s1 : (∫ t in (0:ℝ)..y, g x t) = -(∫ t in (0:ℝ)..y, g t x) := by
      rw [← integral_neg]
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy.1] at ht
      exact hg.2.1 x hx t ⟨ht.1, ht.2.trans hy.2⟩
    have s2 : (∫ t in (0:ℝ)..y, g 1 t) = -(∫ t in (0:ℝ)..y, g t 1) := by
      rw [← integral_neg]
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy.1] at ht
      exact hg.2.1 1 m1 t ⟨ht.1, ht.2.trans hy.2⟩
    unfold d
    rw [integral_add (((ii2 hg hx m0 hy).sub intervalIntegrable_const).sub (ii2 hg m1 m0 hy))
      intervalIntegrable_const, integral_sub ((ii2 hg hx m0 hy).sub intervalIntegrable_const)
      (ii2 hg m1 m0 hy), integral_sub (ii2 hg hx m0 hy) intervalIntegrable_const, s1, s2]
    simp only [integral_const, smul_eq_mul, sub_zero]
    ring
  have k1 := hg.2.1 y hy x hx
  have k2 := hg.2.1 y hy 1 m1
  rw [I1, I2]
  unfold d
  linear_combination E1 - E2 - E3 + E4 - y * k1 + y * k2

lemma dbound {g : ℝ → ℝ → ℝ} (hg : Allocation g) {x y : ℝ}
    (hx : x ∈ OMA.S_mo_172499.unitInterval) (hy : y ∈ OMA.S_mo_172499.unitInterval) : |d g x y| ≤ 2 := by
  have a1 := abs_le.mp (hg.1 x hx y hy)
  have a2 := abs_le.mp (hg.1 x hx 0 m0)
  have a3 := abs_le.mp (hg.1 1 m1 y hy)
  have a4 := abs_le.mp (hg.1 1 m1 0 m0)
  unfold d
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

lemma gron {g : ℝ → ℝ → ℝ} (hg : Allocation g) (hB : Balanced g) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∀ x ∈ OMA.S_mo_172499.unitInterval, ∀ y ∈ OMA.S_mo_172499.unitInterval, δ ≤ x - y →
      |d g x y| ≤ 2 * (((2 / δ) * (1 - x + y)) ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro x hx y hy _
    simpa using dbound hg hx hy
  | succ n ih =>
    intro x hx y hy hxy
    have hk := key hg hB hx hy
    have hxy' : 0 < x - y := lt_of_lt_of_le hδ hxy
    set K := 2 / δ with hK
    have hKpos : 0 < K := by positivity
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    set c := 2 * K ^ n / n.factorial with hc
    have hc0 : 0 ≤ c := by positivity
    have B1 : |∫ t in x..1, d g t y| ≤ ∫ t in x..1, c * ((1 + y) - t) ^ n := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hx.2
      · refine Eventually.of_forall (fun t ht => ?_)
        have ht' : t ∈ OMA.S_mo_172499.unitInterval := ⟨hx.1.trans ht.1.le, ht.2⟩
        have := ih t ht' y hy (by linarith [ht.1])
        rw [Real.norm_eq_abs]
        refine this.trans (le_of_eq ?_)
        rw [hc, mul_pow]
        ring_nf
      · exact (by fun_prop : Continuous fun t : ℝ => c * ((1 + y) - t) ^ n).intervalIntegrable _ _
    have B2 : |∫ t in (0:ℝ)..y, d g x t| ≤ ∫ t in (0:ℝ)..y, c * ((1 - x) + t) ^ n := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hy.1
      · refine Eventually.of_forall (fun t ht => ?_)
        have ht' : t ∈ OMA.S_mo_172499.unitInterval := ⟨ht.1.le, ht.2.trans hy.2⟩
        have := ih x hx t ht' (by linarith [ht.2])
        rw [Real.norm_eq_abs]
        refine this.trans (le_of_eq ?_)
        rw [hc, mul_pow]
        ring_nf
      · exact (by fun_prop : Continuous fun t : ℝ => c * ((1 - x) + t) ^ n).intervalIntegrable _ _
    have J1 : (∫ t in x..1, c * ((1 + y) - t) ^ n)
        = c * (((1 + y - x) ^ (n + 1) - y ^ (n + 1)) / (n + 1)) := by
      rw [integral_const_mul, integral_comp_sub_left (fun t => t ^ n), integral_pow]
      ring_nf
    have J2 : (∫ t in (0:ℝ)..y, c * ((1 - x) + t) ^ n)
        = c * (((1 - x + y) ^ (n + 1) - (1 - x) ^ (n + 1)) / (n + 1)) := by
      rw [integral_const_mul, integral_comp_add_left (fun t => t ^ n), integral_pow]
      ring_nf
    have hs : 0 ≤ 1 - x + y := by linarith [hx.2, hy.1]
    have p1 : 0 ≤ y ^ (n + 1) := pow_nonneg hy.1 _
    have p2 : 0 ≤ (1 - x) ^ (n + 1) := pow_nonneg (by linarith [hx.2]) _
    have hn : (0 : ℝ) < n + 1 := by positivity
    have tot : (x - y) * |d g x y| ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) := by
      have : (x - y) * d g x y = -((∫ t in x..1, d g t y) + (∫ t in (0:ℝ)..y, d g x t)) := by
        linarith
      rw [← abs_of_pos hxy', ← abs_mul, this, abs_neg]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add B1 B2).trans ?_
      rw [J1, J2, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hc0
      rw [← add_div, div_le_div_iff_of_pos_right hn]
      have e : 1 + y - x = 1 - x + y := by ring
      rw [e]
      linarith
    have tot2 : δ * |d g x y| ≤ c * (2 * (1 - x + y) ^ (n + 1) / (n + 1)) :=
      (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans tot
    calc |d g x y| = (1 / δ) * (δ * |d g x y|) := by field_simp
      _ ≤ (1 / δ) * (c * (2 * (1 - x + y) ^ (n + 1) / (n + 1))) :=
          mul_le_mul_of_nonneg_left tot2 (by positivity)
      _ = 2 * ((K * (1 - x + y)) ^ (n + 1) / ((n + 1).factorial : ℕ)) := by
          have hδ0 : δ ≠ 0 := hδ.ne'
          have h1 : 1 / δ = K / 2 := by rw [hK]; field_simp
          rw [h1, hc, Nat.factorial_succ, mul_pow]
          push_cast
          field_simp
          ring

lemma C1of {g : ℝ → ℝ → ℝ} (hg : Allocation g) (hB : Balanced g) :
    ∀ x ∈ OMA.S_mo_172499.unitInterval, ∀ y ∈ OMA.S_mo_172499.unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0 := by
  intro x hx y hy hxy
  have hδ : 0 < x - y := by linarith
  have hb : ∀ n : ℕ, |d g x y| ≤ 2 * (((2 / (x - y)) * (1 - x + y)) ^ n / n.factorial) :=
    fun n => gron hg hB hδ n x hx y hy le_rfl
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop ((2 / (x - y)) * (1 - x + y))).const_mul 2
  rw [mul_zero] at ht
  have h0 : |d g x y| ≤ 0 := ge_of_tendsto' ht hb
  have : d g x y = 0 := abs_nonpos_iff.mp h0
  unfold d at this
  linarith

lemma C2of {g : ℝ → ℝ → ℝ} (hg : Allocation g) (hB : Balanced g)
    (C1 : ∀ x ∈ OMA.S_mo_172499.unitInterval, ∀ y ∈ OMA.S_mo_172499.unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0)
    (x : ℝ) (hx : x ∈ OMA.S_mo_172499.unitInterval) :
    (∫ t in (0:ℝ)..x, g t 0) = ∫ t in (0:ℝ)..x, (g 1 0 - g 1 t) := by
  obtain ⟨a, b, h⟩ := hB
  have E1 := h 0 m0 x hx
  have E2 := h 0 m0 0 m0
  have E3 := h 1 m1 x hx
  have E4 := h 1 m1 0 m0
  simp only [payment, integral_same, zero_mul, sub_zero, one_mul] at E1 E2 E3 E4
  have S1 : (∫ t in (0:ℝ)..1, g t x) = (∫ t in (0:ℝ)..x, g t x) + ∫ t in x..1, g t x :=
    (integral_add_adjacent_intervals (ii1 hg hx m0 hx) (ii1 hg hx hx m1)).symm
  have S2 : (∫ t in x..1, g t x) = (∫ t in x..1, g t 0) + (1 - x) * (g 1 x - g 1 0) := by
    have : (∫ t in x..1, g t x) = ∫ t in x..1, (g t 0 + (g 1 x - g 1 0)) := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun t ht => ?_)
      rw [Set.uIoc_of_le hx.2] at ht
      have ht' : t ∈ OMA.S_mo_172499.unitInterval := ⟨hx.1.trans ht.1.le, ht.2⟩
      rw [C1 t ht' x hx ht.1]
      ring
    rw [this, integral_add (ii1 hg m0 hx m1) intervalIntegrable_const]
    simp only [integral_const, smul_eq_mul]
  have S3 : (∫ t in (0:ℝ)..1, g t 0) = (∫ t in (0:ℝ)..x, g t 0) + ∫ t in x..1, g t 0 :=
    (integral_add_adjacent_intervals (ii1 hg m0 m0 hx) (ii1 hg m0 hx m1)).symm
  have S4 := L hg C1 hx hx le_rfl
  have S5 : (∫ t in (0:ℝ)..x, g t 1) = -(∫ t in (0:ℝ)..x, g 1 t) := by
    rw [← integral_neg]
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    exact hg.2.1 t ⟨ht.1, ht.2.trans hx.2⟩ 1 m1
  have k1 := hg.2.1 x hx 1 m1
  rw [integral_sub intervalIntegrable_const (ii2 hg m1 m0 hx)]
  simp only [integral_const, smul_eq_mul, sub_zero]
  rw [S1, S2, S4, S5, k1] at E3
  rw [S3] at E4
  linear_combination (1/2 : ℝ) * (E3 - E1 + E2 - E4)

lemma S {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    (C1 : ∀ x ∈ OMA.S_mo_172499.unitInterval, ∀ y ∈ OMA.S_mo_172499.unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0)
    (C2 : ∀ x ∈ OMA.S_mo_172499.unitInterval, (∫ t in (0:ℝ)..x, g t 0) = ∫ t in (0:ℝ)..x, (g 1 0 - g 1 t))
    {x y : ℝ} (hx : x ∈ OMA.S_mo_172499.unitInterval) (hy : y ∈ OMA.S_mo_172499.unitInterval) (hyx : y ≤ x) :
    payment g x y + payment g y x = (x * g x 0 - ∫ t in (0:ℝ)..x, g t 0)
      + (y * g y 0 - ∫ t in (0:ℝ)..y, g t 0) := by
  have C2' : ∀ z ∈ OMA.S_mo_172499.unitInterval,
      (∫ t in (0:ℝ)..z, g t 0) = z * g 1 0 - ∫ t in (0:ℝ)..z, g 1 t := by
    intro z hz
    rw [C2 z hz, integral_sub intervalIntegrable_const (ii2 hg m1 m0 hz)]
    simp only [integral_const, smul_eq_mul, sub_zero]
  have Cx := C2' x hx
  have Cy := C2' y hy
  unfold payment
  rcases eq_or_lt_of_le hyx with heq | hlt
  · subst heq
    have hz : g y y = 0 := by have := hg.2.1 y hy y hy; linarith
    rw [hz, L hg C1 hy hy le_rfl]
    linear_combination (2 : ℝ) * Cy
  · have A1 : (∫ t in (0:ℝ)..x, g t y) = (∫ t in (0:ℝ)..y, g t y) + ∫ t in y..x, g t y :=
      (integral_add_adjacent_intervals (ii1 hg hy m0 hy) (ii1 hg hy hy hx)).symm
    have A2 : (∫ t in y..x, g t y) = (∫ t in y..x, g t 0) + (x - y) * (g 1 y - g 1 0) := by
      have : (∫ t in y..x, g t y) = ∫ t in y..x, (g t 0 + (g 1 y - g 1 0)) := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun t ht => ?_)
        rw [Set.uIoc_of_le hyx] at ht
        have ht' : t ∈ OMA.S_mo_172499.unitInterval := ⟨hy.1.trans ht.1.le, ht.2.trans hx.2⟩
        rw [C1 t ht' y hy ht.1]
        ring
      rw [this, integral_add (ii1 hg m0 hy hx) intervalIntegrable_const]
      simp only [integral_const, smul_eq_mul]
    have A3 : (∫ t in (0:ℝ)..x, g t 0) = (∫ t in (0:ℝ)..y, g t 0) + ∫ t in y..x, g t 0 :=
      (integral_add_adjacent_intervals (ii1 hg m0 m0 hy) (ii1 hg m0 hy hx)).symm
    have A4 := L hg C1 hy hy le_rfl
    have A5 := L hg C1 hx hy hyx
    have k1 := hg.2.1 y hy x hx
    have k2 := C1 x hx y hy hlt
    rw [A1, A2, A4, A5, k1, k2]
    rw [A3] at Cx ⊢
    linear_combination (2 : ℝ) * Cy

end OMA.W172499

open OMA.W172499 in
theorem OMA.solution : type_of% @OMA.S_mo_172499.main := by
  intro g hg
  constructor
  · intro hB
    have C1 := C1of hg hB
    exact ⟨C1, C2of hg hB C1⟩
  · rintro ⟨C1, C2⟩
    refine ⟨fun z => -(z * g z 0 - ∫ t in (0:ℝ)..z, g t 0),
      fun z => -(z * g z 0 - ∫ t in (0:ℝ)..z, g t 0), ?_⟩
    intro x hx y hy
    rcases le_total y x with h | h
    · have := S hg C1 C2 hx hy h
      linarith
    · have := S hg C1 C2 hy hx h
      linarith
