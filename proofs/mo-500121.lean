import OMAStatements.S_mo_500121
import Mathlib

namespace OMA.W500121

open RealInnerProductSpace Filter Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def F (w b : E) (p : E) : ℝ := ‖p‖ ^ 2 + Real.sqrt (⟪b, p⟫ ^ 2 + ⟪w, p⟫ ^ 4)

def Ks (w b : E) : Set E := {p | F w b p ≤ 1}

lemma sqrt_conv (θ φ b1 b2 a1 a2 : ℝ) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (h1 : θ + φ = 1) :
    Real.sqrt ((θ * b1 + φ * b2) ^ 2 + (θ * a1 + φ * a2) ^ 4) ≤
      θ * Real.sqrt (b1 ^ 2 + a1 ^ 4) + φ * Real.sqrt (b2 ^ 2 + a2 ^ 4) := by
  set s := θ * a1 ^ 2 + φ * a2 ^ 2
  have hs0 : 0 ≤ (θ * a1 + φ * a2) ^ 2 := sq_nonneg _
  have hs : (θ * a1 + φ * a2) ^ 2 ≤ s := by
    have : s - (θ * a1 + φ * a2) ^ 2 = θ * φ * (a1 - a2) ^ 2 := by
      have hφ' : φ = 1 - θ := by linarith
      subst hφ'; simp only [s]; ring
    have : 0 ≤ θ * φ * (a1 - a2) ^ 2 := by positivity
    linarith
  have h4 : (θ * a1 + φ * a2) ^ 4 ≤ s ^ 2 := by
    have : (θ * a1 + φ * a2) ^ 4 = ((θ * a1 + φ * a2) ^ 2) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hs0 hs 2
  set r1 := Real.sqrt (b1 ^ 2 + a1 ^ 4)
  set r2 := Real.sqrt (b2 ^ 2 + a2 ^ 4)
  have hr1 : r1 ^ 2 = b1 ^ 2 + a1 ^ 4 := Real.sq_sqrt (by positivity)
  have hr2 : r2 ^ 2 = b2 ^ 2 + a2 ^ 4 := Real.sq_sqrt (by positivity)
  have hr1n : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr2n : 0 ≤ r2 := Real.sqrt_nonneg _
  have hcs : b1 * b2 + a1 ^ 2 * a2 ^ 2 ≤ r1 * r2 := by
    rw [show r1 * r2 = Real.sqrt ((b1 ^ 2 + a1 ^ 4) * (b2 ^ 2 + a2 ^ 4)) by
      rw [Real.sqrt_mul (by positivity)]]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (b1 * a2 ^ 2 - b2 * a1 ^ 2)]
  calc Real.sqrt ((θ * b1 + φ * b2) ^ 2 + (θ * a1 + φ * a2) ^ 4)
      ≤ Real.sqrt ((θ * b1 + φ * b2) ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ ≤ θ * r1 + φ * r2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (θ * r1 + φ * r2) ^ 2 = θ ^ 2 * r1 ^ 2 + φ ^ 2 * r2 ^ 2 + 2 * θ * φ * (r1 * r2) := by
        ring
      rw [this, hr1, hr2]
      have hθφ : 0 ≤ 2 * θ * φ := by positivity
      have := mul_le_mul_of_nonneg_left hcs hθφ
      simp only [s]
      nlinarith

lemma normsq_comb (p q : E) (θ φ : ℝ) :
    ‖θ • p + φ • q‖ ^ 2 = θ ^ 2 * ‖p‖ ^ 2 + 2 * θ * φ * ⟪p, q⟫ + φ ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

lemma F_comb (w b p q : E) (θ φ : ℝ) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (h1 : θ + φ = 1) :
    F w b (θ • p + φ • q) + θ * φ * ‖p - q‖ ^ 2 ≤ θ * F w b p + φ * F w b q := by
  unfold F
  have hn := normsq_comb p q θ φ
  have hd : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫ + ‖q‖ ^ 2 := norm_sub_sq_real p q
  have hb : ⟪b, θ • p + φ • q⟫ = θ * ⟪b, p⟫ + φ * ⟪b, q⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hw : ⟪w, θ • p + φ • q⟫ = θ * ⟪w, p⟫ + φ * ⟪w, q⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hb, hw]
  have hs := sqrt_conv θ φ ⟪b, p⟫ ⟪b, q⟫ ⟪w, p⟫ ⟪w, q⟫ hθ hφ h1
  have hφ' : φ = 1 - θ := by linarith
  rw [hn, hd]
  subst hφ'
  nlinarith

lemma F_cont (w b : E) : Continuous (F w b) := by
  unfold F; fun_prop

lemma normsq_le_F (w b p : E) : ‖p‖ ^ 2 ≤ F w b p := by
  unfold F; have := Real.sqrt_nonneg (⟪b, p⟫ ^ 2 + ⟪w, p⟫ ^ 4); linarith

lemma Ks_compact (w b : E) : IsCompact (Ks w b) := by
  refine (isCompact_closedBall (0 : E) 1).of_isClosed_subset
    (isClosed_le (F_cont w b) continuous_const) ?_
  intro p hp
  simp only [Metric.mem_closedBall, dist_zero_right]
  have h1 := normsq_le_F w b p
  have h2 : F w b p ≤ 1 := hp
  nlinarith [norm_nonneg p]

lemma Ks_convex (w b : E) : Convex ℝ (Ks w b) := by
  intro p hp q hq θ φ hθ hφ h1
  have := F_comb w b p q θ φ hθ hφ h1
  have h2 : F w b p ≤ 1 := hp
  have h3 : F w b q ≤ 1 := hq
  show F w b (θ • p + φ • q) ≤ 1
  have : 0 ≤ θ * φ * ‖p - q‖ ^ 2 := by positivity
  nlinarith

lemma exists_pos_lt (g : ℝ → ℝ) (hg : ContinuousAt g 0) (h0 : g 0 < 1) :
    ∃ t > 0, g t < 1 := by
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), g t < 1 := hg.eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, hδ' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith

lemma exists_pos_lt_of_deriv (g : ℝ → ℝ) (d : ℝ) (hg : HasDerivAt g d 0) (hd : d < 0) :
    ∃ t > 0, g t < g 0 := by
  have h := hg.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 := h.eventually (gt_mem_nhds hd)
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2⟩ := (hev.and hev2).exists
  refine ⟨t, h2, ?_⟩
  rw [smul_eq_mul, zero_add] at h1
  have := (mul_neg_iff.1 h1)
  rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
  · linarith
  · have : 0 < t⁻¹ := inv_pos.2 h2
    linarith

end OMA.W500121
namespace OMA.W500121

open RealInnerProductSpace Filter Topology

lemma degen (w b x u : E) (hbw : ⟪b, w⟫ = 0) (hx : x ∈ Ks w b) (hwx : ⟪w, x⟫ = 0)
    (hbx : ⟪b, x⟫ = 0) (hu : ∀ y ∈ Ks w b, ⟪u, y⟫ ≤ ⟪u, x⟫) : ⟪u, w⟫ = 0 := by
  by_contra ha
  obtain ⟨a, ha_def⟩ : ∃ a, a = ⟪u, w⟫ := ⟨_, rfl⟩
  rw [← ha_def] at ha
  obtain ⟨M, hM⟩ : ∃ M, M = ‖w‖ ^ 2 + ‖w‖ ^ 4 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = M * |⟪u, x⟫| := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have ha2 : 0 < a ^ 2 := by positivity
  have hden : 0 < k + a ^ 2 * M + 1 := by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 / (k + a ^ 2 * M + 1) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτk : τ * k < 1 := by
    rw [hτ, div_mul_eq_mul_div, one_mul, div_lt_one hden]; nlinarith
  have hτa : τ * (a ^ 2 * M) < 1 := by
    rw [hτ, div_mul_eq_mul_div, one_mul, div_lt_one hden]; nlinarith
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hden]; nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = a * τ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ 2 * M := ⟨_, rfl⟩
  have hs_eq : s = τ * (τ * (a ^ 2 * M)) := by rw [hs, ht]; ring
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by
    rw [hs_eq]
    calc τ * (τ * (a ^ 2 * M)) ≤ 1 * 1 := by
          apply mul_le_mul hτ1 hτa.le (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hxn : ‖x‖ ^ 2 ≤ 1 := (normsq_le_F w b x).trans hx
  have hpK : (1 - s) • x + t • w ∈ Ks w b := by
    show F w b ((1 - s) • x + t • w) ≤ 1
    unfold F
    have hn := normsq_comb x w (1 - s) t
    have hb' : ⟪b, (1 - s) • x + t • w⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hbx, hbw]; ring
    have hw' : ⟪w, (1 - s) • x + t • w⟫ = t * ‖w‖ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hwx,
        real_inner_self_eq_norm_sq]; ring
    have hxw : ⟪x, w⟫ = 0 := by rw [real_inner_comm]; exact hwx
    rw [hb', hw', hn, hxw]
    have hsq : Real.sqrt (0 ^ 2 + (t * ‖w‖ ^ 2) ^ 4) = t ^ 2 * ‖w‖ ^ 4 := by
      rw [show (0:ℝ) ^ 2 + (t * ‖w‖ ^ 2) ^ 4 = (t ^ 2 * ‖w‖ ^ 4) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsq]
    have h1 : (1 - s) ^ 2 * ‖x‖ ^ 2 ≤ (1 - s) ^ 2 := by
      have := sq_nonneg (1 - s); nlinarith
    have h2 : (1 - s) ^ 2 ≤ 1 - s := by nlinarith
    have h3 : t ^ 2 * ‖w‖ ^ 2 + t ^ 2 * ‖w‖ ^ 4 = s := by rw [hs, hM]; ring
    linarith
  have h1 := hu _ hpK
  have hup : ⟪u, (1 - s) • x + t • w⟫ = (1 - s) * ⟪u, x⟫ + t * a := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_def]
  rw [hup] at h1
  have h2 : t * a ≤ s * |⟪u, x⟫| := by
    have := le_abs_self ⟪u, x⟫
    nlinarith
  have h3 : t * a = τ * a ^ 2 := by rw [ht]; ring
  have h4 : s * |⟪u, x⟫| = τ * a ^ 2 * (τ * k) := by rw [hs, ht, hk]; ring
  rw [h3, h4] at h2
  have h5 : 0 < τ * a ^ 2 := by positivity
  have : τ * a ^ 2 * (τ * k) < τ * a ^ 2 * 1 := mul_lt_mul_of_pos_left hτk h5
  linarith

noncomputable def Gx (w b x : E) : ℝ := Real.sqrt (⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4)

noncomputable def Nv (w b x : E) : E :=
  (2:ℝ) • x + (⟪b, x⟫ / Gx w b x) • b + (2 * ⟪w, x⟫ ^ 3 / Gx w b x) • w

lemma Nv_inner (w b x z : E) : ⟪Nv w b x, z⟫ =
    2 * ⟪x, z⟫ + (⟪b, x⟫ / Gx w b x) * ⟪b, z⟫ + (2 * ⟪w, x⟫ ^ 3 / Gx w b x) * ⟪w, z⟫ := by
  simp only [Nv, inner_add_left, real_inner_smul_left]

lemma deriv_line (w b x z : E) (hG : 0 < ⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4) :
    HasDerivAt (fun t : ℝ => F w b (x + t • z)) ⟪Nv w b x, z⟫ 0 := by
  have hfun : (fun t : ℝ => F w b (x + t • z)) = fun t : ℝ =>
      (‖x‖ ^ 2 + t * (2 * ⟪x, z⟫) + t ^ 2 * ‖z‖ ^ 2) +
        Real.sqrt ((⟪b, x⟫ + t * ⟪b, z⟫) ^ 2 + (⟪w, x⟫ + t * ⟪w, z⟫) ^ 4) := by
    funext t
    unfold F
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfun]
  have hl : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    intro c d
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const d).const_add c
  have hq : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t * (2 * ⟪x, z⟫) + t ^ 2 * ‖z‖ ^ 2)
      (2 * ⟪x, z⟫) 0 := by
    have h3 := (hl (‖x‖ ^ 2) (2 * ⟪x, z⟫)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (‖z‖ ^ 2))
    exact h3.congr_deriv (by simp)
  have hin := ((hl ⟪b, x⟫ ⟪b, z⟫).pow 2).add ((hl ⟪w, x⟫ ⟪w, z⟫).pow 4)
  have hs := hin.sqrt (by simp; exact hG.ne')
  refine (hq.add hs).congr_deriv ?_
  rw [Nv_inner]
  simp only [Gx, Pi.add_apply, Pi.pow_apply, zero_mul, add_zero]
  have hGs : 0 < Real.sqrt (⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4) := Real.sqrt_pos.2 hG
  field_simp
  push_cast
  ring

lemma supp_dir (w b x v : E) (hx : x ∈ Ks w b) (hv : ∀ y ∈ Ks w b, ⟪v, y⟫ ≤ ⟪v, x⟫)
    (hG : 0 < ⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4) :
    v = (⟪v, Nv w b x⟫ / ‖Nv w b x‖ ^ 2) • Nv w b x := by
  set N := Nv w b x with hN
  have hA : ∀ z : E, ⟪N, z⟫ < 0 → ⟪v, z⟫ ≤ 0 := by
    intro z hz
    obtain ⟨t, ht, hlt⟩ := exists_pos_lt_of_deriv _ _ (deriv_line w b x z hG) hz
    simp only [zero_smul, add_zero] at hlt
    have hmem : x + t • z ∈ Ks w b := by
      show F w b (x + t • z) ≤ 1
      have : F w b x ≤ 1 := hx
      linarith
    have := hv _ hmem
    rw [inner_add_right, real_inner_smul_right] at this
    have : t * ⟪v, z⟫ ≤ 0 := by linarith
    by_contra hc; push Not at hc
    have : 0 < t * ⟪v, z⟫ := mul_pos ht hc
    linarith
  have hGs : 0 < Gx w b x := Real.sqrt_pos.2 hG
  have hNx : 0 < ⟪N, x⟫ := by
    rw [hN, Nv_inner, real_inner_self_eq_norm_sq]
    have h2 : (Gx w b x) ^ 2 = ⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4 := by
      unfold Gx; exact Real.sq_sqrt (by positivity)
    have : ⟪b, x⟫ / Gx w b x * ⟪b, x⟫ + 2 * ⟪w, x⟫ ^ 3 / Gx w b x * ⟪w, x⟫
        = (⟪b, x⟫ ^ 2 + 2 * ⟪w, x⟫ ^ 4) / Gx w b x := by field_simp
    have h3 : 0 < (⟪b, x⟫ ^ 2 + 2 * ⟪w, x⟫ ^ 4) / Gx w b x := by
      apply div_pos _ hGs
      nlinarith [pow_two_nonneg (⟪w, x⟫ ^ 2)]
    have : 0 ≤ 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have hN0 : N ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hNx; exact lt_irrefl _ hNx
  have hNn : 0 < ‖N‖ ^ 2 := by positivity
  set μ := ⟪v, N⟫ / ‖N‖ ^ 2 with hμ
  set P := v - μ • N with hP
  have hNP : ⟪N, P⟫ = 0 := by
    rw [hP, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hμ,
      real_inner_comm]
    field_simp; ring
  have hvP : ⟪v, P⟫ = ‖P‖ ^ 2 := by
    have : v = P + μ • N := by rw [hP]; abel
    conv_lhs => rw [this]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hNP]
    ring
  have hP0 : ‖P‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc
    set δ := ‖P‖ ^ 2 / (2 * (|⟪v, N⟫| + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have h1 := hA (P - δ • N) (by
      rw [inner_sub_right, hNP, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith)
    rw [inner_sub_right, hvP, real_inner_smul_right] at h1
    have h2 : δ * ⟪v, N⟫ ≤ δ * (|⟪v, N⟫| + 1) := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le; linarith [le_abs_self ⟪v, N⟫]
    have h3 : δ * (|⟪v, N⟫| + 1) = ‖P‖ ^ 2 / 2 := by
      rw [hδ]; field_simp
    linarith
  have : P = 0 := by
    have : ‖P‖ = 0 := by nlinarith [norm_nonneg P]
    exact norm_eq_zero.1 this
  rw [hP, sub_eq_zero] at this
  exact this

end OMA.W500121
namespace OMA.W500121

open RealInnerProductSpace Filter Topology Polynomial

lemma zero_mem (w b : E) : (0 : E) ∈ Ks w b := by
  show F w b 0 ≤ 1
  simp [F]

lemma face_good (w b u : E) (hbw : ⟪b, w⟫ = 0) (hu1 : ‖u‖ = 1) (hu : ⟪w, u⟫ ≠ 0) :
    ∃ x ∈ Ks w b, (∀ y ∈ Ks w b, ⟪u, y⟫ ≤ ⟪u, x⟫) ∧
      (∀ y ∈ Ks w b, (∀ z ∈ Ks w b, ⟪u, z⟫ ≤ ⟪u, y⟫) → y = x) ∧
      (∀ v : E, ‖v‖ = 1 → (∀ y ∈ Ks w b, ⟪v, y⟫ ≤ ⟪v, x⟫) → v = u ∨ v = -u) := by
  obtain ⟨x, hxK, hxmax⟩ := (Ks_compact w b).exists_isMaxOn ⟨0, zero_mem w b⟩
    (continuous_const.inner continuous_id : Continuous fun y : E => ⟪u, y⟫).continuousOn
  have hx : ∀ y ∈ Ks w b, ⟪u, y⟫ ≤ ⟪u, x⟫ := fun y hy => hxmax hy
  refine ⟨x, hxK, hx, ?_, ?_⟩
  · intro y hyK hy
    by_contra hne
    have hxy : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hc := F_comb w b y x (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    have h1 : F w b y ≤ 1 := hyK
    have h2 : F w b x ≤ 1 := hxK
    have hm : F w b ((1/2 : ℝ) • y + (1/2 : ℝ) • x) < 1 := by nlinarith
    have hcont : ContinuousAt (fun t : ℝ => F w b (((1/2 : ℝ) • y + (1/2 : ℝ) • x) + t • u)) 0 :=
      ((F_cont w b).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
    obtain ⟨t, ht, hlt⟩ := exists_pos_lt _ hcont (by simpa using hm)
    have := hx _ (show _ ≤ (1:ℝ) from hlt.le)
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu1] at this
    have h3 := hx y hyK
    have h4 := hy x hxK
    nlinarith
  · intro v hv1 hv
    by_cases hdeg : ⟪w, x⟫ = 0 ∧ ⟪b, x⟫ = 0
    · exfalso
      have := degen w b x u hbw hxK hdeg.1 hdeg.2 hx
      rw [real_inner_comm] at this
      exact hu this
    · have hG : 0 < ⟪b, x⟫ ^ 2 + ⟪w, x⟫ ^ 4 := by
        by_contra hle
        push Not at hle
        apply hdeg
        have h1 : ⟪b, x⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪b, x⟫, pow_two_nonneg (⟪w, x⟫ ^ 2)]
        have h2 : ⟪w, x⟫ ^ 4 = 0 := by nlinarith [sq_nonneg ⟪b, x⟫, pow_two_nonneg (⟪w, x⟫ ^ 2)]
        exact ⟨pow_eq_zero_iff (by norm_num) |>.1 h2, pow_eq_zero_iff (by norm_num) |>.1 h1⟩
      have hv' := supp_dir w b x v hxK hv hG
      have hu' := supp_dir w b x u hxK hx hG
      set N := Nv w b x
      set μ := ⟪v, N⟫ / ‖N‖ ^ 2
      set μ' := ⟪u, N⟫ / ‖N‖ ^ 2
      have e1 : |μ| * ‖N‖ = 1 := by rw [← hv1, hv', norm_smul, Real.norm_eq_abs]
      have e2 : |μ'| * ‖N‖ = 1 := by rw [← hu1, hu', norm_smul, Real.norm_eq_abs]
      have hNpos : 0 < ‖N‖ := by
        rcases (norm_nonneg N).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at e1; norm_num at e1
      have : |μ| = |μ'| := by
        have := e1.trans e2.symm
        exact mul_right_cancel₀ hNpos.ne' this
      rcases abs_eq_abs.1 this with h | h
      · left; rw [hv', hu', h]
      · right; rw [hv', hu', h, neg_smul]

lemma inner3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma exists_t (D : Set E) (hD : D.Countable) (h0 : ∀ u ∈ D, u ≠ 0) :
    ∃ t : ℝ, ∀ u ∈ D, u 0 + t * u 1 + t ^ 2 * u 2 ≠ 0 := by
  set S : Set ℝ := ⋃ u ∈ D, {t | u 0 + t * u 1 + t ^ 2 * u 2 = 0}
  have hS : S.Countable := by
    refine hD.biUnion (fun u hu => ?_)
    apply Set.Finite.countable
    set P : ℝ[X] := C (u 2) * X ^ 2 + C (u 1) * X + C (u 0)
    have hP : P ≠ 0 := by
      intro hP
      have c0 := congrArg (fun p => Polynomial.coeff p 0) hP
      have c1 := congrArg (fun p => Polynomial.coeff p 1) hP
      have c2 := congrArg (fun p => Polynomial.coeff p 2) hP
      simp [P, coeff_X, coeff_C] at c0 c1 c2
      apply h0 u hu
      ext i; fin_cases i <;> simp [c0, c1, c2]
    refine (P.roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hP]
    simp [P, IsRoot]
    linear_combination ht
  by_contra h
  push Not at h
  apply Cardinal.not_countable_real
  refine hS.mono (fun t _ => ?_)
  obtain ⟨u, hu, hut⟩ := h t
  exact Set.mem_biUnion hu hut

end OMA.W500121

open RealInnerProductSpace OMA.W500121 in
theorem OMA.solution : type_of% @OMA.S_mo_500121.main := by
  intro H
  obtain ⟨D, hDc, hDu, hD⟩ := H 3
  have hsum : ∀ u y : E, ∑ i, u i * y i = ⟪u, y⟫ := by
    intro u y; simp [PiLp.inner_apply, mul_comm]
  obtain ⟨t, ht⟩ := exists_t D hDc (fun u hu h => by
    have := hDu u hu; rw [h, norm_zero] at this; exact zero_ne_one this)
  set w : E := !₂[1, t, t ^ 2] with hw
  set b : E := !₂[-t, 1, 0] with hb
  set c0 : E := !₂[-t ^ 2, -t ^ 3, 1 + t ^ 2] with hc0
  have hbw : ⟪b, w⟫ = 0 := by rw [inner3]; simp [hw, hb]
  have hc0w : ⟪c0, w⟫ = 0 := by rw [inner3]; simp [hw, hc0]; ring
  have hc0b : ⟪c0, b⟫ = 0 := by rw [inner3]; simp [hb, hc0]; ring
  have hc0ne : c0 ≠ 0 := by
    intro h
    have := congrArg (fun v : E => v 2) h
    simp [hc0] at this
    nlinarith [sq_nonneg t]
  have hbne : b ≠ 0 := by
    intro h
    have := congrArg (fun v : E => v 1) h
    simp [hb] at this
  set c : E := ‖c0‖⁻¹ • c0 with hc
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0ne)]
  have hcw : ⟪c, w⟫ = 0 := by rw [hc, real_inner_smul_left, hc0w, mul_zero]
  have hcb : ⟪c, b⟫ = 0 := by rw [hc, real_inner_smul_left, hc0b, mul_zero]
  have hface : ∀ (u : E) (x : E), OMA.S_mo_500121.directionalFace (Ks w b) u = {x} ↔
      (x ∈ Ks w b ∧ (∀ y ∈ Ks w b, ⟪u, y⟫ ≤ ⟪u, x⟫) ∧
        (∀ y ∈ Ks w b, (∀ z ∈ Ks w b, ⟪u, z⟫ ≤ ⟪u, y⟫) → y = x)) := by
    intro u x
    simp only [OMA.S_mo_500121.directionalFace, hsum, Set.ext_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have hx := (h x).2 rfl
      exact ⟨hx.1, hx.2, fun y hy hyz => (h y).1 ⟨hy, hyz⟩⟩
    · rintro ⟨hx, hxm, huniq⟩ y
      constructor
      · rintro ⟨hy, hyz⟩; exact huniq y hy hyz
      · rintro rfl; exact ⟨hx, hxm⟩
  have hmemface : ∀ (v x : E), x ∈ OMA.S_mo_500121.directionalFace (Ks w b) v ↔
      (x ∈ Ks w b ∧ ∀ y ∈ Ks w b, ⟪v, y⟫ ≤ ⟪v, x⟫) := by
    intro v x
    simp only [OMA.S_mo_500121.directionalFace, hsum, Set.mem_ofPred_eq]
  have hgood : ∀ u ∈ D, ∃ x, OMA.S_mo_500121.directionalFace (Ks w b) u = {x} ∧
      OMA.S_mo_500121.uniqueSupportingPlane (Ks w b) x u := by
    intro u hu
    have hwu : ⟪w, u⟫ ≠ 0 := by
      rw [inner3]; simp [hw]
      have := ht u hu
      intro h; apply this; linear_combination h
    obtain ⟨x, hxK, hxm, huniq, hplane⟩ := face_good w b u hbw (hDu u hu) hwu
    refine ⟨x, (hface u x).2 ⟨hxK, hxm, huniq⟩, ?_⟩
    intro v hv1 hvx
    exact hplane v hv1 ((hmemface v x).1 hvx).2
  have hcK : c ∈ Ks w b := by
    show F w b c ≤ 1
    have h1 : ⟪b, c⟫ = 0 := by rw [real_inner_comm]; exact hcb
    have h2 : ⟪w, c⟫ = 0 := by rw [real_inner_comm]; exact hcw
    simp [F, h1, h2, hcn]
  have hcmax : ∀ y ∈ Ks w b, ⟪c, y⟫ ≤ ⟪c, c⟫ ∧ (⟪c, c⟫ ≤ ⟪c, y⟫ → y = c) := by
    intro y hy
    have hy2 : ‖y‖ ^ 2 ≤ 1 := (normsq_le_F w b y).trans hy
    have hd := norm_sub_sq_real y c
    rw [hcn, real_inner_comm] at hd
    rw [real_inner_self_eq_norm_sq, hcn]
    have hd0 := sq_nonneg ‖y - c‖
    constructor
    · nlinarith
    · intro h
      have : ‖y - c‖ ^ 2 ≤ 0 := by nlinarith
      have : ‖y - c‖ = 0 := by nlinarith [norm_nonneg (y - c)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hfc : OMA.S_mo_500121.directionalFace (Ks w b) c = {c} := by
    refine (hface c c).2 ⟨hcK, fun y hy => (hcmax y hy).1, fun y hy hyz => ?_⟩
    exact (hcmax y hy).2 (hyz c hcK)
  have huniq := hD (Ks w b) (Ks_compact w b) (Ks_convex w b) hgood c hcn c hfc
  set v0 : E := (2:ℝ) • c + b with hv0
  have hv0c : ⟪v0, c⟫ = 2 := by
    rw [hv0, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hcn,
      real_inner_comm, hcb]; norm_num
  have hv0ne : v0 ≠ 0 := by intro h; rw [h, inner_zero_left] at hv0c; norm_num at hv0c
  have hv0pos : 0 < ‖v0‖ := norm_pos_iff.2 hv0ne
  set v : E := ‖v0‖⁻¹ • v0 with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0pos.ne']
  have hcv : c ∈ OMA.S_mo_500121.directionalFace (Ks w b) v := by
    rw [hmemface]
    refine ⟨hcK, fun y hy => ?_⟩
    rw [hv, real_inner_smul_left, real_inner_smul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hv0c, hv0, inner_add_left, real_inner_smul_left]
    have hy' : F w b y ≤ 1 := hy
    unfold F at hy'
    have hy2 := norm_sub_sq_real y c
    rw [hcn, real_inner_comm] at hy2
    have hb1 : ⟪b, y⟫ ≤ Real.sqrt (⟪b, y⟫ ^ 2 + ⟪w, y⟫ ^ 4) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      nlinarith [pow_two_nonneg (⟪w, y⟫ ^ 2)]
    nlinarith [sq_nonneg ‖y - c‖]
  have hvb : 0 < ⟪v, b⟫ := by
    rw [hv, real_inner_smul_left, hv0, inner_add_left, real_inner_smul_left, hcb,
      real_inner_self_eq_norm_sq]
    have : 0 < ‖b‖ := norm_pos_iff.2 hbne
    have : 0 < ‖v0‖⁻¹ := inv_pos.2 hv0pos
    positivity
  rcases huniq v hvn hcv with h | h
  · rw [h, hcb] at hvb; exact lt_irrefl _ hvb
  · rw [h, inner_neg_left, hcb, neg_zero] at hvb; exact lt_irrefl _ hvb
