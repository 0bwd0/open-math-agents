import OMAStatements.S_mo_306030
import Mathlib

open OMA.S_mo_306030 Filter Topology Set

namespace OMA.P_mo_306030

private noncomputable def f (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.sin t - (1 / 16 : ℝ) * Real.cos (2 * t)

private noncomputable def g (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.cos t - (1 / 2 : ℝ) * Real.sin t - (1 / 16 : ℝ) * Real.cos (2 * t)

private lemma hasDerivAt_f (t : ℝ) :
    HasDerivAt f (-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
      (1 / 4 : ℝ) * Real.sin t * Real.cos t) t := by
  have h1 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.cos x) ((1 / 2 : ℝ) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.sin x) ((1 / 2 : ℝ) * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
  have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun x => (1 / 16 : ℝ) * Real.cos (2 * x))
      ((1 / 16 : ℝ) * (-Real.sin (2 * t) * 2)) t :=
    ((Real.hasDerivAt_cos (2 * t)).comp t h2t).const_mul (1 / 16 : ℝ)
  refine ((h1.add h2).sub h3).congr_deriv ?_
  rw [Real.sin_two_mul]
  ring

private lemma hasDerivAt_g (t : ℝ) :
    HasDerivAt g ((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
      (1 / 4 : ℝ) * Real.sin t * Real.cos t) t := by
  have h1 : HasDerivAt (fun x => -(1 / 2 : ℝ) * Real.cos x) (-(1 / 2 : ℝ) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (-(1 / 2 : ℝ))
  have h2 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.sin x) ((1 / 2 : ℝ) * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
  have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun x => (1 / 16 : ℝ) * Real.cos (2 * x))
      ((1 / 16 : ℝ) * (-Real.sin (2 * t) * 2)) t :=
    ((Real.hasDerivAt_cos (2 * t)).comp t h2t).const_mul (1 / 16 : ℝ)
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  rw [Real.sin_two_mul]
  ring

private lemma exp_ge_sq_half (u : ℝ) (hu : -2 ≤ u) :
    (1 + u / 2) ^ 2 ≤ Real.exp u := by
  have h1 : 0 ≤ 1 + u / 2 := by linarith
  have h2 : 1 + u / 2 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  calc
    (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by nlinarith
    _ = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring

private lemma coeff1_nonneg (t : ℝ) :
    0 ≤ (-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
      (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ) +
      (99 / 200 : ℝ) * Real.exp (2 * Real.sin t + g t - f t) := by
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hs_le : Real.sin t ≤ 1 := Real.sin_le_one t
  have hs_ge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  have hc_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hc_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hu : 2 * Real.sin t + g t - f t = Real.sin t - Real.cos t := by
    simp only [f, g]; ring
  rw [hu]
  have hexp : (1 + (Real.sin t - Real.cos t) / 2) ^ 2 ≤ Real.exp (Real.sin t - Real.cos t) :=
    exp_ge_sq_half (Real.sin t - Real.cos t) (by linarith)
  nlinarith [sq_nonneg (Real.sin t - Real.cos t), sq_nonneg (Real.sin t + Real.cos t)]

private lemma coeff2_nonneg (t : ℝ) :
    0 ≤ ((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
      (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ) +
      (99 / 200 : ℝ) * Real.exp (-2 * Real.sin t + f t - g t) := by
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hs_le : Real.sin t ≤ 1 := Real.sin_le_one t
  have hs_ge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  have hc_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hc_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hu : -2 * Real.sin t + f t - g t = Real.cos t - Real.sin t := by
    simp only [f, g]; ring
  rw [hu]
  have hexp : (1 + (Real.cos t - Real.sin t) / 2) ^ 2 ≤ Real.exp (Real.cos t - Real.sin t) :=
    exp_ge_sq_half (Real.cos t - Real.sin t) (by linarith)
  nlinarith [sq_nonneg (Real.sin t - Real.cos t), sq_nonneg (Real.sin t + Real.cos t)]

private lemma f_le_two (t : ℝ) : f t ≤ 2 := by
  simp only [f]
  linarith [Real.cos_le_one t, Real.sin_le_one t, Real.neg_one_le_cos (2 * t)]

private lemma g_le_two (t : ℝ) : g t ≤ 2 := by
  simp only [g]
  linarith [Real.neg_one_le_cos t, Real.neg_one_le_sin t, Real.neg_one_le_cos (2 * t)]

end OMA.P_mo_306030

open OMA.P_mo_306030 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306030.main) := by
  intro hmain
  obtain ⟨δ, hδ, hball⟩ := hmain (1 / 100 : ℝ) 1 (by norm_num) (by norm_num)
  obtain ⟨x₁, x₂, hx₁0, hx₂0, hsol, htend₁, htend₂⟩ :=
    hball 0 (δ / 2) (by simpa using hδ) (by rw [abs_of_pos (by linarith)]; linarith)
  let y₁ : ℝ → ℝ := fun t => x₁ t + x₂ t
  let y₂ : ℝ → ℝ := fun t => Real.exp (2 * Real.sin t) * (x₂ t - x₁ t)
  have hy₁_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt y₁ (-(101 / 200 : ℝ) * y₁ t + (99 / 200 : ℝ) * Real.exp (-2 * Real.sin t) * y₂ t) t := by
    intro t ht
    obtain ⟨hd₁, hd₂⟩ := hsol t ht
    refine (hd₁.add hd₂).congr_deriv ?_
    simp only [y₁, y₂, one_mul]
    have hcan : Real.exp (-2 * Real.sin t) * Real.exp (2 * Real.sin t) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      -x₁ t - Real.cos t * x₁ t + Real.cos t * x₂ t +
          (-(1 / 100 : ℝ) * x₂ t - Real.cos t * x₂ t + Real.cos t * x₁ t)
        = -(101 / 200 : ℝ) * (x₁ t + x₂ t) + (99 / 200 : ℝ) * 1 * (x₂ t - x₁ t) := by ring
      _ = -(101 / 200 : ℝ) * (x₁ t + x₂ t) +
            (99 / 200 : ℝ) * (Real.exp (-2 * Real.sin t) * Real.exp (2 * Real.sin t)) *
              (x₂ t - x₁ t) := by rw [hcan]
      _ = -(101 / 200 : ℝ) * (x₁ t + x₂ t) +
            (99 / 200 : ℝ) * Real.exp (-2 * Real.sin t) *
              (Real.exp (2 * Real.sin t) * (x₂ t - x₁ t)) := by ring
  have hy₂_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt y₂ ((99 / 200 : ℝ) * Real.exp (2 * Real.sin t) * y₁ t - (101 / 200 : ℝ) * y₂ t) t := by
    intro t ht
    obtain ⟨hd₁, hd₂⟩ := hsol t ht
    have hexp_d : HasDerivAt (fun s => Real.exp (2 * Real.sin s))
        (Real.exp (2 * Real.sin t) * (2 * Real.cos t)) t :=
      ((Real.hasDerivAt_sin t).const_mul (2 : ℝ)).exp
    refine (hexp_d.mul (hd₂.sub hd₁)).congr_deriv ?_
    simp only [y₁, y₂, one_mul, Pi.sub_apply]
    ring
  -- Step 1: Prove y₁ t ≥ 0 and y₂ t ≥ 0 for all t ≥ 0 via z₁ = exp(101/200 * t) * y₁, z₂ = exp(101/200 * t) * y₂
  let z₁ : ℝ → ℝ := fun t => Real.exp ((101 / 200 : ℝ) * t) * y₁ t
  let z₂ : ℝ → ℝ := fun t => Real.exp ((101 / 200 : ℝ) * t) * y₂ t
  have hz₁_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt z₁ ((99 / 200 : ℝ) * Real.exp (-2 * Real.sin t) * z₂ t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp ((101 / 200 : ℝ) * s))
        (Real.exp ((101 / 200 : ℝ) * t) * (101 / 200 : ℝ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => (101 / 200 : ℝ) * s) (101 / 200 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (101 / 200 : ℝ)
      exact hlin.exp
    refine (he.mul (hy₁_deriv t ht)).congr_deriv ?_
    simp only [z₂]; ring
  have hz₂_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt z₂ ((99 / 200 : ℝ) * Real.exp (2 * Real.sin t) * z₁ t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp ((101 / 200 : ℝ) * s))
        (Real.exp ((101 / 200 : ℝ) * t) * (101 / 200 : ℝ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => (101 / 200 : ℝ) * s) (101 / 200 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (101 / 200 : ℝ)
      exact hlin.exp
    refine (he.mul (hy₂_deriv t ht)).congr_deriv ?_
    simp only [z₁]; ring
  have hz₁0 : z₁ 0 = δ / 2 := by simp [z₁, y₁, hx₁0, hx₂0]
  have hz₂0 : z₂ 0 = δ / 2 := by simp [z₂, y₂, hx₁0, hx₂0]
  have hz_pos : ∀ t : ℝ, 0 ≤ t → 0 < z₁ t ∧ 0 < z₂ t := by
    by_contra hneg
    push Not at hneg
    obtain ⟨T, hT, hTle⟩ := hneg
    let S : Set ℝ := (Ici (0 : ℝ) ∩ z₁ ⁻¹' Iic 0) ∪ (Ici (0 : ℝ) ∩ z₂ ⁻¹' Iic 0)
    have hz₁_cont : ContinuousOn z₁ (Ici 0) :=
      fun t ht => (hz₁_deriv t ht).continuousAt.continuousWithinAt
    have hz₂_cont : ContinuousOn z₂ (Ici 0) :=
      fun t ht => (hz₂_deriv t ht).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S :=
      (hz₁_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).union
        (hz₂_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have hS_nonempty : S.Nonempty := by
      by_cases h1 : z₁ T ≤ 0
      · exact ⟨T, Or.inl ⟨hT, h1⟩⟩
      · exact ⟨T, Or.inr ⟨hT, hTle (not_le.1 h1)⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => by rcases ht with h | h <;> exact h.1⟩
    set t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
    have ht₀_nonneg : 0 ≤ t₀ := by rcases ht₀_mem with h | h <;> exact h.1
    have hlt_pos : ∀ t ∈ Ioo (0 : ℝ) t₀, 0 < z₁ t ∧ 0 < z₂ t := by
      intro t ht
      have hnot : t ∉ S := fun hmem => not_lt_of_ge (csInf_le hS_bdd hmem) ht.2
      constructor
      · by_contra hle
        exact hnot (Or.inl ⟨ht.1.le, not_lt.1 hle⟩)
      · by_contra hle
        exact hnot (Or.inr ⟨ht.1.le, not_lt.1 hle⟩)
    have hz₁_mono : MonotoneOn z₁ (Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) (hz₁_cont.mono fun t ht => ht.1)
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hz₁_deriv t ht.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hz₁_deriv t ht.1.le).deriv]
        have := (hlt_pos t ht).2
        positivity
    have hz₂_mono : MonotoneOn z₂ (Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) (hz₂_cont.mono fun t ht => ht.1)
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hz₂_deriv t ht.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hz₂_deriv t ht.1.le).deriv]
        have := (hlt_pos t ht).1
        positivity
    have h1 : 0 < z₁ t₀ := by
      have := hz₁_mono ⟨le_rfl, ht₀_nonneg⟩ ⟨ht₀_nonneg, le_rfl⟩ ht₀_nonneg
      linarith [hz₁0]
    have h2 : 0 < z₂ t₀ := by
      have := hz₂_mono ⟨le_rfl, ht₀_nonneg⟩ ⟨ht₀_nonneg, le_rfl⟩ ht₀_nonneg
      linarith [hz₂0]
    rcases ht₀_mem with h | h
    · linarith [show z₁ t₀ ≤ 0 from h.2]
    · linarith [show z₂ t₀ ≤ 0 from h.2]
  have hy_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ y₁ t ∧ 0 ≤ y₂ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hz_pos t ht
    have he : 0 < Real.exp ((101 / 200 : ℝ) * t) := Real.exp_pos _
    exact ⟨(mul_pos_iff_of_pos_left he).1 h1 |>.le, (mul_pos_iff_of_pos_left he).1 h2 |>.le⟩
  -- Step 2: Monotone increasing positive linear functional L(t) = exp(f t) * y₁ t + exp(g t) * y₂ t
  let L : ℝ → ℝ := fun t => Real.exp (f t) * y₁ t + Real.exp (g t) * y₂ t
  have hL_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt L
        (Real.exp (f t) * ((-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
            (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ) +
            (99 / 200 : ℝ) * Real.exp (2 * Real.sin t + g t - f t)) * y₁ t +
          Real.exp (g t) * (((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
            (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ) +
            (99 / 200 : ℝ) * Real.exp (-2 * Real.sin t + f t - g t)) * y₂ t) t := by
    intro t ht
    have h1 := ((hasDerivAt_f t).exp).mul (hy₁_deriv t ht)
    have h2 := ((hasDerivAt_g t).exp).mul (hy₂_deriv t ht)
    refine (h1.add h2).congr_deriv ?_
    have he1 : Real.exp (f t) * Real.exp (2 * Real.sin t + g t - f t) =
        Real.exp (g t) * Real.exp (2 * Real.sin t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (g t) * Real.exp (-2 * Real.sin t + f t - g t) =
        Real.exp (f t) * Real.exp (-2 * Real.sin t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (f t) *
          (-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
            (1 / 4 : ℝ) * Real.sin t * Real.cos t) * y₁ t +
        Real.exp (f t) *
          (-(101 / 200 : ℝ) * y₁ t + (99 / 200 : ℝ) * Real.exp (-2 * Real.sin t) * y₂ t) +
        (Real.exp (g t) *
          ((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
            (1 / 4 : ℝ) * Real.sin t * Real.cos t) * y₂ t +
        Real.exp (g t) *
          ((99 / 200 : ℝ) * Real.exp (2 * Real.sin t) * y₁ t - (101 / 200 : ℝ) * y₂ t))
        = (Real.exp (f t) *
              ((-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
                (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ)) +
            (99 / 200 : ℝ) * (Real.exp (g t) * Real.exp (2 * Real.sin t))) * y₁ t +
          (Real.exp (g t) *
              (((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
                (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ)) +
            (99 / 200 : ℝ) * (Real.exp (f t) * Real.exp (-2 * Real.sin t))) * y₂ t := by ring
      _ = (Real.exp (f t) *
              ((-(1 / 2 : ℝ) * Real.sin t + (1 / 2 : ℝ) * Real.cos t +
                (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ)) +
            (99 / 200 : ℝ) * (Real.exp (f t) * Real.exp (2 * Real.sin t + g t - f t))) * y₁ t +
          (Real.exp (g t) *
              (((1 / 2 : ℝ) * Real.sin t - (1 / 2 : ℝ) * Real.cos t +
                (1 / 4 : ℝ) * Real.sin t * Real.cos t) - (101 / 200 : ℝ)) +
            (99 / 200 : ℝ) * (Real.exp (g t) * Real.exp (-2 * Real.sin t + f t - g t))) * y₂ t := by
          rw [← he1, ← he2]
      _ = _ := by ring
  have hL_mono : MonotoneOn L (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun t ht => (hL_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hL_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hL_deriv t ht0).deriv]
    obtain ⟨hy₁, hy₂⟩ := hy_nonneg t ht0
    have hc1 := coeff1_nonneg t
    have hc2 := coeff2_nonneg t
    positivity
  have hL0_pos : 0 < L 0 := by
    have h1 : y₁ 0 = δ / 2 := by simp [y₁, hx₁0, hx₂0]
    have h2 : y₂ 0 = δ / 2 := by simp [y₂, hx₁0, hx₂0]
    simp only [L, h1, h2]
    positivity
  -- Step 3: L(t) ≤ exp(2) * |x₁ t + x₂ t| + exp(4) * |x₂ t - x₁ t| → 0, contradicting L(t) ≥ L(0) > 0
  let B : ℝ → ℝ := fun t => Real.exp 2 * |x₁ t + x₂ t| + Real.exp 4 * |x₂ t - x₁ t|
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => |x₁ t + x₂ t|) atTop (𝓝 0) := by
      simpa using (htend₁.add htend₂).abs
    have h2 : Tendsto (fun t => |x₂ t - x₁ t|) atTop (𝓝 0) := by
      simpa using (htend₂.sub htend₁).abs
    simpa [B] using (h1.const_mul (Real.exp 2)).add (h2.const_mul (Real.exp 4))
  have hL_le_B : ∀ᶠ t in atTop, L 0 ≤ B t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hmono : L 0 ≤ L t := hL_mono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    have hf2 : Real.exp (f t) ≤ Real.exp 2 := Real.exp_le_exp.2 (f_le_two t)
    have hg2 : Real.exp (g t) ≤ Real.exp 2 := Real.exp_le_exp.2 (g_le_two t)
    have hsin2 : Real.exp (2 * Real.sin t) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by linarith [Real.sin_le_one t])
    have he4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
      rw [← Real.exp_add]; norm_num
    obtain ⟨hy₁, hy₂⟩ := hy_nonneg t ht
    have h1 : Real.exp (f t) * y₁ t ≤ Real.exp 2 * |x₁ t + x₂ t| := by
      have : y₁ t ≤ |x₁ t + x₂ t| := le_abs_self _
      calc
        Real.exp (f t) * y₁ t ≤ Real.exp 2 * y₁ t := by gcongr
        _ ≤ Real.exp 2 * |x₁ t + x₂ t| := by gcongr
    have h2 : Real.exp (g t) * y₂ t ≤ Real.exp 4 * |x₂ t - x₁ t| := by
      have hdiff_nn : 0 ≤ x₂ t - x₁ t := by
        have := (mul_nonneg_iff_of_pos_left (Real.exp_pos (2 * Real.sin t))).1 hy₂
        exact this
      calc
        Real.exp (g t) * (Real.exp (2 * Real.sin t) * (x₂ t - x₁ t))
          ≤ Real.exp 2 * (Real.exp 2 * (x₂ t - x₁ t)) := by gcongr
        _ = Real.exp 4 * (x₂ t - x₁ t) := by rw [← mul_assoc, he4]
        _ ≤ Real.exp 4 * |x₂ t - x₁ t| := by gcongr; exact le_abs_self _
    calc
      L 0 ≤ L t := hmono
      _ = Real.exp (f t) * y₁ t + Real.exp (g t) * y₂ t := rfl
      _ ≤ B t := add_le_add h1 h2
  have hL0_le : L 0 ≤ 0 := ge_of_tendsto hB_tend hL_le_B
  linarith
