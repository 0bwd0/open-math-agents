import OMAStatements.S_mo_405203
import Mathlib

namespace OMA.Aux405203
open OMA.S_mo_405203

noncomputable section

theorem part1 : (∀ (J : Set ℝ), IsOpen J → ∀ (f u v u' v' a b : ℝ → ℝ) (W : ℝ), W ≠ 0 →
      (∀ x ∈ J, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x ∧
        HasDerivAt u' (-f x*u x) x ∧ HasDerivAt v' (-f x*v x) x ∧
        u x*v' x-u' x*v x = W) →
      let P := fun x ↦ a x*u x+b x*v x
      (∀ x ∈ J, P x ≠ 0 ∧ HasDerivAt a (-v x/(W*P x)) x ∧
        HasDerivAt b (u x/(W*P x)) x) →
      ∀ x ∈ J, -(1/P x)*deriv (deriv P) x+(1/P x)^2 = f x) := by
  intro J hJ f u v u' v' a b W hW h P hP x hx
  have key : ∀ y ∈ J, HasDerivAt P (a y * u' y + b y * v' y) y := by
    intro y hy
    obtain ⟨hu, hv, hu', hv', hw⟩ := h y hy
    obtain ⟨hne, ha, hb⟩ := hP y hy
    have := (ha.mul hu).add (hb.mul hv)
    have e : -v y / (W * P y) * u y + a y * u' y + (u y / (W * P y) * v y + b y * v' y)
        = a y * u' y + b y * v' y := by
      field_simp
      ring
    rw [e] at this
    exact this
  have hev : deriv P =ᶠ[nhds x] (fun y => a y * u' y + b y * v' y) := by
    filter_upwards [hJ.mem_nhds hx] with y hy using (key y hy).deriv
  obtain ⟨hu, hv, hu', hv', hw⟩ := h x hx
  obtain ⟨hne, ha, hb⟩ := hP x hx
  have h2 := ((ha.mul hu').add (hb.mul hv'))
  have h3 : HasDerivAt (fun y => a y * u' y + b y * v' y)
      (-v x / (W * P x) * u' x + a x * (-f x * u x) +
        (u x / (W * P x) * v' x + b x * (-f x * v x))) x := by
    have := (ha.mul hu').add (hb.mul hv')
    exact this
  have h4 : deriv (deriv P) x = 1 / P x - f x * P x := by
    rw [hev.deriv_eq, h3.deriv]
    have hP' : P x = a x * u x + b x * v x := rfl
    have e : -v x / (W * P x) * u' x + a x * (-f x * u x) +
        (u x / (W * P x) * v' x + b x * (-f x * v x))
        = (u x * v' x - u' x * v x) / (W * P x) - f x * P x := by
      have : f x * P x = f x * (a x * u x + b x * v x) := by rw [hP']
      rw [this]
      ring
    rw [e, hw]
    field_simp
  rw [h4]
  field_simp
  ring

lemma h0_bound (x : ℝ) : |h₀ x| ≤ 1 + |x| := by
  unfold h₀
  have h1 := Real.abs_cos_le_one x
  have h2 := Real.abs_sin_le_one x
  calc |Real.cos x + x * Real.sin x| ≤ |Real.cos x| + |x * Real.sin x| := abs_add_le _ _
    _ ≤ 1 + |x| := by
      rw [abs_mul]
      nlinarith [abs_nonneg x, abs_nonneg (Real.sin x)]

lemma h1_bound (x : ℝ) : |h₁ x| ≤ 1 + |x| := by
  unfold h₁
  have h1 := Real.abs_cos_le_one x
  have h2 := Real.abs_sin_le_one x
  calc |Real.sin x - x * Real.cos x| ≤ |Real.sin x| + |x * Real.cos x| := abs_sub _ _
    _ ≤ 1 + |x| := by
      rw [abs_mul]
      nlinarith [abs_nonneg x, abs_nonneg (Real.cos x)]

lemma hasDerivAt_h0 (x : ℝ) : HasDerivAt h₀ (x * Real.cos x) x := by
  have h := (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))
  exact h.congr_deriv (by simp)

lemma hasDerivAt_h1 (x : ℝ) : HasDerivAt h₁ (x * Real.sin x) x := by
  have h := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  exact h.congr_deriv (by simp)

lemma continuous_h0 : Continuous h₀ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_h0 x).continuousAt
lemma continuous_h1 : Continuous h₁ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_h1 x).continuousAt

lemma h1_zero : h₁ 0 = 0 := by simp [h₁]
lemma h0_zero : h₀ 0 = 1 := by simp [h₀]

def gM (ε m x : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (-ε^2*h₁ x / max (den x z) (m/2), ε^2*h₀ x / max (den x z) (m/2))

lemma inv_max_lip (c p q : ℝ) (hc : 0 < c) : |1/max p c - 1/max q c| ≤ (1/c^2)*|p-q| := by
  have hA : c ≤ max p c := le_max_right _ _
  have hB : c ≤ max q c := le_max_right _ _
  have hA0 : 0 < max p c := lt_of_lt_of_le hc hA
  have hB0 : 0 < max q c := lt_of_lt_of_le hc hB
  rw [div_sub_div _ _ hA0.ne' hB0.ne', abs_div, abs_of_pos (mul_pos hA0 hB0)]
  rw [div_le_iff₀ (mul_pos hA0 hB0)]
  have h1 : |max q c - max p c| ≤ |q - p| := abs_max_sub_max_le_abs q p c
  have h3 : 1 ≤ 1/c^2*(max p c*max q c) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : |1 * max q c - max p c * 1| ≤ |p - q| := by
    rw [one_mul, mul_one, abs_sub_comm p q]; exact h1
  calc |1 * max q c - max p c * 1| ≤ |p - q| := h4
    _ = |p-q| * 1 := (mul_one _).symm
    _ ≤ |p-q| * (1/c^2*(max p c*max q c)) := by gcongr
    _ = 1/c^2*|p-q| * (max p c*max q c) := by ring

lemma den_diff (R x : ℝ) (z w : ℝ×ℝ) (hx : |x| ≤ R) :
    |den x z - den x w| ≤ 2*(1+R)*‖z - w‖ := by
  have e : den x z - den x w = h₀ x * (z-w).1 + h₁ x * (z-w).2 := by
    simp [den]; ring
  have a1 : |(z-w).1| ≤ ‖z-w‖ := by
    have := norm_fst_le (z-w); rwa [Real.norm_eq_abs] at this
  have a2 : |(z-w).2| ≤ ‖z-w‖ := by
    have := norm_snd_le (z-w); rwa [Real.norm_eq_abs] at this
  have b0 := h0_bound x
  have b1 := h1_bound x
  have hR0 : 0 ≤ R := le_trans (abs_nonneg x) hx
  rw [e]
  calc |h₀ x * (z-w).1 + h₁ x * (z-w).2| ≤ |h₀ x * (z-w).1| + |h₁ x * (z-w).2| := abs_add_le _ _
    _ = |h₀ x| * |(z-w).1| + |h₁ x| * |(z-w).2| := by rw [abs_mul, abs_mul]
    _ ≤ (1+R) * ‖z-w‖ + (1+R) * ‖z-w‖ := by
      gcongr <;> linarith
    _ = _ := by ring

lemma gM_lip (ε m R x : ℝ) (hm : 0 < m) (hx : |x| ≤ R) (z w : ℝ×ℝ) :
    ‖gM ε m x z - gM ε m x w‖ ≤ (8*ε^2*(1+R)^2/m^2) * ‖z - w‖ := by
  have hc : (0:ℝ) < m/2 := by positivity
  have il := inv_max_lip (m/2) (den x z) (den x w) hc
  have dd := den_diff R x z w hx
  have b0 := h0_bound x
  have b1 := h1_bound x
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  have key : ∀ c : ℝ, |c| ≤ 1 + R → |ε^2 * c / max (den x z) (m/2) - ε^2 * c / max (den x w) (m/2)|
      ≤ (8*ε^2*(1+R)^2/m^2) * ‖z - w‖ := by
    intro c hcR
    have e : ε^2 * c / max (den x z) (m/2) - ε^2 * c / max (den x w) (m/2)
        = ε^2 * c * (1/max (den x z) (m/2) - 1/max (den x w) (m/2)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε^2)]
    have h1 : (1/(m/2)^2) * |den x z - den x w| ≤ (4/m^2) * (2*(1+R)*‖z-w‖) := by
      have : 1/(m/2)^2 = 4/m^2 := by field_simp; norm_num
      rw [this]; gcongr
    calc ε^2 * |c| * |1 / max (den x z) (m/2) - 1 / max (den x w) (m/2)|
        ≤ ε^2 * (1+R) * ((4/m^2) * (2*(1+R)*‖z-w‖)) := by
          gcongr
          exact le_trans il h1
      _ = _ := by ring
  have k1 := key (-h₁ x) (by rw [abs_neg]; linarith)
  have k2 := key (h₀ x) (by linarith)
  rw [Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sub, gM, Real.norm_eq_abs]
    have : -ε^2*h₁ x = ε^2 * (-h₁ x) := by ring
    rw [this]; exact k1
  · simp only [Prod.snd_sub, gM, Real.norm_eq_abs]
    exact k2

lemma gM_norm (ε m R x : ℝ) (hm : 0 < m) (hx : |x| ≤ R) (z : ℝ×ℝ) :
    ‖gM ε m x z‖ ≤ 2*ε^2*(1+R)/m := by
  have hc : (0:ℝ) < m/2 := by positivity
  have hA : m/2 ≤ max (den x z) (m/2) := le_max_right _ _
  have hA0 : 0 < max (den x z) (m/2) := lt_of_lt_of_le hc hA
  have b0 := h0_bound x
  have b1 := h1_bound x
  have hR0 : 0 ≤ R := le_trans (abs_nonneg x) hx
  have hB0 : 0 ≤ 2*ε^2*(1+R)/m := by positivity
  have key : ∀ c : ℝ, |c| ≤ 1 + R → |ε^2 * c / max (den x z) (m/2)| ≤ 2*ε^2*(1+R)/m := by
    intro c hcR
    rw [abs_div, abs_of_pos hA0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε^2)]
    rw [div_le_iff₀ hA0]
    have : 2*ε^2*(1+R)/m * max (den x z) (m/2) ≥ 2*ε^2*(1+R)/m * (m/2) :=
      mul_le_mul_of_nonneg_left hA hB0
    have e : 2*ε^2*(1+R)/m * (m/2) = ε^2*(1+R) := by field_simp
    have : ε^2 * |c| ≤ ε^2 * (1+R) := by gcongr
    nlinarith
  rw [Prod.norm_def]
  apply max_le
  · simp only [gM, Real.norm_eq_abs]
    have : -ε^2*h₁ x = ε^2 * (-h₁ x) := by ring
    rw [this]; exact key _ (by rw [abs_neg]; linarith)
  · simp only [gM, Real.norm_eq_abs]
    exact key _ (by linarith)

lemma ode_exists (ε m R k : ℝ) (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m) :
    ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧ ∀ x ∈ Set.Icc (-R) R,
      HasDerivWithinAt z (gM ε m x (z x)) (Set.Icc (-R) R) x := by
  have t0 : (0:ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hB : (0:ℝ) ≤ 2*ε^2*(1+R)/m := by positivity
  have hK : (0:ℝ) ≤ 8*ε^2*(1+R)^2/m^2 := by positivity
  have hcont : ∀ z : ℝ×ℝ, Continuous (fun x => gM ε m x z) := by
    intro z
    have hc : ∀ x, 0 < max (den x z) (m/2) := fun x =>
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hd : Continuous (fun x => den x z) := by
      unfold den
      exact (continuous_h0.mul continuous_const).add (continuous_h1.mul continuous_const)
    have hmx : Continuous (fun x => max (den x z) (m/2)) := hd.max continuous_const
    unfold gM
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.mul continuous_h1).div hmx (fun x => (hc x).ne')
    · exact (continuous_const.mul continuous_h0).div hmx (fun x => (hc x).ne')
  have hPL : IsPicardLindelof (fun t z => gM ε m t z) (tmin := -R) (tmax := R) ⟨0, t0⟩ (1,k)
      (Real.toNNReal (2*ε^2*(1+R)/m * R)) 0 (Real.toNNReal (2*ε^2*(1+R)/m))
      (Real.toNNReal (8*ε^2*(1+R)^2/m^2)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun z _ w _ => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
      exact gM_lip ε m R t hm (abs_le.2 ht) z w
    · exact fun z _ => (hcont z).continuousOn
    · intro t ht z _
      rw [Real.coe_toNNReal _ hB]
      exact gM_norm ε m R t hm (abs_le.2 ht) z
    · rw [Real.coe_toNNReal _ hB, Real.coe_toNNReal _ (by positivity)]
      simp
  obtain ⟨z, hz0, hz⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨z, hz0, hz⟩





theorem hh0 (x : ℝ) : HasDerivAt h₀ (x * Real.cos x) x := by
  have := (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))
  refine (this.congr_deriv ?_)
  simp

theorem hh1 (x : ℝ) : HasDerivAt h₁ (x * Real.sin x) x := by
  have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  refine (this.congr_deriv ?_)
  simp

theorem hu (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => h₀ s / s) (Real.cos x - h₀ x / x^2) x := by
  refine ((hh0 x).div (hasDerivAt_id x) hx).congr_deriv ?_
  simp only [id, mul_one, sub_div]
  congr 1
  field_simp

theorem hv (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => h₁ s / s) (Real.sin x - h₁ x / x^2) x := by
  refine ((hh1 x).div (hasDerivAt_id x) hx).congr_deriv ?_
  simp only [id, mul_one, sub_div]
  congr 1
  field_simp

theorem hu' (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun s => Real.cos s - h₀ s / s^2) (-(1 - 2/x^2) * (h₀ x / x)) x := by
  have h2 := ((hh0 x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx))
  refine ((Real.hasDerivAt_cos x).sub h2).congr_deriv ?_
  simp only [h₀]
  field_simp
  ring

theorem hv' (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun s => Real.sin s - h₁ s / s^2) (-(1 - 2/x^2) * (h₁ x / x)) x := by
  have h2 := ((hh1 x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx))
  refine ((Real.hasDerivAt_sin x).sub h2).congr_deriv ?_
  simp only [h₁]
  field_simp
  ring

theorem solves_of_ode (ε k R m : ℝ) (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m) (z : ℝ → ℝ×ℝ)
    (hz0 : z 0 = (1,k)) (hz : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (hden : ∀ x, |x| ≤ R → m/2 ≤ den x (z x)) : Solves ε R (branch ε z) := by
  have hpos : ∀ x, |x| < R → 0 < den x (z x) := fun x hx => by
    have := hden x hx.le; linarith
  have hz1 : ∀ x, |x| < R → HasDerivAt (fun s => (z s).1) (reg ε x (z x)).1 x :=
    fun x hx => by
      simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z x)).comp_hasDerivAt x (hz x hx)
  have hz2 : ∀ x, |x| < R → HasDerivAt (fun s => (z s).2) (reg ε x (z x)).2 x :=
    fun x hx => by
      simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z x)).comp_hasDerivAt x (hz x hx)
  have hD0 : den 0 (z 0) = 1 := by
    simp [den, hz0, h₀, h₁]
  refine ⟨by simp [branch], ?_, ?_⟩
  · have h0R : |(0:ℝ)| < R := by simpa using hR
    have hN : HasDerivAt (fun x : ℝ => ε * x) ε 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul ε
    have hD : HasDerivAt (fun x => den x (z x))
        (0 * Real.cos 0 * (z 0).1 + h₀ 0 * (reg ε 0 (z 0)).1
          + (0 * Real.sin 0 * (z 0).2 + h₁ 0 * (reg ε 0 (z 0)).2)) 0 :=
      ((hh0 0).mul (hz1 0 h0R)).add ((hh1 0).mul (hz2 0 h0R))
    have := hN.div hD (by rw [hD0]; norm_num)
    refine this.congr_deriv ?_
    simp [hD0]
  · intro x hxR hx0
    have hxR' : |x| < R := hxR
    have hd := hpos x hxR
    refine ⟨?_, ?_⟩
    · simp only [branch]
      exact div_ne_zero (mul_ne_zero hε.ne' hx0) hd.ne'
    · set J : Set ℝ := {x | x ≠ 0 ∧ |x| < R} with hJdef
      have hJ : IsOpen J := by
        have h1 : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
        have h2 : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
        exact h1.inter h2
      have hxJ : x ∈ J := ⟨hx0, hxR⟩
      have hP := part1 J hJ (fun x => 1 - 2/x^2) (fun s => h₀ s / s) (fun s => h₁ s / s)
        (fun s => Real.cos s - h₀ s / s^2) (fun s => Real.sin s - h₁ s / s^2)
        (fun s => (z s).1 / ε) (fun s => (z s).2 / ε) 1 one_ne_zero ?_ ?_ x hxJ
      · have hev : (fun s => 1 / branch ε z s) =ᶠ[nhds x]
            (fun s => (z s).1 / ε * (h₀ s / s) + (z s).2 / ε * (h₁ s / s)) := by
          filter_upwards [hJ.mem_nhds hxJ] with s hs
          obtain ⟨hs0, hsR⟩ := hs
          have := (hpos s hsR).ne'
          simp only [branch, den]
          field_simp
        have e2 : deriv (deriv (fun s => 1 / branch ε z s)) x =
            deriv (deriv (fun s => (z s).1 / ε * (h₀ s / s) + (z s).2 / ε * (h₁ s / s))) x :=
          (hev.deriv).deriv_eq
        have e3 : 1 / ((z x).1 / ε * (h₀ x / x) + (z x).2 / ε * (h₁ x / x)) = branch ε z x := by
          have := hd.ne'
          simp only [branch, den] at this ⊢
          field_simp
        rw [e2]
        simp only [] at hP
        rw [e3] at hP
        linarith
      · intro s hs
        obtain ⟨hs0, hsR⟩ := hs
        have hdn := hpos s hsR
        refine ⟨hu s hs0, hv s hs0, hu' s hs0, hv' s hs0, ?_⟩
        simp only [h₀, h₁]
        field_simp
        ring_nf
        linear_combination s^3 * Real.sin_sq_add_cos_sq s
      · intro s hs
        obtain ⟨hs0, hsR⟩ := hs
        have hdn := hpos s hsR
        have hdn' := hdn.ne'
        have hPe : (z s).1 / ε * (h₀ s / s) + (z s).2 / ε * (h₁ s / s)
            = den s (z s) / (ε * s) := by
          simp only [den]; field_simp
        refine ⟨?_, ?_, ?_⟩
        · beta_reduce; rw [hPe]; exact div_ne_zero hdn.ne' (mul_ne_zero hε.ne' hs0)
        · refine ((hz1 s hsR).div_const ε).congr_deriv ?_
          simp only [reg]
          rw [hPe]
          simp only [den] at hdn'
          field_simp
        · refine ((hz2 s hsR).div_const ε).congr_deriv ?_
          simp only [reg]
          rw [hPe]
          simp only [den] at hdn'
          field_simp

theorem part2 : ∀ (ε k R m : ℝ), 0 < ε → 0 < R → 0 < m →
      (∀ x, |x| ≤ R → m ≤ den x (1,k)) →
      8*ε^2*(1+R)^2*R ≤ m^2 →
      ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/m^3) := by
  intro ε k R m hε hR hm hden hsm
  obtain ⟨z, hz0, hz⟩ := ode_exists ε m R k hε hR hm
  have t0 : (0:ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hB0 : (0:ℝ) ≤ 2*ε^2*(1+R)/m := by positivity
  have hlip : ∀ x, |x| ≤ R → ‖z x - (1,k)‖ ≤ 2*ε^2*(1+R)/m * |x| := by
    intro x hx
    have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hz
      (fun y hy => gM_norm ε m R y hm (abs_le.2 hy) (z y)) t0 (abs_le.1 hx |> fun h => ⟨h.1, h.2⟩)
    rw [hz0] at this
    simpa using this
  have hdd : ∀ x, |x| ≤ R → |den x (z x) - den x (1,k)| ≤ 4*ε^2*(1+R)^2*|x|/m := by
    intro x hx
    have h1 := den_diff R x (z x) (1,k) hx
    have h2 := hlip x hx
    calc |den x (z x) - den x (1,k)| ≤ 2*(1+R)*‖z x - (1,k)‖ := h1
      _ ≤ 2*(1+R)*(2*ε^2*(1+R)/m * |x|) := by gcongr
      _ = 4*ε^2*(1+R)^2*|x|/m := by ring
  have hdz : ∀ x, |x| ≤ R → m/2 ≤ den x (z x) := by
    intro x hx
    have h1 := hdd x hx
    have h2 : 4*ε^2*(1+R)^2*|x|/m ≤ m/2 := by
      rw [div_le_iff₀ hm]
      have : 4*ε^2*(1+R)^2*|x| ≤ 4*ε^2*(1+R)^2*R := by gcongr
      nlinarith
    have h3 := hden x hx
    have h4 := (abs_le.1 (h1.trans h2)).1
    linarith
  have hgM : ∀ x, |x| ≤ R → gM ε m x (z x) = reg ε x (z x) := by
    intro x hx
    have := max_eq_left (hdz x hx)
    unfold gM reg
    rw [this]
  have hder : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x := by
    intro x hx
    have h := (hz x ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩).hasDerivAt
      (Icc_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2)
    rwa [hgM x hx.le] at h
  refine ⟨z, hz0, hder, solves_of_ode ε k R m hε hR hm z hz0 hder hdz, fun x hx => ⟨hdz x hx, ?_⟩⟩
  have hDz := hdz x hx
  have hD0 := hden x hx
  have hdx := hdd x hx
  have hDzp : 0 < den x (z x) := by linarith
  have hD0p : 0 < den x (1,k) := by linarith
  unfold branch approx
  rw [div_sub_div _ _ hDzp.ne' hD0p.ne', abs_div, abs_of_pos (mul_pos hDzp hD0p), div_le_iff₀ (mul_pos hDzp hD0p)]
  have hT : 0 ≤ 8*ε^3*(1+R)^2*|x|^2/m^3 := by positivity
  have e1 : |ε*x*den x (1,k) - den x (z x)*(ε*x)| = ε * |x| * |den x (z x) - den x (1,k)| := by
    have : ε*x*den x (1,k) - den x (z x)*(ε*x) = -(ε*x)*(den x (z x) - den x (1,k)) := by ring
    rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos hε]
  have e2 : 8*ε^3*(1+R)^2*|x|^2/m^3 * (m/2*m) = 4*ε^3*(1+R)^2*|x|^2/m := by
    field_simp; ring
  have e3 : ε * |x| * (4*ε^2*(1+R)^2*|x|/m) = 4*ε^3*(1+R)^2*|x|^2/m := by ring
  have h5 : 8*ε^3*(1+R)^2*|x|^2/m^3 * (m/2*m) ≤ 8*ε^3*(1+R)^2*|x|^2/m^3 * (den x (z x)*den x (1,k)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hDz hD0 hm.le hDzp.le) hT
  rw [e1]
  calc ε * |x| * |den x (z x) - den x (1,k)| ≤ ε * |x| * (4*ε^2*(1+R)^2*|x|/m) := by gcongr
    _ = 8*ε^3*(1+R)^2*|x|^2/m^3 * (m/2*m) := by rw [e3, e2]
    _ ≤ _ := h5


lemma den_ge_half (k x : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hx : |x| ≤ 1/10) :
    1/2 ≤ den x (1,k) := by
  have hs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hc2 : 1 - x^2/2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have ha : 0 ≤ |x| := abs_nonneg x
  have h1 : |x * Real.sin x| ≤ |x| * |x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs ha
  have h2 : |h₁ x| ≤ 2 * |x| := by
    unfold h₁
    calc |Real.sin x - x * Real.cos x| ≤ |Real.sin x| + |x * Real.cos x| := abs_sub _ _
      _ ≤ |x| + |x| * 1 := by
        rw [abs_mul]
        exact add_le_add hs (mul_le_mul_of_nonneg_left hc ha)
      _ = 2 * |x| := by ring
  have h3 : |k * h₁ x| ≤ |h₁ x| := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_of_le_one_left (abs_nonneg _) hk1
  have hxx : |x| * |x| = x^2 := by rw [← sq, sq_abs]
  have e : den x (1,k) = (Real.cos x + x * Real.sin x) + k * h₁ x := by
    simp [den, h₀]; ring
  rw [e]
  have := (abs_le.mp h1).1
  have := (abs_le.mp h3).1
  nlinarith [abs_le.mp h1, abs_le.mp h3]

lemma h1_pos (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : 0 < h₁ x := by
  have hs : x - x^3/6 < Real.sin x := Real.sin_gt_sub_cube h0
  have hb := Real.cos_bound (x := x) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hb
  have hc : Real.cos x ≤ 1 - x^2/2 + x^4 * (5/96) := by
    have := (abs_le.mp hb).2; linarith
  unfold h₁
  have : x * Real.cos x ≤ x * (1 - x^2/2 + x^4 * (5/96)) :=
    mul_le_mul_of_nonneg_left hc h0.le
  have h3 : 0 < x^3 := by positivity
  have h5 : x^5 ≤ x^3 := by
    have : x^5 = x^3 * x^2 := by ring
    have hx2 : x^2 ≤ 1 := by nlinarith
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hx2 h3.le]
  nlinarith

theorem part3 (hP2 : ∀ (ε k R m : ℝ), 0 < ε → 0 < R → 0 < m →
      (∀ x, |x| ≤ R → m ≤ den x (1,k)) →
      8*ε^2*(1+R)^2*R ≤ m^2 →
      ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/m^3)) :
    (∀ (ε : ℝ), 0 < ε → ∃ (R : ℝ) (Y : ℝ → ℝ → ℝ), 0 < R ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, Solves ε R (Y k)) ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, ∀ j ∈ Set.Icc (0:ℝ) 1,
        (∀ᶠ x in nhds 0, Y k x = Y j x) → k=j)) := by
  intro ε hε
  set R : ℝ := min (1/10) (1/(64*(ε^2+1))) with hR
  have hRpos : 0 < R := lt_min (by norm_num) (by positivity)
  have hR1 : R ≤ 1/10 := min_le_left _ _
  have hR2 : R ≤ 1/(64*(ε^2+1)) := min_le_right _ _
  have hden : ∀ k ∈ Set.Icc (0:ℝ) 1, ∀ x, |x| ≤ R → (1/2:ℝ) ≤ den x (1,k) :=
    fun k hk x hx => den_ge_half k x hk.1 hk.2 (hx.trans hR1)
  have hsmall : 8*ε^2*(1+R)^2*R ≤ (1/2:ℝ)^2 := by
    have h1 : (1+R)^2 ≤ 2 := by nlinarith
    have h2 : R * (64*(ε^2+1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hR2 (by positivity : (0:ℝ) ≤ 64*(ε^2+1))
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    have h3 : 8*ε^2*(1+R)^2*R ≤ 8*ε^2*2*R := by
      have : 0 ≤ 8*ε^2 := by positivity
      have := mul_le_mul_of_nonneg_left h1 this
      nlinarith
    nlinarith [sq_nonneg ε]
  have key : ∀ k : ℝ, k ∈ Set.Icc (0:ℝ) 1 → ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → (1/2:ℝ)/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/(1/2)^3) :=
    fun k hk => hP2 ε k R (1/2) hε hRpos (by norm_num) (hden k hk) hsmall
  choose! z hz using key
  refine ⟨R, fun k => branch ε (z k), hRpos, fun k hk => (hz k hk).2.2.1, ?_⟩
  intro k hk j hj hev
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min δ0 R with hδdef
  have hδpos : 0 < δ := lt_min hδ0 hRpos
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  obtain ⟨hk0, hk1, -, hk3⟩ := hz k hk
  obtain ⟨hj0, hj1, -, hj3⟩ := hz j hj
  -- den equality
  have hdeneq : ∀ x, |x| < δ → den x (z k x) = den x (z j x) := by
    intro x hx
    have hxR : |x| ≤ R := by linarith
    by_cases hx0 : x = 0
    · subst hx0
      rw [hk0, hj0]; simp [den, h0_zero, h1_zero]
    · have e := hδ (y := x) (by rw [Real.dist_eq, sub_zero]; linarith)
      have a1 := (hk3 x hxR).1
      have a2 := (hj3 x hxR).1
      unfold branch at e
      have p1 : 0 < den x (z k x) := by linarith
      have p2 : 0 < den x (z j x) := by linarith
      rw [div_eq_div_iff p1.ne' p2.ne'] at e
      have : ε * x ≠ 0 := mul_ne_zero hε.ne' hx0
      have := mul_left_cancel₀ this e
      linarith
  have hball : Set.Ioo (-δ) δ = Metric.ball (0:ℝ) δ := by
    ext x; simp [Real.dist_eq, abs_lt]
  have hderiv : ∀ x ∈ Metric.ball (0:ℝ) δ,
      HasDerivAt (fun s => z k s - z j s) 0 x := by
    intro x hx
    have hx' : |x| < δ := by simpa [Real.dist_eq] using hx
    have h1 := hk1 x (by linarith)
    have h2 := hj1 x (by linarith)
    have := h1.sub h2
    have e : reg ε x (z k x) - reg ε x (z j x) = 0 := by
      unfold reg; rw [hdeneq x hx']; simp
    rwa [e] at this
  have hconst : ∀ x ∈ Metric.ball (0:ℝ) δ, z k x - z j x = z k 0 - z j 0 := by
    intro x hx
    refine IsOpen.is_const_of_deriv_eq_zero (f := fun s => z k s - z j s)
      Metric.isOpen_ball (convex_ball (0:ℝ) δ).isPreconnected
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hderiv y hy).deriv) hx (Metric.mem_ball_self hδpos)
  set x0 : ℝ := δ/2 with hx0
  have hx0pos : 0 < x0 := by positivity
  have hx0ball : x0 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0pos]; rw [hx0]; linarith
  have hx0lt : |x0| < δ := by simpa [Real.dist_eq] using hx0ball
  have hc := hconst x0 hx0ball
  rw [hk0, hj0] at hc
  have hc1 : (z k x0).1 = (z j x0).1 := by
    have := congrArg Prod.fst hc; simp at this; linarith
  have hc2 : (z k x0).2 - (z j x0).2 = k - j := by
    have := congrArg Prod.snd hc; simpa using this
  have hd := hdeneq x0 hx0lt
  unfold den at hd
  rw [hc1] at hd
  have : h₁ x0 * (k - j) = 0 := by rw [← hc2]; linarith
  have hpos : 0 < h₁ x0 := h1_pos x0 hx0pos (by linarith)
  have := (mul_eq_zero.mp this).resolve_left hpos.ne'
  linarith

end

end OMA.Aux405203

theorem OMA.solution : type_of% @OMA.S_mo_405203.main :=
  ⟨OMA.Aux405203.part1, OMA.Aux405203.part2, OMA.Aux405203.part3 OMA.Aux405203.part2⟩
