import OMAStatements.S_mo_175754
import Mathlib

namespace W236C
open Set Metric Polynomial

lemma fiber_infinite (f : ℂ → ℝ) (z0 : ℂ) (ρ : ℝ) (hf : ContinuousOn f (ball z0 ρ))
    (z1 z2 : ℂ) (h1 : z1 ∈ ball z0 ρ) (h2 : z2 ∈ ball z0 ρ) (c : ℝ)
    (hc1 : f z1 < c) (hc2 : c < f z2) : {z | z ∈ ball z0 ρ ∧ f z = c}.Infinite := by
  have hd : z2 - z1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hc2; linarith
  set d := z2 - z1 with hd_def
  set rm := max (dist z1 z0) (dist z2 z0) with hrm
  have hrmρ : rm < ρ := max_lt (mem_ball.mp h1) (mem_ball.mp h2)
  set ε := (ρ - rm) / (2 * (‖d‖ + 1)) with hε
  have hε0 : 0 < ε := by
    apply div_pos (by linarith); positivity
  have hεd : ε * ‖d‖ < ρ - rm := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg d]
  let γ : ℝ → ℝ → ℂ := fun s τ => z1 + (τ : ℂ) * d + ((s * τ * (1 - τ) : ℝ) : ℂ) * (Complex.I * d)
  have hγin : ∀ s ∈ Icc 0 ε, ∀ τ ∈ Icc (0 : ℝ) 1, γ s τ ∈ ball z0 ρ := by
    intro s hs τ hτ
    have hq : z1 + (τ : ℂ) * d ∈ closedBall z0 rm := by
      have := (convex_closedBall z0 rm) (mem_closedBall.mpr (le_max_left _ _))
        (mem_closedBall.mpr (le_max_right _ _)) (by linarith [hτ.2] : (0:ℝ) ≤ 1 - τ) hτ.1
        (by ring : (1 - τ) + τ = 1)
      convert this using 1
      simp only [hd_def, Complex.real_smul]; push_cast; ring
    have ha : |s * τ * (1 - τ)| ≤ ε := by
      have h0 : 0 ≤ s * τ * (1 - τ) := mul_nonneg (mul_nonneg hs.1 hτ.1) (by linarith [hτ.2])
      rw [abs_of_nonneg h0]
      have : τ * (1 - τ) ≤ 1 := by nlinarith [hτ.1, hτ.2]
      nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    rw [mem_ball]
    calc dist (γ s τ) z0 ≤ dist (γ s τ) (z1 + (τ : ℂ) * d) + dist (z1 + (τ : ℂ) * d) z0 :=
          dist_triangle _ _ _
      _ ≤ ε * ‖d‖ + rm := by
          gcongr
          · simp only [γ, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Complex.norm_I, one_mul, Real.norm_eq_abs]
            rw [← abs_mul, ← abs_mul]
            exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
          · exact mem_closedBall.mp hq
      _ < ρ := by linarith
  have hex : ∀ s ∈ Icc 0 ε, ∃ τ ∈ Icc (0 : ℝ) 1, f (γ s τ) = c ∧ τ ≠ 0 ∧ τ ≠ 1 := by
    intro s hs
    have hcont : ContinuousOn (fun τ => f (γ s τ)) (Icc 0 1) := by
      apply hf.comp (by fun_prop) (fun τ hτ => hγin s hs τ hτ)
    have h0 : γ s 0 = z1 := by simp [γ]
    have h1' : γ s 1 = z2 := by simp [γ, hd_def]
    obtain ⟨τ, hτ, hτc⟩ := intermediate_value_Icc (zero_le_one) hcont
      (show c ∈ Icc (f (γ s 0)) (f (γ s 1)) by rw [h0, h1']; exact ⟨hc1.le, hc2.le⟩)
    refine ⟨τ, hτ, hτc, ?_, ?_⟩
    · rintro rfl; simp only at hτc; rw [h0] at hτc; linarith
    · rintro rfl; simp only at hτc; rw [h1'] at hτc; linarith
  choose! T hT using hex
  apply Set.infinite_of_injOn_mapsTo (f := fun s => γ s (T s)) (s := Icc 0 ε)
  · intro s hs s' hs' heq
    obtain ⟨hτ, -, hτ0, hτ1⟩ := hT s hs
    obtain ⟨hτ', -, hτ0', hτ1'⟩ := hT s' hs'
    simp only [γ] at heq
    have key : ((T s : ℂ) + ((s * T s * (1 - T s) : ℝ) : ℂ) * Complex.I) * d =
        ((T s' : ℂ) + ((s' * T s' * (1 - T s') : ℝ) : ℂ) * Complex.I) * d := by
      linear_combination heq
    have key2 := mul_right_cancel₀ hd key
    have hre := congrArg Complex.re key2
    have him := congrArg Complex.im key2
    simp at hre him
    rw [hre] at him
    have hpos : 0 < T s' * (1 - T s') := by
      have := lt_of_le_of_ne hτ'.1 (Ne.symm hτ0')
      have := lt_of_le_of_ne hτ'.2 hτ1'
      nlinarith
    have : (s - s') * (T s' * (1 - T s')) = 0 := by linear_combination him
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · intro s hs
    exact ⟨hγin s hs _ (hT s hs).1, (hT s hs).2.1⟩
  · exact Set.Icc_infinite hε0

lemma fiber_infinite' (f : ℂ → ℝ) (z0 : ℂ) (ρ : ℝ) (hf : ContinuousOn f (ball z0 ρ))
    (z1 z2 : ℂ) (h1 : z1 ∈ ball z0 ρ) (h2 : z2 ∈ ball z0 ρ) (c : ℝ)
    (hc : c ∈ Ioo (min (f z1) (f z2)) (max (f z1) (f z2))) :
    {z | z ∈ ball z0 ρ ∧ f z = c}.Infinite := by
  rcases le_total (f z1) (f z2) with h | h
  · rw [min_eq_left h, max_eq_right h] at hc
    exact fiber_infinite f z0 ρ hf z1 z2 h1 h2 c hc.1 hc.2
  · rw [min_eq_right h, max_eq_left h] at hc
    exact fiber_infinite f z0 ρ hf z2 z1 h2 h1 c hc.1 hc.2

lemma no_embed (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0) (z0 : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : ContinuousOn g (ball z0 ρ)) (hinj : InjOn g (ball z0 ρ))
    (hZ : ∀ z ∈ ball z0 ρ, OMA.S_mo_175754.planeEval p (g z) = 0) : False := by
  have hz0 : z0 ∈ ball z0 ρ := mem_ball_self hρ
  have hz2 : z0 + ((ρ / 2 : ℝ) : ℂ) ∈ ball z0 ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hne2 : z0 + ((ρ / 2 : ℝ) : ℂ) ≠ z0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  by_cases hconst : ∀ z ∈ ball z0 ρ, (g z).re = (g z0).re
  · have hcim : ContinuousOn (fun z => (g z).im) (ball z0 ρ) :=
      Complex.continuous_im.comp_continuousOn hg
    have hneq : (g z0).im ≠ (g (z0 + ((ρ / 2 : ℝ) : ℂ))).im := by
      intro h
      apply hne2
      apply hinj hz2 hz0
      apply Complex.ext
      · rw [hconst _ hz2]
      · exact h.symm
    set a := (g z0).im
    set b := (g (z0 + ((ρ / 2 : ℝ) : ℂ))).im
    have hmid : (a + b) / 2 ∈ Ioo (min a b) (max a b) := by
      rcases lt_or_gt_of_ne hneq with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; constructor <;> linarith
      · rw [min_eq_right h.le, max_eq_left h.le]; constructor <;> linarith
    have hinf := fiber_infinite' (fun z => (g z).im) z0 ρ hcim z0 _ hz0 hz2 _ hmid
    apply hinf
    apply Set.Subsingleton.finite
    intro x hx y hy
    apply hinj hx.1 hy.1
    apply Complex.ext
    · rw [hconst _ hx.1, hconst _ hy.1]
    · exact hx.2.trans hy.2.symm
  · push_neg at hconst
    obtain ⟨z1, hz1, hre⟩ := hconst
    have hcre : ContinuousOn (fun z => (g z).re) (ball z0 ρ) :=
      Complex.continuous_re.comp_continuousOn hg
    set a := (g z1).re
    set b := (g z0).re
    have hab : min a b < max a b := by
      rcases lt_or_gt_of_ne hre with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    have hE : {x : ℝ | p.map (Polynomial.evalRingHom x) = 0}.Finite := by
      apply (Polynomial.finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hp)).subset
      intro x hx
      simp only [mem_setOf_eq] at hx ⊢
      have := congrArg (fun q => Polynomial.coeff q p.natDegree) hx
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    obtain ⟨c, hcI, hcE⟩ := ((Set.Ioo_infinite hab).diff hE).nonempty
    have hinf := fiber_infinite' (fun z => (g z).re) z0 ρ hcre z1 z0 hz1 hz0 c hcI
    apply hinf
    have hq : p.map (Polynomial.evalRingHom c) ≠ 0 := hcE
    have hS0 : {w : ℂ | w.re = c ∧ OMA.S_mo_175754.planeEval p w = 0}.Finite := by
      apply Set.Finite.of_finite_image (f := Complex.im)
      · apply (Polynomial.finite_setOfPred_isRoot hq).subset
        rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
        simp only [mem_setOf_eq, OMA.S_mo_175754.planeEval, hw1] at hw2 ⊢
        exact hw2
      · intro w hw w' hw' h
        exact Complex.ext (hw.1.trans hw'.1.symm) h
    apply Set.Finite.of_finite_image (f := g)
    · apply hS0.subset
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz.2, hZ z hz.1⟩
    · exact hinj.mono (fun z hz => hz.1)

end W236C

namespace W236C
open MeasureTheory Set Metric

lemma retract_id (_P : Polynomial ℂ) {n : ℕ} {S : Set (Fin n → ℝ)} (Φ : ℂ → S) (Ψ : S → ℂ)
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hA : ∃ (A : Set ℂ) (p : Polynomial (Polynomial ℝ)), IsClosed A ∧ p ≠ 0 ∧
      (∀ z ∈ A, OMA.S_mo_175754.planeEval p z = 0) ∧ InjOn Φ Aᶜ)
    (hRI : Function.RightInverse Ψ Φ) : ∀ z, Ψ (Φ z) = z := by
  obtain ⟨A, p, hAc, hp, hZ, hinj⟩ := hA
  by_contra hcon
  push_neg at hcon
  obtain ⟨z0, hz0⟩ := hcon
  have hO : IsOpen {z | Ψ (Φ z) ≠ z} := isOpen_ne_fun (hΨ.comp hΦ) continuous_id
  by_cases hOA : ∃ z, Ψ (Φ z) ≠ z ∧ z ∉ A
  · obtain ⟨z1, hz1, hz1A⟩ := hOA
    have hOpen : IsOpen ({z | Ψ (Φ z) ≠ z} ∩ Aᶜ) := hO.inter hAc.isOpen_compl
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hOpen z1 ⟨hz1, hz1A⟩
    have hgA : ∀ z ∈ ball z1 ρ, Ψ (Φ z) ∈ A := by
      intro z hz
      by_contra hgA
      have hzz := hball hz
      apply hzz.1
      exact hinj hgA hzz.2 (hRI (Φ z))
    apply no_embed p hp z1 ρ hρ (fun z => Ψ (Φ z)) (hΨ.comp hΦ).continuousOn
    · intro z hz w hw h
      have h' : Φ z = Φ w := by
        have e1 := hRI (Φ z)
        have e2 := hRI (Φ w)
        simp only at h
        rw [← e1, ← e2, h]
      exact hinj (hball hz).2 (hball hw).2 h'
    · intro z hz; exact hZ _ (hgA z hz)
  · push_neg at hOA
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO z0 hz0
    apply no_embed p hp z0 ρ hρ (fun z => z) continuousOn_id (injOn_id _)
    intro z hz
    exact hZ z (hOA z (hball hz))

end W236C

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_175754.main := by
  intro P _ μ _ _ _ n S Φ Q Ψ hΦ hQ hΨ _ _ hA hRI hsemi hsemi2
  have hid := W236C.retract_id P Φ Ψ hΦ hΨ hA hRI
  have hΦm : Measurable Φ := hΦ.measurable
  have hΨm : Measurable Ψ := hΨ.measurable
  let e : ℂ ≃ᵐ S :=
    { toFun := Φ, invFun := Ψ, left_inv := hid, right_inv := hRI,
      measurable_toFun := hΦm, measurable_invFun := hΨm }
  have hmap : ∀ E : Set S, (Measure.map Φ μ) E = μ (Φ ⁻¹' E) := fun E => e.map_apply E
  have hit : ∀ i : ℕ, ∀ z, Φ (P.eval^[i] z) = Q^[i] (Φ z) := fun i z =>
    (hsemi.iterate_right i) z
  have hb1 : ∀ (m : ℕ) (L : ℂ → Fin m) (k : ℕ),
      OMA.S_mo_175754.block P.eval μ L k =
        OMA.S_mo_175754.block Q (Measure.map Φ μ) (L ∘ Ψ) k := by
    intro m L k
    unfold OMA.S_mo_175754.block
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [measureReal_def, measureReal_def, hmap]
    congr 3
    ext z
    simp only [mem_setOf_eq, mem_preimage, Function.comp, ← hit, hid]
  have hb2 : ∀ (m : ℕ) (L : S → Fin m) (k : ℕ),
      OMA.S_mo_175754.block Q (Measure.map Φ μ) L k =
        OMA.S_mo_175754.block P.eval μ (L ∘ Φ) k := by
    intro m L k
    unfold OMA.S_mo_175754.block
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [measureReal_def, measureReal_def, hmap]
    congr 3
    ext z
    simp only [mem_setOf_eq, mem_preimage, Function.comp, ← hit]
  unfold OMA.S_mo_175754.entropy
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun L => iSup_le fun hL => ?_
    refine le_iSup_of_le m (le_iSup_of_le (L ∘ Ψ) (le_iSup_of_le (hL.comp hΨm) ?_))
    simp only [hb1]
    exact le_rfl
  · refine iSup_le fun m => iSup_le fun L => iSup_le fun hL => ?_
    refine le_iSup_of_le m (le_iSup_of_le (L ∘ Φ) (le_iSup_of_le (hL.comp hΦm) ?_))
    simp only [hb2]
    exact le_rfl
