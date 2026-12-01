import OMAStatements.S_mo_395311

namespace OMA.P_mo_395311

open OMA.S_mo_395311 Complex Set Filter Topology

lemma U_open (ρ : ℝ) : IsOpen (U ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma K_bounds {ρ : ℝ} {x : ℂ} (hx : x ∈ closure (U ρ)) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ ρ := by
  have h : closure (U ρ) ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  exact h hx

/-- Evaluation at a point of the closed annulus. -/
noncomputable def ev (ρ : ℝ) (x : closure (U ρ)) : A ρ →ₐ[ℂ] ℂ where
  toFun a := a.1 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Build an element of `A ρ` from a function on `ℂ`. -/
def mk (ρ : ℝ) (F : ℂ → ℂ) (hc : ContinuousOn F (closure (U ρ)))
    (hd : DifferentiableOn ℂ F (U ρ)) : A ρ :=
  ⟨⟨(closure (U ρ)).domRestrict F, hc.domRestrict⟩, F, hd, fun _ => rfl⟩

lemma ev_mk (ρ : ℝ) (F : ℂ → ℂ) (hc : ContinuousOn F (closure (U ρ)))
    (hd : DifferentiableOn ℂ F (U ρ)) (x : closure (U ρ)) : ev ρ x (mk ρ F hc hd) = F x := rfl

lemma ext_ev {ρ : ℝ} {a b : A ρ} (h : ∀ x, ev ρ x a = ev ρ x b) : a = b :=
  Subtype.ext (ContinuousMap.ext h)

lemma ext_cont {ρ : ℝ} (a : A ρ) : ∃ F : ℂ → ℂ, ContinuousOn F (closure (U ρ)) ∧
    DifferentiableOn ℂ F (U ρ) ∧ ∀ x : closure (U ρ), F x = ev ρ x a := by
  obtain ⟨F, hd, hF⟩ := a.2
  refine ⟨F, ?_, hd, hF⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closure (U ρ)).domRestrict F = fun x => a.1 x := funext hF
  rw [h]
  exact a.1.continuous

/-- The coordinate function. -/
def zel (ρ : ℝ) : A ρ := mk ρ id continuousOn_id differentiableOn_id

lemma ev_zel (ρ : ℝ) (x : closure (U ρ)) : ev ρ x (zel ρ) = x := rfl

lemma range_bound {a b : ℝ} (ψ : A a ≃ₐ[ℂ] A b) (w : closure (U b)) :
    1 ≤ ‖ev b w (ψ (zel a))‖ ∧ ‖ev b w (ψ (zel a))‖ ≤ a := by
  by_contra hne
  obtain ⟨l, hl⟩ : ∃ l, ev b w (ψ (zel a)) = l := ⟨_, rfl⟩
  rw [hl] at hne
  have hx : ∀ x ∈ closure (U a), x + -l ≠ 0 := fun x hx h0 =>
    hne (by rw [← add_neg_eq_zero.1 h0]; exact K_bounds hx)
  have h1 : (zel a + algebraMap ℂ (A a) (-l)) *
      mk a (fun z => (z + -l)⁻¹) ((continuousOn_id.add continuousOn_const).inv₀ hx)
        ((differentiableOn_id.add_const (-l)).inv
          fun x hx' => hx x ((subset_closure : U a ⊆ closure (U a)) hx')) = 1 := by
    apply ext_ev
    intro x
    rw [map_mul, map_add, AlgHom.commutes, ev_mk, ev_zel, map_one]
    exact mul_inv_cancel₀ (hx x x.2)
  have h2 := congrArg (fun t => ev b w (ψ t)) h1
  simp only [map_mul, map_add, AlgEquiv.commutes, AlgHom.commutes, map_one, hl] at h2
  simp at h2

lemma comp_formula {a b : ℝ} (ψ : A a ≃ₐ[ℂ] A b) (f : A a) (w : closure (U b))
    (hw : ev b w (ψ (zel a)) ∈ U a) :
    ev b w (ψ f) = ev a ⟨ev b w (ψ (zel a)), subset_closure hw⟩ f := by
  obtain ⟨F, hc, hd, hF⟩ := ext_cont f
  have h3 : ev b w (ψ f) = F (ev b w (ψ (zel a))) := by
    obtain ⟨l, hl⟩ : ∃ l, ev b w (ψ (zel a)) = l := ⟨_, rfl⟩
    have hl' : l ∈ U a := hl ▸ hw
    have hn : U a ∈ 𝓝 l := (U_open a).mem_nhds hl'
    have h1 : f = algebraMap ℂ (A a) (F l) + (zel a + algebraMap ℂ (A a) (-l)) *
        mk a (dslope F l)
          ((continuousOn_dslope (mem_of_superset hn subset_closure)).2
            ⟨hc, hd.differentiableAt hn⟩)
          ((differentiableOn_dslope hn).2 hd) := by
      apply ext_ev
      intro x
      rw [map_add, map_mul, map_add, AlgHom.commutes, AlgHom.commutes, ev_mk, ev_zel, ← hF x]
      have := sub_smul_dslope F l x
      rw [smul_eq_mul] at this
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      linear_combination -this
    have h2 := congrArg (fun t => ev b w (ψ t)) h1
    simp only [map_mul, map_add, AlgEquiv.commutes, AlgHom.commutes, hl] at h2
    simpa [hl] using h2
  rw [h3, ← hF]

lemma open_sub (a : ℝ) (V : Set ℂ) (hV : IsOpen V)
    (hsub : ∀ z ∈ V, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ a) : V ⊆ U a := by
  intro z hz
  have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) * z) (1 : ℝ) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), ((t : ℝ) : ℂ) * z ∈ V :=
    hcont.preimage_mem_nhds (hV.mem_nhds (by simpa using hz))
  have hev2 := hev.and (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hz1 := hsub z hz
  refine ⟨lt_of_le_of_ne hz1.1 ?_, lt_of_le_of_ne hz1.2 ?_⟩
  · intro h1
    obtain ⟨t, ⟨ht, ht0⟩, ht1⟩ :=
      ((hev2.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and self_mem_nhdsWithin).exists
    have h := (hsub _ ht).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, ← h1] at h
    have ht1' : t < 1 := ht1
    linarith
  · intro h1
    obtain ⟨t, ⟨ht, ht0⟩, ht1⟩ :=
      ((hev2.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
    have h := (hsub _ ht).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, h1] at h
    have ht1' : 1 < t := ht1
    nlinarith

lemma exp_mem_U {b : ℝ} (hb : 1 < b) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < Real.log b) :
    exp w ∈ U b := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp]
    exact Real.one_lt_exp_iff.2 h0
  · rw [Complex.norm_exp]
    calc Real.exp w.re < Real.exp (Real.log b) := Real.exp_lt_exp.2 h1
      _ = b := Real.exp_log (by linarith)

lemma strip_convex (L : ℝ) : Convex ℝ (re ⁻¹' Ioo 0 L) :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt L)

lemma U_preconnected {b : ℝ} (hb : 1 < b) : IsPreconnected (U b) := by
  have h : U b = exp '' (re ⁻¹' Ioo 0 (Real.log b)) := by
    ext z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by
        intro h0
        have := hz.1
        rw [h0, norm_zero] at this
        linarith
      refine ⟨log z, ⟨?_, ?_⟩, exp_log hz0⟩
      · rw [Complex.log_re]
        exact Real.log_pos hz.1
      · rw [Complex.log_re]
        exact Real.log_lt_log (by linarith [hz.1]) hz.2
    · rintro ⟨w, hw, rfl⟩
      exact exp_mem_U hb hw.1 hw.2
  rw [h]
  exact (strip_convex _).isPreconnected.image _ continuous_exp.continuousOn

lemma maps_open {a b : ℝ} (ha : 1 < a) (ψ : A a ≃ₐ[ℂ] A b) (w : closure (U b))
    (hw : (w : ℂ) ∈ U b) : ev b w (ψ (zel a)) ∈ U a := by
  have hb : 1 < b := lt_trans hw.1 hw.2
  obtain ⟨Γ, hc, hd, hΓ⟩ := ext_cont (ψ (zel a))
  have han : AnalyticOnNhd ℂ Γ (U b) := (analyticOnNhd_iff_differentiableOn (U_open b)).2 hd
  rcases han.is_constant_or_isOpen (U_preconnected hb) with ⟨c, hcst⟩ | hopen
  · exfalso
    have heq : EqOn Γ (fun _ => c) (closure (U b)) :=
      Set.EqOn.of_subset_closure hcst hc continuousOn_const subset_closure subset_rfl
    have h1 : ψ (zel a) = algebraMap ℂ (A b) c := by
      apply ext_ev
      intro x
      rw [← hΓ x, AlgHom.commutes]
      exact heq x.2
    have h2 : zel a = algebraMap ℂ (A a) c := by
      apply ψ.injective
      rw [h1, AlgEquiv.commutes]
    have hp : ∀ x : closure (U a), (x : ℂ) = c := by
      intro x
      have := congrArg (ev a x) h2
      rw [AlgHom.commutes, ev_zel] at this
      exact this
    have hm : (((1 + a) / 2 : ℝ) : ℂ) ∈ U a := by
      refine ⟨?_, ?_⟩ <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] <;>
        linarith
    have hm' : -(((1 + a) / 2 : ℝ) : ℂ) ∈ U a := by
      refine ⟨?_, ?_⟩ <;> rw [norm_neg]
      · exact hm.1
      · exact hm.2
    have e1 := hp ⟨_, subset_closure hm⟩
    have e2 := hp ⟨_, subset_closure hm'⟩
    simp only at e1 e2
    have e3 : (((1 + a) / 2 : ℝ) : ℂ) = 0 := by
      have := e1.trans e2.symm
      linear_combination this / 2
    have e4 : ((1 + a) / 2 : ℝ) = 0 := by exact_mod_cast e3
    linarith
  · have hV := hopen (U b) subset_rfl (U_open b)
    have hsub : ∀ z ∈ Γ '' U b, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ a := by
      rintro _ ⟨z, hz, rfl⟩
      have := range_bound ψ ⟨z, subset_closure hz⟩
      rw [← hΓ] at this
      exact this
    have := open_sub a _ hV hsub ⟨w, hw, rfl⟩
    rw [hΓ] at this
    exact this

lemma two_val (u : ℝ → ℝ) (hu : Continuous u) (r : ℝ) (hr : 1 < r)
    (h : ∀ y, u y = 1 ∨ u y = r) (y : ℝ) : u y = u 0 := by
  by_contra hne
  have key : ∀ s t : ℝ, u s = 1 → u t = r → False := by
    intro s t hs ht
    have hm : (1 + r) / 2 ∈ Icc (u s) (u t) := by
      rw [hs, ht]
      constructor <;> linarith
    obtain ⟨x, hx⟩ := intermediate_value_univ s t hu hm
    rcases h x with h' | h' <;> rw [h'] at hx <;> linarith
  rcases h y with h1 | h1 <;> rcases h 0 with h2 | h2
  · exact hne (h1.trans h2.symm)
  · exact key y 0 h1 h2
  · exact key 0 y h2 h1
  · exact hne (h1.trans h2.symm)

lemma pl (L : ℝ) (hL : 0 < L) (K : ℂ → ℂ) (hK : DiffContOnCl ℂ K (re ⁻¹' Ioo 0 L))
    (M C : ℝ) (hM : ∀ w ∈ re ⁻¹' Ioo 0 L, ‖K w‖ ≤ M) (h0 : ∀ w : ℂ, w.re = 0 → ‖K w‖ ≤ C)
    (h1 : ∀ w : ℂ, w.re = L → ‖K w‖ ≤ C) : ∀ w ∈ re ⁻¹' Ioo 0 L, ‖K w‖ ≤ C := by
  intro w hw
  refine PhragmenLindelof.vertical_strip hK ⟨0, by rw [sub_zero]; positivity, 0, ?_⟩ h0 h1
    hw.1.le hw.2.le
  refine Asymptotics.IsBigO.of_bound M ?_
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by simpa using hM z hz)

lemma annulus_rigid (r R : ℝ) (hr : 1 < r) (hrR : r < R) (Γ : ℂ → ℂ)
    (hc : ContinuousOn Γ (closure (U R))) (hd : DifferentiableOn ℂ Γ (U R))
    (F1 : ∀ z ∈ closure (U R), 1 ≤ ‖Γ z‖ ∧ ‖Γ z‖ ≤ r)
    (F2 : ∀ z ∈ closure (U R), z ∉ U R → ‖Γ z‖ = 1 ∨ ‖Γ z‖ = r)
    (F3 : ∀ z₁ ∈ U R, ∀ z₂ ∈ U R, Γ z₁ = Γ z₂ → z₁ = z₂) : False := by
  have hR : 1 < R := hr.trans hrR
  have hL : 0 < Real.log R := Real.log_pos hR
  obtain ⟨L, hLdef⟩ : ∃ L, Real.log R = L := ⟨_, rfl⟩
  rw [hLdef] at hL
  have hexpS : ∀ w ∈ re ⁻¹' Ioo 0 L, exp w ∈ U R := fun w hw =>
    exp_mem_U hR hw.1 (hLdef ▸ hw.2)
  have hclS : closure (re ⁻¹' Ioo 0 L) = re ⁻¹' Icc 0 L := by
    rw [Complex.closure_preimage_re, closure_Ioo hL.ne]
  have hexpC : ∀ w ∈ closure (re ⁻¹' Ioo 0 L), exp w ∈ closure (U R) := fun w hw =>
    closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hexpS v hv : exp '' (re ⁻¹' Ioo 0 L) ⊆ U R)
      (image_closure_subset_closure_image continuous_exp ⟨w, hw, rfl⟩)
  have hGd : DiffContOnCl ℂ (fun w => Γ (exp w)) (re ⁻¹' Ioo 0 L) :=
    ⟨hd.comp differentiable_exp.differentiableOn hexpS,
      hc.comp continuous_exp.continuousOn hexpC⟩
  have hmemC : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ L → w ∈ closure (re ⁻¹' Ioo 0 L) := fun w h0 h1 => by
    rw [hclS]
    exact ⟨h0, h1⟩
  have hG1 : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ L → 1 ≤ ‖Γ (exp w)‖ ∧ ‖Γ (exp w)‖ ≤ r :=
    fun w h0 h1 => F1 _ (hexpC w (hmemC w h0 h1))
  have hbdry : ∀ w : ℂ, (w.re = 0 ∨ w.re = L) → ‖Γ (exp w)‖ = 1 ∨ ‖Γ (exp w)‖ = r := by
    intro w hw
    have hwc : w ∈ closure (re ⁻¹' Ioo 0 L) := by
      rcases hw with h | h
      · exact hmemC w h.ge (h.le.trans hL.le)
      · exact hmemC w (hL.le.trans h.ge) h.le
    refine F2 _ (hexpC w hwc) ?_
    intro hU
    have hn := Complex.norm_exp w
    rcases hw with h | h
    · have := hU.1
      rw [hn, h, Real.exp_zero] at this
      exact lt_irrefl _ this
    · have := hU.2
      rw [hn, h, ← hLdef, Real.exp_log (by linarith)] at this
      exact lt_irrefl _ this
  have hline : ∀ t0 : ℝ, (t0 = 0 ∨ t0 = L) → ∀ w : ℂ, w.re = t0 →
      ‖Γ (exp w)‖ = ‖Γ (exp t0)‖ := by
    intro t0 ht0 w hw
    have hre : ∀ y : ℝ, ((t0 : ℂ) + y * I).re = t0 := fun y => by simp
    have hmem : ∀ y : ℝ, ((t0 : ℂ) + y * I) ∈ closure (re ⁻¹' Ioo 0 L) := by
      intro y
      rcases ht0 with h | h
      · exact hmemC _ (by rw [hre, h]) (by rw [hre, h]; exact hL.le)
      · exact hmemC _ (by rw [hre, h]; exact hL.le) (by rw [hre, h])
    have hu : Continuous (fun y : ℝ => ‖Γ (exp ((t0 : ℂ) + y * I))‖) :=
      continuous_norm.comp (hGd.2.comp_continuous (by fun_prop) hmem)
    have hval : ∀ y : ℝ, ‖Γ (exp ((t0 : ℂ) + y * I))‖ = 1 ∨
        ‖Γ (exp ((t0 : ℂ) + y * I))‖ = r := fun y => hbdry _ (by rw [hre]; exact ht0)
    have h2 := two_val _ hu r hr hval w.im
    have hw' : (t0 : ℂ) + w.im * I = w := by
      apply Complex.ext <;> simp [hw]
    simp only [hw', Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2
  obtain ⟨a, ha⟩ : ∃ a, ‖Γ (exp ((0 : ℝ) : ℂ))‖ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ‖Γ (exp ((L : ℝ) : ℂ))‖ = b := ⟨_, rfl⟩
  have h0 : ∀ w : ℂ, w.re = 0 → ‖Γ (exp w)‖ = a := fun w hw =>
    (hline 0 (Or.inl rfl) w hw).trans ha
  have hLl : ∀ w : ℂ, w.re = L → ‖Γ (exp w)‖ = b := fun w hw =>
    (hline L (Or.inr rfl) w hw).trans hb
  have ha' : a = 1 ∨ a = r := ha ▸ hbdry _ (Or.inl (Complex.ofReal_re 0))
  have hb' : b = 1 ∨ b = r := hb ▸ hbdry _ (Or.inr (Complex.ofReal_re L))
  have hapos : 0 < a := by rcases ha' with h | h <;> rw [h] <;> linarith
  have hbpos : 0 < b := by rcases hb' with h | h <;> rw [h] <;> linarith
  obtain ⟨α, hα⟩ : ∃ α, (Real.log b - Real.log a) / L = α := ⟨_, rfl⟩
  have hαL : α * L = Real.log b - Real.log a := by
    rw [← hα]
    field_simp
  have hnorm : ∀ w : ℂ, ‖Γ (exp w) * exp (-(α * w))‖ = ‖Γ (exp w)‖ * Real.exp (-(α * w.re)) := by
    intro w
    rw [norm_mul, Complex.norm_exp]
    simp
  have hHd : DiffContOnCl ℂ (fun w => Γ (exp w) * exp (-(α * w))) (re ⁻¹' Ioo 0 L) :=
    hGd.smul (Differentiable.diffContOnCl (by fun_prop))
  have hH0 : ∀ w : ℂ, w.re = 0 → ‖Γ (exp w) * exp (-(α * w))‖ = a := by
    intro w hw
    rw [hnorm, h0 w hw, hw]
    simp
  have hH1 : ∀ w : ℂ, w.re = L → ‖Γ (exp w) * exp (-(α * w))‖ = a := by
    intro w hw
    rw [hnorm, hLl w hw, hw, hαL, neg_sub, Real.exp_sub, Real.exp_log hapos, Real.exp_log hbpos]
    field_simp
  have hexpb : ∀ w ∈ re ⁻¹' Ioo 0 L, Real.exp (-(α * w.re)) ≤ Real.exp (|α| * L) ∧
      Real.exp (α * w.re) ≤ Real.exp (|α| * L) := by
    intro w hw
    have h1 : |α * w.re| ≤ |α| * L := by
      rw [abs_mul, abs_of_pos hw.1]
      exact mul_le_mul_of_nonneg_left hw.2.le (abs_nonneg _)
    exact ⟨Real.exp_le_exp.2 ((neg_le_abs _).trans h1),
      Real.exp_le_exp.2 ((le_abs_self _).trans h1)⟩
  have hHpos : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ L → 0 < ‖Γ (exp w) * exp (-(α * w))‖ := by
    intro w h0' h1'
    rw [hnorm]
    exact mul_pos (by linarith [(hG1 w h0' h1').1]) (Real.exp_pos _)
  have hup : ∀ w ∈ re ⁻¹' Ioo 0 L, ‖Γ (exp w) * exp (-(α * w))‖ ≤ a :=
    pl L hL _ hHd (r * Real.exp (|α| * L)) a
      (fun w hw => by
        rw [hnorm]
        exact mul_le_mul (hG1 w hw.1.le hw.2.le).2 (hexpb w hw).1 (Real.exp_pos _).le
          (by linarith))
      (fun w hw => (hH0 w hw).le) (fun w hw => (hH1 w hw).le)
  have hKd : DiffContOnCl ℂ (fun w => (Γ (exp w) * exp (-(α * w)))⁻¹) (re ⁻¹' Ioo 0 L) :=
    hHd.inv (fun x hx => by
      rw [hclS] at hx
      exact norm_pos_iff.1 (hHpos x hx.1 hx.2))
  have hlow : ∀ w ∈ re ⁻¹' Ioo 0 L, ‖(Γ (exp w) * exp (-(α * w)))⁻¹‖ ≤ a⁻¹ :=
    pl L hL _ hKd (1 * Real.exp (|α| * L)) a⁻¹
      (fun w hw => by
        rw [norm_inv, hnorm, mul_inv, ← Real.exp_neg, neg_neg]
        exact mul_le_mul (inv_le_one_of_one_le₀ (hG1 w hw.1.le hw.2.le).1) (hexpb w hw).2
          (Real.exp_pos _).le zero_le_one)
      (fun w hw => by rw [norm_inv, hH0 w hw]) (fun w hw => by rw [norm_inv, hH1 w hw])
  have heq : ∀ w ∈ re ⁻¹' Ioo 0 L, ‖Γ (exp w) * exp (-(α * w))‖ = a := by
    intro w hw
    refine le_antisymm (hup w hw) ?_
    have := hlow w hw
    rw [norm_inv] at this
    exact (inv_le_inv₀ (hHpos w hw.1.le hw.2.le) hapos).1 this
  have hmemS : ∀ t : ℝ, 0 < t → t < L → ((t : ℝ) : ℂ) ∈ re ⁻¹' Ioo 0 L := fun t h1 h2 => by
    show ((t : ℝ) : ℂ).re ∈ Ioo 0 L
    rw [Complex.ofReal_re]
    exact ⟨h1, h2⟩
  have hw0 : ((L / 2 : ℝ) : ℂ) ∈ re ⁻¹' Ioo 0 L := hmemS _ (by linarith) (by linarith)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (strip_convex L).isPreconnected
    (isOpen_Ioo.preimage continuous_re) hHd.1 hw0
    (isMaxOn_iff.2 (fun w hw => by
      simp only [Function.comp_apply]
      rw [heq w hw, heq _ hw0]))
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, ∀ w ∈ re ⁻¹' Ioo 0 L, Γ (exp w) = c * exp (α * w) := by
    refine ⟨Γ (exp ((L / 2 : ℝ) : ℂ)) * exp (-(α * ((L / 2 : ℝ) : ℂ))), fun w hw => ?_⟩
    have := hconst hw
    simp only [Function.const_apply] at this
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hc0 : c ≠ 0 := by
    intro h
    have := (hG1 ((L / 2 : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith)
      (by rw [Complex.ofReal_re]; linarith)).1
    rw [hc' _ hw0, h, zero_mul, norm_zero] at this
    linarith
  have hconstcase : α = 0 → False := by
    intro h0'
    have m1 : ((L / 3 : ℝ) : ℂ) ∈ re ⁻¹' Ioo 0 L := hmemS _ (by linarith) (by linarith)
    have m2 : ((2 * L / 3 : ℝ) : ℂ) ∈ re ⁻¹' Ioo 0 L := hmemS _ (by linarith) (by linarith)
    have e := F3 _ (hexpS _ m1) _ (hexpS _ m2) (by rw [hc' _ m1, hc' _ m2, h0']; simp)
    have e' := congrArg norm e
    rw [Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re] at e'
    have := Real.exp_injective e'
    linarith
  have hre1 : (((L / 2 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * I).re = L / 2 := by simp
  have hw1 : ((L / 2 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * I ∈ re ⁻¹' Ioo 0 L := by
    show (((L / 2 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * I).re ∈ Ioo 0 L
    rw [hre1]
    constructor <;> linarith
  have e := (hc' _ hw1).symm.trans ((congrArg Γ (Complex.exp_periodic _)).trans (hc' _ hw0))
  rw [mul_add, Complex.exp_add] at e
  have e2 : exp (α * (2 * (Real.pi : ℂ) * I)) = 1 := by
    have h3 := mul_left_cancel₀ hc0 e
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h3.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
  have hαn : α = n := by
    have h4 : (α : ℂ) = n :=
      mul_right_cancel₀ (by simp [Real.pi_ne_zero] : (2 * (Real.pi : ℂ) * I) ≠ 0) hn
    exact_mod_cast h4
  have hlr : 0 < Real.log r := Real.log_pos hr
  have hlrL : Real.log r < L := hLdef ▸ Real.log_lt_log (by linarith) hrR
  have hq0 : 0 < Real.log r / L := div_pos hlr hL
  have hq1 : Real.log r / L < 1 := (div_lt_one hL).2 hlrL
  rcases ha' with ha1 | ha1 <;> rcases hb' with hb1 | hb1
  · rw [ha1, hb1, sub_self, zero_div] at hα
    exact hconstcase hα.symm
  · rw [ha1, hb1, Real.log_one, sub_zero] at hα
    rw [hα, hαn] at hq0 hq1
    have i1 : (0 : ℤ) < n := by exact_mod_cast hq0
    have i2 : n < (1 : ℤ) := by exact_mod_cast hq1
    omega
  · rw [ha1, hb1, Real.log_one, zero_sub, neg_div] at hα
    rw [← hα] at hαn
    have j0 : (n : ℝ) < 0 := by linarith
    have j1 : (-1 : ℝ) < n := by linarith
    have i1 : n < (0 : ℤ) := by exact_mod_cast j0
    have i2 : (-1 : ℤ) < n := by exact_mod_cast j1
    omega
  · rw [ha1, hb1, sub_self, zero_div] at hα
    exact hconstcase hα.symm

theorem no_iso (r R : ℝ) (hr : 1 < r) (hrR : r < R) (φ : A r ≃ₐ[ℂ] A R) : False := by
  have hR : 1 < R := hr.trans hrR
  have hform : ∀ (w : closure (U R)) (hw : ev R w (φ (zel r)) ∈ U r),
      (w : ℂ) = ev r ⟨ev R w (φ (zel r)), subset_closure hw⟩ (φ.symm (zel R)) := by
    intro w hw
    have := comp_formula φ (φ.symm (zel R)) w hw
    rw [AlgEquiv.apply_symm_apply, ev_zel] at this
    exact this
  have hbd : ∀ w : closure (U R), ev R w (φ (zel r)) ∈ U r → (w : ℂ) ∈ U R := by
    intro w hw
    rw [hform w hw]
    exact maps_open hR φ.symm ⟨_, subset_closure hw⟩ hw
  obtain ⟨Γ, hc, hd, hΓ⟩ := ext_cont (φ (zel r))
  refine annulus_rigid r R hr hrR Γ hc hd ?_ ?_ ?_
  · intro z hz
    rw [hΓ ⟨z, hz⟩]
    exact range_bound φ ⟨z, hz⟩
  · intro z hz hzU
    have hb := range_bound φ ⟨z, hz⟩
    have hn : ev R ⟨z, hz⟩ (φ (zel r)) ∉ U r := fun h => hzU (hbd ⟨z, hz⟩ h)
    rw [hΓ ⟨z, hz⟩]
    by_contra hcon
    rw [not_or] at hcon
    exact hn ⟨lt_of_le_of_ne hb.1 (Ne.symm hcon.1), lt_of_le_of_ne hb.2 hcon.2⟩
  · intro z₁ h₁ z₂ h₂ heq
    have m₁ := maps_open hr φ ⟨z₁, subset_closure h₁⟩ h₁
    have m₂ := maps_open hr φ ⟨z₂, subset_closure h₂⟩ h₂
    have e₁ := hform ⟨z₁, subset_closure h₁⟩ m₁
    have e₂ := hform ⟨z₂, subset_closure h₂⟩ m₂
    have heq' : ev R ⟨z₁, subset_closure h₁⟩ (φ (zel r)) =
        ev R ⟨z₂, subset_closure h₂⟩ (φ (zel r)) := by
      rw [← hΓ, ← hΓ]
      exact heq
    have hs : (⟨_, subset_closure m₁⟩ : closure (U r)) = ⟨_, subset_closure m₂⟩ :=
      Subtype.ext heq'
    simp only at e₁ e₂
    rw [e₁, e₂, hs]

end OMA.P_mo_395311

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395311.main) := by
  intro h
  obtain ⟨φ⟩ := h 2 3 (by norm_num) (by norm_num)
  exact OMA.P_mo_395311.no_iso 2 3 (by norm_num) (by norm_num) φ
