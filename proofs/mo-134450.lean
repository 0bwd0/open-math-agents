import OMAStatements.S_mo_134450
import Mathlib

namespace OMA.P134450

open Set Filter Topology

noncomputable def ang (t : ℝ) : ℝ := Real.pi * (2 * t - 1)

noncomputable def crv (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2 + Real.cos (ang t) / 4, 1 / 2 + Real.sin (ang t) / 4]

lemma crv_apply0 (t : ℝ) : crv t 0 = 1 / 2 + Real.cos (ang t) / 4 := rfl
lemma crv_apply1 (t : ℝ) : crv t 1 = 1 / 2 + Real.sin (ang t) / 4 := rfl

lemma crv_cont : Continuous crv := by
  unfold crv ang
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma crv_dist (s t : ℝ) : dist (crv s) (crv t) ≤ 2 * dist s t := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, crv_apply0, crv_apply0, crv_apply1, crv_apply1,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ang s - ang t)
  rw [Real.cos_sub] at h1
  have h2 := Real.sin_sq_add_cos_sq (ang s)
  have h3 := Real.sin_sq_add_cos_sq (ang t)
  have h4 : ang s - ang t = Real.pi * 2 * (s - t) := by unfold ang; ring
  rw [h4] at h1
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  rw [mul_pow, sq_abs]
  have : Real.pi ^ 2 ≤ 16 := by nlinarith
  nlinarith [sq_nonneg (s - t)]

lemma crv_lip : LipschitzWith 2 crv :=
  LipschitzWith.of_dist_le_mul fun s t => by simpa using crv_dist s t

lemma arg_crv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Complex.arg (((crv t 0 - 1 / 2 : ℝ) : ℂ) + ((crv t 1 - 1 / 2 : ℝ) : ℂ) * Complex.I)
      = ang t := by
  have he : (((crv t 0 - 1 / 2 : ℝ) : ℂ) + ((crv t 1 - 1 / 2 : ℝ) : ℂ) * Complex.I) =
      ((1 / 4 : ℝ) : ℂ) * (Complex.cos (ang t) + Complex.sin (ang t) * Complex.I) := by
    rw [crv_apply0, crv_apply1]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> ring
  rw [he, Complex.arg_real_mul _ (by norm_num), Complex.arg_cos_add_sin_mul_I]
  obtain ⟨h0, h1⟩ := ht
  have hp := Real.pi_pos
  unfold ang
  constructor <;> nlinarith

noncomputable def L (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.arg (((p 0 - 1 / 2 : ℝ) : ℂ) + ((p 1 - 1 / 2 : ℝ) : ℂ) * Complex.I) / Real.pi + 1) / 2

lemma L_crv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : L (crv t) = t := by
  unfold L; rw [arg_crv t ht]; unfold ang; field_simp; ring

noncomputable def pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t)

lemma pt_mem (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : pt t ∈ S_mo_134450.cube 1 := fun _ => ht

noncomputable def A : Set (EuclideanSpace ℝ (Fin 2)) :=
  range (fun x : S_mo_134450.cube 1 => crv (x.1 0))

lemma pt_eq (x : S_mo_134450.cube 1) : pt (x.1 0) = x.1 := by
  ext i; fin_cases i; rfl

lemma L_mem (a : A) : L a.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, x, rfl⟩ := a
  rw [L_crv _ (x.2 0)]; exact x.2 0

lemma L_contOn : ContinuousOn L A := by
  intro p hp
  obtain ⟨x, rfl⟩ := hp
  apply ContinuousAt.continuousWithinAt
  unfold L
  have hsl : (((crv (x.1 0) 0 - 1 / 2 : ℝ) : ℂ) + ((crv (x.1 0) 1 - 1 / 2 : ℝ) : ℂ) * Complex.I)
      ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, arg_crv _ (x.2 0)]
    obtain ⟨h0, h1⟩ := x.2 0
    have hp := Real.pi_pos
    constructor
    · unfold ang; intro h; nlinarith
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [crv_apply0, crv_apply1] at h1 h2
      rw [Complex.cos_ofReal_re] at h1
      rw [Complex.sin_ofReal_re] at h2
      nlinarith [Real.sin_sq_add_cos_sq (ang (x.1 0))]
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) =>
      (((p 0 - 1 / 2 : ℝ) : ℂ) + ((p 1 - 1 / 2 : ℝ) : ℂ) * Complex.I) := by fun_prop
  have := ContinuousAt.comp (g := Complex.arg) (x := crv (x.1 0)) (Complex.continuousAt_arg hsl)
    hc.continuousAt
  exact ((this.div_const _).add continuousAt_const).div_const _


lemma A_sub : A ⊆ S_mo_134450.cube 2 := by
  rintro _ ⟨x, rfl⟩ i
  have hc := Real.cos_le_one (ang (x.1 0))
  have hc' := Real.neg_one_le_cos (ang (x.1 0))
  have hs := Real.sin_le_one (ang (x.1 0))
  have hs' := Real.neg_one_le_sin (ang (x.1 0))
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; rw [crv_apply0]; constructor <;> linarith
  · simp only [Fin.mk_one, Fin.isValue]; rw [crv_apply1]; constructor <;> linarith

noncomputable def F : S_mo_134450.cube 1 ≃ₜ A where
  toFun x := ⟨crv (x.1 0), x, rfl⟩
  invFun a := ⟨pt (L a.1), pt_mem _ (L_mem a)⟩
  left_inv x := by
    apply Subtype.ext
    show pt (L (crv (x.1 0))) = x.1
    rw [L_crv _ (x.2 0), pt_eq]
  right_inv a := by
    obtain ⟨_, x, rfl⟩ := a
    apply Subtype.ext
    show crv ((pt (L (crv (x.1 0)))) 0) = crv (x.1 0)
    rw [L_crv _ (x.2 0)]; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact crv_cont.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => L_contOn.domRestrict)

lemma F_apply (x : S_mo_134450.cube 1) : (F x : EuclideanSpace ℝ (Fin 2)) = crv (x.1 0) := rfl

lemma bounded : S_mo_134450.BoundedSlices F := by
  refine ⟨3, by norm_num, fun i x => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hfun : (fun t : Ioo (0 : ℝ) 1 =>
      (F (S_mo_134450.replaceCoordinate x 0 t) : EuclideanSpace ℝ (Fin 2))) =
      crv ∘ Subtype.val := by
    funext t
    rw [F_apply]
    simp [S_mo_134450.replaceCoordinate]
  rw [hfun]
  have h1 : eVariationOn (crv ∘ (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) univ ≤
      (2 : NNReal) * eVariationOn (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) univ :=
    crv_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
  have h2 : eVariationOn (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) univ ≤ eVariationOn id (Icc (0 : ℝ) 1) :=
    eVariationOn.comp_le_of_monotoneOn id Subtype.val (fun a _ b _ h => h)
      (fun a _ => Ioo_subset_Icc_self a.2)
  have h3 : eVariationOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 - 0) := by
    have := (MonotoneOn.eVariationOn_eq (f := (id : ℝ → ℝ)) (s := Icc (0 : ℝ) 1) (a := 0) (b := 1)
      (monotone_id.monotoneOn _) (by simp) (by simp)).le
    simp at this ⊢
  calc _ ≤ (2 : NNReal) * eVariationOn (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) univ := h1
    _ ≤ (2 : NNReal) * ENNReal.ofReal (1 - 0) := by gcongr; exact h2.trans h3
    _ < ENNReal.ofReal 3 := by
      rw [show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
      rw [show (3 : ℝ) = ((3 : NNReal) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      exact_mod_cast (by norm_num : (2 : NNReal) < 3)

end OMA.P134450

open Set Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134450.main) := by
  intro h
  obtain ⟨G, -, hGs⟩ := h 1 2 OMA.P134450.A (by norm_num) OMA.P134450.A_sub
    ⟨OMA.P134450.F, OMA.P134450.bounded⟩
  have : Inhabited (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let P : Ioo (0 : ℝ) 1 → OMA.S_mo_134450.cube 1 := fun t =>
    ⟨OMA.P134450.pt t.1, OMA.P134450.pt_mem _ t.2⟩
  have hPc : Continuous P := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val)) _
  let g : Ioo (0 : ℝ) 1 → ℝ := fun t => (G.symm (OMA.P134450.F (P t))).1 0
  have hgc : Continuous g := (PiLp.continuous_apply 2 _ 0).comp
    (continuous_subtype_val.comp (G.symm.continuous.comp (OMA.P134450.F.continuous.comp hPc)))
  have hgi : Function.Injective g := by
    intro s t hst
    have h1 : G.symm (OMA.P134450.F (P s)) = G.symm (OMA.P134450.F (P t)) := by
      apply Subtype.ext; ext i; obtain rfl : i = 0 := Subsingleton.elim _ _; exact hst
    have h2 := OMA.P134450.F.injective (G.symm.injective h1)
    have h3 := congrArg (fun x : OMA.S_mo_134450.cube 1 => x.1 0) h2
    exact Subtype.ext h3
  have hgd : ∀ s t : Ioo (0 : ℝ) 1, |g s - g t| ≤
      dist (G.symm (OMA.P134450.F (P s))) (G.symm (OMA.P134450.F (P t))) := by
    intro s t
    rw [Subtype.dist_eq, ← Real.dist_eq]
    exact PiLp.dist_apply_le _ _ 0
  have hFd : ∀ s t : Ioo (0 : ℝ) 1, dist (OMA.P134450.F (P s)) (OMA.P134450.F (P t)) =
      dist (OMA.P134450.crv s.1) (OMA.P134450.crv t.1) := by
    intro s t; rw [Subtype.dist_eq]; rfl
  let a : Ioo (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : Ioo (0 : ℝ) 1 := ⟨2 / 3, by norm_num, by norm_num⟩
  have hab : a < b := by show (1 / 3 : ℝ) < 2 / 3; norm_num
  have hδ : 0 < |g b - g a| := by
    rw [abs_pos, sub_ne_zero]; intro he; exact (ne_of_lt hab) (hgi he).symm
  have hsep : ∀ (s s' : Ioo (0 : ℝ) 1), s < a → b < s' → |g b - g a| ≤ |g s - g s'| := by
    intro s s' hs hs'
    rcases Continuous.strictMono_of_inj hgc hgi with hm | hm
    · have e1 := hm hs; have e2 := hm hab; have e3 := hm hs'
      rw [abs_of_pos (by linarith : 0 < g b - g a), abs_of_neg (by linarith : g s - g s' < 0)]
      linarith
    · have e1 := hm hs; have e2 := hm hab; have e3 := hm hs'
      rw [abs_of_neg (by linarith : g b - g a < 0), abs_of_pos (by linarith : 0 < g s - g s')]
      linarith
  obtain ⟨ε, hε, hU⟩ := Metric.uniformContinuous_iff.mp hGs _ hδ
  have h01 : OMA.P134450.crv 0 = OMA.P134450.crv 1 := by
    simp [OMA.P134450.crv, OMA.P134450.ang]
    norm_num
  have hfc : Continuous fun s : ℝ => dist (OMA.P134450.crv s) (OMA.P134450.crv (1 - s)) :=
    (OMA.P134450.crv_cont.dist (OMA.P134450.crv_cont.comp (by fun_prop)))
  have hT : Tendsto (fun s : ℝ => dist (OMA.P134450.crv s) (OMA.P134450.crv (1 - s)))
      (𝓝[>] 0) (𝓝 0) := by
    have := hfc.continuousAt (x := 0)
    rw [ContinuousAt] at this
    simp only [sub_zero, h01, dist_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      dist (OMA.P134450.crv s) (OMA.P134450.crv (1 - s)) < ε ∧ s < 1 / 3 ∧ 0 < s :=
    (hT.eventually (gt_mem_nhds hε)).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
        self_mem_nhdsWithin)
  obtain ⟨s, hs1, hs2, hs3⟩ := hev.exists
  let S : Ioo (0 : ℝ) 1 := ⟨s, hs3, by linarith⟩
  let S' : Ioo (0 : ℝ) 1 := ⟨1 - s, by linarith, by linarith⟩
  have k1 := hU (a := OMA.P134450.F (P S)) (b := OMA.P134450.F (P S'))
    (by rw [hFd]; exact hs1)
  have k2 := hgd S S'
  have k3 := hsep S S' (show s < 1 / 3 from hs2) (show (2 / 3 : ℝ) < 1 - s by linarith)
  linarith
