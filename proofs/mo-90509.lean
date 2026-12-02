import OMAStatements.S_mo_90509
import Mathlib

noncomputable def OMA.phi90509 (p : ℝ × ℝ) : ℝ := 1 / 2 * p.1 ^ 2 + p.2 ^ 2 + p.1 ^ 2 * p.2

noncomputable def OMA.X90509 (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 2 * p.1 * p.2, 2 * p.2 + p.1 ^ 2)

lemma OMA.grad90509 : OMA.S_mo_90509.grad OMA.phi90509 = OMA.X90509 := by
  funext p
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h : HasFDerivAt OMA.phi90509 _ p :=
    (((hf.pow 2).const_mul (1 / 2 : ℝ)).add (hs.pow 2)).add ((hf.pow 2).mul hs)
  unfold OMA.S_mo_90509.grad OMA.X90509
  rw [h.fderiv]
  ext <;> (simp; try ring)

lemma OMA.dX90509 (w : ℝ × ℝ) : fderiv ℝ OMA.X90509 0 w = (w.1, 2 * w.2) := by
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd
  have h1 := hf.add ((hf.const_mul (2 : ℝ)).mul hs)
  have h2 := (hs.const_mul (2 : ℝ)).add (hf.pow 2)
  have h : HasFDerivAt OMA.X90509 _ 0 := h1.prodMk h2
  rw [h.fderiv]
  ext <;> simp


open scoped ContDiff in
lemma OMA.cd90509 {V : Set ℝ} {f : ℝ → ℝ} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (deriv f) V ∧ ∀ x ∈ V, HasDerivAt f (deriv f x) x := by
  refine ⟨hf.deriv_of_isOpen hV (by simp), fun x hx => ?_⟩
  exact ((hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)).hasDerivAt

open scoped ContDiff in
lemma OMA.key90509 (U : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ) (hU : IsOpen U) (h0U : (0 : ℝ × ℝ) ∈ U)
    (hh : ContDiffOn ℝ ∞ h U)
    (heq : ∀ p ∈ U, (fderiv ℝ h p (OMA.X90509 p)).2 = 2 * (h p).2) :
    (fderiv ℝ h 0 (1, 0)).2 = 0 ∧ (fderiv ℝ h 0 (0, 1)).2 = 0 := by
  set e : ℝ → ℝ × ℝ := fun x => (x, 0) with he
  have hec : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
  set V := e ⁻¹' U with hVdef
  have hV : IsOpen V := hU.preimage hec.continuous
  have h0V : (0 : ℝ) ∈ V := by
    show e 0 ∈ U
    rw [show e 0 = 0 from Prod.mk_zero_zero]
    exact h0U
  have hmaps : Set.MapsTo e V U := fun x hx => hx
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
  set g : ℝ → ℝ := fun x => (h (e x)).2 with hgdef
  set α : ℝ → ℝ := fun x => (fderiv ℝ h (e x) (1, 0)).2 with hαdef
  set β : ℝ → ℝ := fun x => (fderiv ℝ h (e x) (0, 1)).2 with hβdef
  have hα : ContDiffOn ℝ ∞ α V :=
    ((hD.comp hec.contDiffOn hmaps).clm_apply contDiffOn_const).snd
  have hβ : ContDiffOn ℝ ∞ β V :=
    ((hD.comp hec.contDiffOn hmaps).clm_apply contDiffOn_const).snd
  have hgα : ∀ x ∈ V, HasDerivAt g (α x) x := by
    intro x hx
    have h1 : HasFDerivAt h (fderiv ℝ h (e x)) (e x) :=
      ((hh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have h2 : HasDerivAt e (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
    have h3 := h1.comp_hasDerivAt x h2
    exact (hasFDerivAt_snd.comp_hasDerivAt x h3)
  have hid : ∀ x ∈ V, x * α x + x ^ 2 * β x = 2 * g x := by
    intro x hx
    have := heq (e x) hx
    have hX : OMA.X90509 (e x) = x • ((1 : ℝ), (0 : ℝ)) + x ^ 2 • ((0 : ℝ), (1 : ℝ)) := by
      simp [OMA.X90509, e]
    rw [hX, map_add, map_smul, map_smul] at this
    simpa [α, β, g] using this
  obtain ⟨hα1, hα2⟩ := OMA.cd90509 hV hα
  obtain ⟨-, hα2'⟩ := OMA.cd90509 hV hα1
  obtain ⟨hβ1, hβ2⟩ := OMA.cd90509 hV hβ
  obtain ⟨-, hβ2'⟩ := OMA.cd90509 hV hβ1
  have hDD : ∀ x ∈ V, (α x - x * deriv α x) / 2 = x * β x + x ^ 2 * deriv β x / 2 := by
    intro x hx
    have d1 : HasDerivAt (fun y => g y - y * α y / 2) ((α x - x * deriv α x) / 2) x := by
      have := (hgα x hx).sub (((hasDerivAt_id x).mul (hα2 x hx)).div_const 2)
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat]
      ring
    have d2 : HasDerivAt (fun y => y ^ 2 * β y / 2) (x * β x + x ^ 2 * deriv β x / 2) x := by
      have := (((hasDerivAt_pow 2 x).mul (hβ2 x hx)).div_const 2)
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat]
      ring
    have ev : (fun y => g y - y * α y / 2) =ᶠ[nhds x] (fun y => y ^ 2 * β y / 2) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      have := hid y hy
      linarith
    exact d1.unique (d2.congr_of_eventuallyEq ev)
  have hα0 : α 0 = 0 := by
    have := hDD 0 h0V
    simp at this
    linarith
  have d3 : HasDerivAt (fun x => (α x - x * deriv α x) / 2) 0 0 := by
    have := ((hα2 0 h0V).sub ((hasDerivAt_id 0).mul (hα2' 0 h0V))).div_const 2
    refine this.congr_deriv ?_
    simp
  have d4 : HasDerivAt (fun x => x * β x + x ^ 2 * deriv β x / 2) (β 0) 0 := by
    have := ((hasDerivAt_id 0).mul (hβ2 0 h0V)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).mul (hβ2' 0 h0V)).div_const 2)
    refine this.congr_deriv ?_
    simp
  have ev2 : (fun x => (α x - x * deriv α x) / 2) =ᶠ[nhds 0]
      (fun x => x * β x + x ^ 2 * deriv β x / 2) := by
    filter_upwards [hV.mem_nhds h0V] with y hy using hDD y hy
  have hβ0 : β 0 = 0 := (d3.unique (d4.congr_of_eventuallyEq ev2)).symm
  have e0 : e 0 = 0 := by simp [e]
  refine ⟨?_, ?_⟩
  · have := hα0
    simp only [α, e0] at this
    exact this
  · have := hβ0
    simp only [β, e0] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_90509.main := by
  refine ⟨OMA.phi90509, ?_, ?_, ?_, ?_⟩
  · unfold OMA.phi90509
    fun_prop
  · have hn : {p : ℝ × ℝ | -1 / 2 < p.2} ∈ nhds (0 : ℝ × ℝ) :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (by norm_num)
    filter_upwards [hn] with p hp
    change -1 / 2 < p.2 at hp
    simp only [OMA.phi90509, Prod.fst_zero, Prod.snd_zero]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_nonneg (sq_nonneg p.1) (by linarith : (0 : ℝ) ≤ 1 / 2 + p.2)]
  · rw [OMA.grad90509]
    constructor
    · intro a b hab
      rw [OMA.dX90509, OMA.dX90509] at hab
      simp only [Prod.mk.injEq] at hab
      ext
      · exact hab.1
      · linarith [hab.2]
    · intro w
      refine ⟨(w.1, w.2 / 2), ?_⟩
      rw [OMA.dX90509]
      ext
      · rfl
      · simp only
        ring
  · intro hl
    obtain ⟨U, h, hU, h0U, hh, -, hbij, heq⟩ := hl
    rw [OMA.grad90509] at heq
    have heq' : ∀ p ∈ U, (fderiv ℝ h p (OMA.X90509 p)).2 = 2 * (h p).2 := fun p hp => by
      rw [heq p hp, OMA.dX90509]
    obtain ⟨k1, k2⟩ := OMA.key90509 U h hU h0U hh heq'
    obtain ⟨w, hw⟩ := hbij.2 ((0 : ℝ), (1 : ℝ))
    have hw2 : (fderiv ℝ h 0 w).2 = 0 := by
      have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, map_smul]
      simp [k1, k2]
    rw [hw] at hw2
    simp at hw2

