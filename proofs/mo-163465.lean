import OMAStatements.S_mo_163465

open MeasureTheory Set OMA.S_mo_163465

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hpos hx hx2 hm t ht
  have squareInt (c : ℝ) : Integrable (fun x : ℝ => (x-c)^2) P := by
    have expand : (fun x : ℝ => (x-c)^2) = fun x => x^2 - 2*c*x + c^2 := by
      funext x
      ring
    rw [expand]
    exact (hx2.sub (hx.const_mul (2*c))).add (integrable_const (c^2))
  have bound (s : Set ℝ) (hs : MeasurableSet s) (c D : ℝ)
      (h : ∀ x ∈ s, D*x ≤ t*(x-c)^2) :
      D * (∫ x in s, x ∂P) ≤ t * secondAbout P c := by
    have mono := setIntegral_mono_on (hx.const_mul D).integrableOn
      ((squareInt c).const_mul t).integrableOn hs h
    have full : ∫ x in s, t*(x-c)^2 ∂P ≤ ∫ x, t*(x-c)^2 ∂P :=
      setIntegral_le_integral ((squareInt c).const_mul t)
        (ae_of_all _ fun x => mul_nonneg ht (sq_nonneg _))
    rw [secondAbout, ← integral_const_mul D (fun x : ℝ => x),
      ← integral_const_mul t (fun x : ℝ => (x-c)^2)]
    exact mono.trans full
  unfold tailShare
  refine ⟨⟨div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hpos)) hm.le,
    (div_le_one hm).mpr (setIntegral_le_integral hx hpos)⟩, ?_, ?_⟩
  · intro a ha hat
    have dpos : 0 < (t-a)^2 := by positivity
    have h := bound (Ici t) measurableSet_Ici a ((t-a)^2) (by
      intro x hx'
      change t ≤ x at hx'
      have prod := mul_le_mul hat.le (hat.le.trans hx') ha ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr prod)])
    apply (div_le_div_iff₀ hm (mul_pos dpos hm)).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hm.le
  · intro b htb
    have dpos : 0 < (b-t)^2 := by positivity
    have h := bound (Ici t)ᶜ measurableSet_Ici.compl b ((b-t)^2) (by
      intro x hx'
      have hxt : x ≤ t := le_of_lt (lt_of_not_ge hx')
      have prod := (mul_le_mul_of_nonneg_left hxt ht).trans (mul_le_mul htb.le htb.le ht (ht.trans htb.le))
      nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (sub_nonneg.mpr prod)])
    have partition := integral_add_compl (s := Ici t) measurableSet_Ici hx
    change (∫ x in Ici t, x ∂P) + (∫ x in (Ici t)ᶜ, x ∂P) = mean P at partition
    rw [sub_le_iff_le_add, ← div_div, ← add_div, le_div_iff₀ hm, ← partition]
    rw [one_mul, add_le_add_iff_left]
    exact (le_div_iff₀ dpos).mpr (by simpa [mul_comm] using h)
