import OMAStatements.S_mo_168261
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

lemma w242_cover {J : Set ℝ} (hJo : IsOpen J) {K : Set ℝ}
    (hK : IsCompact K) (hKJ : K ⊆ J) {s0 : ℝ} (hs0 : s0 ∈ J) :
    ∃ a b, a ∈ J ∧ b ∈ J ∧ K ⊆ Ioo a b ∧ s0 ∈ Ioo a b := by
  set S := insert s0 K
  have hS : IsCompact S := hK.insert s0
  have hSne : S.Nonempty := ⟨s0, mem_insert _ _⟩
  have hSJ : S ⊆ J := insert_subset hs0 hKJ
  have h1 := hS.sInf_mem hSne
  have h2 := hS.sSup_mem hSne
  obtain ⟨e1, he1, hb1⟩ := Metric.isOpen_iff.1 hJo _ (hSJ h1)
  obtain ⟨e2, he2, hb2⟩ := Metric.isOpen_iff.1 hJo _ (hSJ h2)
  have ha : sInf S - e1 / 2 ∈ J := hb1 (by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hb : sSup S + e2 / 2 ∈ J := hb2 (by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : S ⊆ Ioo (sInf S - e1 / 2) (sSup S + e2 / 2) := by
    intro x hx
    have := hS.bddBelow
    have := hS.bddAbove
    constructor
    · have := csInf_le hS.bddBelow hx; linarith
    · have := le_csSup hS.bddAbove hx; linarith
  exact ⟨_, _, ha, hb, fun x hx => hsub (mem_insert_of_mem _ hx), hsub (mem_insert _ _)⟩

lemma w242_ibp {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h J) {s0 : ℝ} (hs0 : s0 ∈ J) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφJ : tsupport φ ⊆ J) :
    ∫ t, deriv φ t * (∫ r in s0..t, h r) = -∫ t, φ t * h t := by
  obtain ⟨a, b, ha, hb, hK, hs⟩ := w242_cover hJo hφc hφJ hs0
  have hab : a < b := hs.1.trans hs.2
  have hIJ : Icc a b ⊆ J := hJc.out ha hb
  have hint : IntegrableOn h (Icc a b) := hh.integrableOn_compact_subset hIJ isCompact_Icc
  have hII : IntervalIntegrable h volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hint
  have hs0u : s0 ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hs
  have hFac := hII.absolutelyContinuousOnInterval_intervalIntegral hs0u
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    ((hφ.of_le (by simp)).contDiffOn (n := 1)).absolutelyContinuousOnInterval
  have key := hFac.integral_mul_deriv_eq_deriv_mul hφac
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hK h).1.false)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hK h).2.false)
  rw [hφa, hφb, mul_zero, mul_zero, sub_zero, zero_sub] at key
  have hcongr : ∫ x in a..b, deriv (fun x => ∫ v in s0..x, h v) x * φ x =
      ∫ x in a..b, φ x * h x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hII.ae_hasDerivAt_integral] with x hx hxu
    rw [(hx (uIoc_subset_uIcc hxu) s0 hs0u).deriv, mul_comm]
  rw [hcongr] at key
  have e1 : ∫ t, deriv φ t * (∫ r in s0..t, h r) = ∫ x in a..b, (∫ v in s0..x, h v) * deriv φ x := by
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; ext t; ring
    · intro x hx
      have : x ∉ tsupport (deriv φ) := fun h' => hx (Ioo_subset_Ioc_self (hK (tsupport_deriv_subset h')))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  have e2 : ∫ t, φ t * h t = ∫ x in a..b, φ x * h x := by
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have : x ∉ tsupport φ := fun h' => hx (Ioo_subset_Ioc_self (hK h'))
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  rw [e1, e2, key]

lemma w242_int {ψ g : ℝ → ℝ} {a b : ℝ} (hψ : Continuous ψ) (hs : ∀ x ∉ Icc a b, ψ x = 0)
    (hg : IntegrableOn g (Icc a b)) : Integrable (fun x => ψ x * g x) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := Icc a b)]
  · exact hg.continuousOn_mul hψ.continuousOn isCompact_Icc
  · intro x hx
    by_contra h
    exact hx (by simp only [hs x h, zero_mul])

lemma w242_const {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g J) {s0 : ℝ} (hs0 : s0 ∈ J)
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
      ∫ t, deriv φ t * g t = 0) :
    ∃ c : ℝ, ∀ᵐ t, t ∈ J → g t = c := by
  obtain ⟨e, he, hbe⟩ := Metric.isOpen_iff.1 hJo _ hs0
  let B : ContDiffBump s0 := ⟨e / 4, e / 2, by positivity, by linarith⟩
  set ρ := B.normed volume with hρdef
  have hρs : ContDiff ℝ ∞ ρ := B.contDiff_normed
  have hρc : HasCompactSupport ρ := B.hasCompactSupport_normed
  have hρJ : tsupport ρ ⊆ J := by
    rw [B.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by simp [B]; linarith)).trans hbe
  have hρi : ∫ t, ρ t = 1 := B.integral_normed
  set c := ∫ t, ρ t * g t with hc
  refine ⟨c, ?_⟩
  have := hJo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun t => g t - c) (hg.sub (locallyIntegrableOn_const c)) ?_
  · filter_upwards [this] with t ht htJ
    exact sub_eq_zero.1 (ht htJ)
  intro ψ hψs hψc hψJ
  obtain ⟨a, b, ha, hb, hK, -⟩ := w242_cover hJo (hψc.isCompact.union hρc.isCompact)
    (union_subset hψJ hρJ) hs0
  have hab : Icc a b ⊆ J := hJc.out ha hb
  have hgi : IntegrableOn g (Icc a b) := hg.integrableOn_compact_subset hab isCompact_Icc
  have hψ0 : ∀ x ∉ Ioo a b, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hK (Or.inl h)))
  have hρ0 : ∀ x ∉ Ioo a b, ρ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hK (Or.inr h)))
  set Ψ := fun t => ψ t - (∫ u, ψ u) * ρ t with hΨ
  have hΨc : Continuous Ψ := hψs.continuous.sub (continuous_const.mul hρs.continuous)
  have hΨs : ContDiff ℝ ∞ Ψ := hψs.sub (contDiff_const.mul hρs)
  have hΨ0 : ∀ x ∉ Ioo a b, Ψ x = 0 := fun x hx => by simp [hΨ, hψ0 x hx, hρ0 x hx]
  have hψI : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
  have hρI : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport hρc
  have hΨI : ∫ t, Ψ t = 0 := by
    rw [integral_sub hψI (hρI.const_mul _), integral_const_mul, hρi, mul_one, sub_self]
  set Φ := fun t => ∫ u in a..t, Ψ u with hΦ
  have hdΦ : deriv Φ = Ψ := funext fun t => hΨc.deriv_integral Ψ a t
  have hΦd : Differentiable ℝ Φ := fun t =>
    (hΨc.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.2 ⟨hΦd, hdΦ ▸ hΨs⟩
  have hΦ0 : ∀ t ∉ Ioo a b, Φ t = 0 := by
    intro t ht
    simp only [hΦ]
    rcases le_or_gt t a with h | h
    · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro u hu
        rw [uIcc_of_ge h] at hu
        exact hΨ0 u (fun h' => by linarith [h'.1, hu.2])
    · have htb : b ≤ t := by
        by_contra h'; exact ht ⟨h, lt_of_not_ge h'⟩
      rw [intervalIntegral.integral_of_le h.le, setIntegral_eq_integral_of_forall_compl_eq_zero,
        hΨI]
      intro x hx
      exact hΨ0 x (fun h' => hx ⟨h'.1, by linarith [h'.2]⟩)
  have hΦc : HasCompactSupport Φ :=
    HasCompactSupport.intro isCompact_Icc (fun t ht => hΦ0 t (fun h => ht (Ioo_subset_Icc_self h)))
  have hΦJ : tsupport Φ ⊆ J := by
    refine (closure_minimal ?_ isClosed_Icc).trans hab
    intro t ht
    by_contra h
    exact ht (hΦ0 t (fun h' => h (Ioo_subset_Icc_self h')))
  have HΦ := H Φ hΦs hΦc hΦJ
  rw [hdΦ] at HΦ
  have hs' : ∀ x ∉ Icc a b, ψ x = 0 := fun x hx => hψ0 x (fun h => hx (Ioo_subset_Icc_self h))
  have hr' : ∀ x ∉ Icc a b, ρ x = 0 := fun x hx => hρ0 x (fun h => hx (Ioo_subset_Icc_self h))
  have i1 := w242_int hψs.continuous hs' hgi
  have i2 := w242_int hρs.continuous hr' hgi
  have : ∫ t, Ψ t * g t = (∫ t, ψ t * g t) - (∫ u, ψ u) * c := by
    simp only [hΨ, sub_mul, mul_assoc]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub i1 (hψI.mul_const c), integral_mul_const]
  linarith

lemma w242_ii {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} (hJc : J.OrdConnected)
    {f : ℝ → E} (hf : LocallyIntegrableOn f J) {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
    IntervalIntegrable f volume u v :=
  (hf.integrableOn_compact_subset (hJc.uIcc_subset hu hv) isCompact_uIcc).intervalIntegrable

lemma w242_primcont {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h J) {s0 : ℝ} (hs0 : s0 ∈ J) :
    ContinuousOn (fun t => ∫ r in s0..t, h r) J := by
  intro t ht
  obtain ⟨a, b, ha, hb, hK, hs⟩ := w242_cover hJo isCompact_singleton (singleton_subset_iff.2 ht) hs0
  have hab : a ≤ b := (hs.1.trans hs.2).le
  have hc := intervalIntegral.continuousOn_primitive_interval' (w242_ii hJc hh ha hb)
    (a := s0) (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hs)
  have hT : t ∈ Ioo a b := hK rfl
  rw [uIcc_of_le hab] at hc
  exact (hc.continuousAt (Icc_mem_nhds hT.1 hT.2)).continuousWithinAt

lemma w242_scalar {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {xi hi : ℝ → ℝ}
    (hx : LocallyIntegrableOn xi J) (hh : LocallyIntegrableOn hi J) {s0 : ℝ} (hs0 : s0 ∈ J)
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
      ∫ t, deriv φ t * xi t = -∫ t, φ t * hi t) :
    ∃ c : ℝ, ∀ᵐ t, t ∈ J → xi t = c + ∫ r in s0..t, hi r := by
  have hFc := w242_primcont hJo hJc hh hs0
  have hFl : LocallyIntegrableOn (fun t => ∫ r in s0..t, hi r) J :=
    hFc.locallyIntegrableOn hJo.measurableSet
  obtain ⟨c, hc⟩ := w242_const hJo hJc (hx.sub hFl) hs0 (by
    intro φ hφs hφc hφJ
    obtain ⟨a, b, ha, hb, hK, -⟩ := w242_cover hJo hφc hφJ hs0
    have hab : Icc a b ⊆ J := hJc.out ha hb
    have hs' : ∀ x ∉ Icc a b, deriv φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Icc_self (hK (tsupport_deriv_subset h))))
    have hd : Continuous (deriv φ) := hφs.continuous_deriv (by simp)
    have i1 := w242_int hd hs' (hx.integrableOn_compact_subset hab isCompact_Icc)
    have i2 := w242_int hd hs' (hFl.integrableOn_compact_subset hab isCompact_Icc)
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub i1 i2, H φ hφs hφc hφJ, w242_ibp hJo hJc hh hs0 hφs hφc hφJ, sub_self])
  refine ⟨c, ?_⟩
  filter_upwards [hc] with t ht htJ
  have := ht htJ
  simp only [Pi.sub_apply] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_168261.main := by
  intro n hn J hJo hJc hJne A x hx
  obtain ⟨s0, hs0⟩ := hJne
  obtain ⟨hxi, hhi, hw⟩ := hx
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have comp : ∀ {f : ℝ → Fin n → ℝ}, LocallyIntegrableOn f J → ∀ i,
      LocallyIntegrableOn (fun t => f t i) J := by
    intro f hf i t ht
    obtain ⟨U, hU, hI⟩ := hf t ht
    exact ⟨U, hU, (P i).integrable_comp hI⟩
  have hsc : ∀ i, ∃ c : ℝ, ∀ᵐ t, t ∈ J →
      x t i = c + ∫ r in s0..t, (A r).mulVec (x r) i := fun i =>
    w242_scalar hJo hJc (comp hxi i) (comp hhi i) hs0 (fun φ h1 h2 h3 => hw φ h1 h2 h3 i)
  choose c hc using hsc
  have hae : ∀ᵐ t, t ∈ J → (fun i => c i + ∫ r in s0..t, (A r).mulVec (x r) i) = x t := by
    filter_upwards [ae_all_iff.2 hc] with t ht htJ
    funext i
    exact (ht i htJ).symm
  refine ⟨fun t i => c i + ∫ r in s0..t, (A r).mulVec (x r) i, ?_, ?_, ?_⟩
  · exact continuousOn_pi.2 fun i => continuousOn_const.add (w242_primcont hJo hJc (comp hhi i) hs0)
  · exact (ae_restrict_iff' hJo.measurableSet).2 hae
  · intro s hs t ht
    set y := fun t i => c i + ∫ r in s0..t, (A r).mulVec (x r) i
    have hcong : ∀ᵐ r, r ∈ Ι s t → (A r).mulVec (y r) = (A r).mulVec (x r) := by
      filter_upwards [hae] with r hr hrI
      have := hr (hJc.uIcc_subset hs ht (uIoc_subset_uIcc hrI))
      simp only [y]
      rw [this]
    have hI : IntervalIntegrable (fun r => (A r).mulVec (y r)) volume s t := by
      refine (w242_ii hJc hhi hs ht).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hcong] with r hr hrI
      exact (hr hrI).symm
    funext i
    have e1 : (∫ r in s..t, (A r).mulVec (y r)) i = ∫ r in s..t, (A r).mulVec (x r) i := by
      have := (P i).intervalIntegral_comp_comm hI
      simp only [P, ContinuousLinearMap.proj_apply] at this
      rw [← this]
      exact intervalIntegral.integral_congr_ae (by
        filter_upwards [hcong] with r hr hrI
        rw [hr hrI])
    have e2 := intervalIntegral.integral_interval_sub_left (w242_ii hJc (comp hhi i) hs0 ht)
      (w242_ii hJc (comp hhi i) hs0 hs)
    simp only [Pi.add_apply, e1, y]
    linarith

