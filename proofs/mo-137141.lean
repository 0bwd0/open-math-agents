import OMAStatements.S_mo_137141
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_137141.main := by
  intro f hf _ _ _ _ _ hyy B D hB hD k _
  have hcd : ContDiff ℂ ⊤ f := hf.contDiff
  set g : ℂ × ℂ → ℂ := fun p => fderiv ℂ f p (0, 1) with hgdef
  have hg : ContDiff ℂ ⊤ g :=
    (hcd.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const
  have hgs : HasStrictFDerivAt g (fderiv ℂ g 0) 0 :=
    hg.contDiffAt.hasStrictFDerivAt (by simp)
  set L := fderiv ℂ g 0
  set c : ℂ := L (0, 1) with hc
  have hc0 : c ≠ 0 := hyy
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hlo := hasStrictFDerivAt_iff_isLittleO.1 hgs
  have hev := hlo.def (c := ‖c‖ / 2) (by positivity)
  -- shear derivative
  have hshear : ∀ p : ℂ × ℂ, OMA.S_mo_137141.dy (OMA.S_mo_137141.shear f) p
      = g (p.1, p.2 + p.1) := by
    intro p
    let A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ + ContinuousLinearMap.fst ℂ ℂ ℂ)
    have hA : OMA.S_mo_137141.shear f = f ∘ A := by
      funext q; rfl
    have hfd : DifferentiableAt ℂ f (A p) := hcd.differentiable (by simp) _
    unfold OMA.S_mo_137141.dy
    rw [hA, fderiv_comp p hfd A.differentiableAt, A.fderiv]
    simp [A, hgdef]
  obtain ⟨hBa, hB0, hBev⟩ := hB
  obtain ⟨hDa, hD0, hDev⟩ := hD
  have hBc : Tendsto B (𝓝 0) (𝓝 0) := by
    have := hBa.continuousAt.tendsto; rwa [hB0] at this
  have hDc : Tendsto D (𝓝 0) (𝓝 0) := by
    have := hDa.continuousAt.tendsto; rwa [hD0] at this
  have hpair : Tendsto (fun x : ℂ => ((x, B x), (x, D x + x))) (𝓝 0) (𝓝 ((0 : ℂ × ℂ), (0 : ℂ × ℂ))) := by
    have h1 : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) := tendsto_id
    have := (h1.prodMk_nhds hBc).prodMk_nhds (h1.prodMk_nhds (by simpa using hDc.add h1))
    exact this
  have hEq : ∀ᶠ x in 𝓝 (0 : ℂ), B x = D x + x := by
    filter_upwards [hpair.eventually hev, hBev, hDev] with x h1 h2 h3
    rw [hshear] at h3
    have h2' : g (x, B x) = 0 := h2
    have h3' : g (x, D x + x) = 0 := h3
    rw [h2', h3'] at h1
    have hsub : ((x, B x) - (x, D x + x) : ℂ × ℂ) = (B x - (D x + x)) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hsub, L.map_smul] at h1
    simp only [zero_sub, norm_smul, Prod.norm_def, norm_zero, norm_one] at h1
    by_contra hne
    have hpos : 0 < ‖B x - (D x + x)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have : ‖B x - (D x + x)‖ * ‖c‖ ≤ ‖c‖ / 2 * ‖B x - (D x + x)‖ := by
      simpa [c] using h1
    nlinarith
  have hfun : (fun x => f (x, B x)) =ᶠ[𝓝 0] (fun x => OMA.S_mo_137141.shear f (x, D x)) := by
    filter_upwards [hEq] with x hx
    simp [OMA.S_mo_137141.shear, hx]
  unfold OMA.S_mo_137141.coeff
  rw [(hfun.iteratedDeriv k).eq_of_nhds]

