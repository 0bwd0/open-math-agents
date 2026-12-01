import OMAStatements.S_mo_253989
import Mathlib

open OMA.S_mo_253989 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_253989.main := by
  intro 𝕜 _ X _ _ _ D A U hU b hb x₀ hx₀ hinj R hRD hRinv
  set Db : X →L[𝕜] X := fderiv 𝕜 b (x₀ : X)
  set y₀ : X := A x₀ + Db (x₀ : X)
  have hRy₀_sub : (⟨R y₀, hRD y₀⟩ : D) = x₀ := by
    apply hinj
    simpa [Db, y₀] using hRinv y₀
  have hRy₀ : R y₀ = (x₀ : X) := congrArg Subtype.val hRy₀_sub
  set F : X → X := fun y => y - Db (R y) + b (R y)
  have hF_eq : ∀ y : X, A ⟨R y, hRD y⟩ + b (R y) = F y := by
    intro y
    have h1 : A ⟨R y, hRD y⟩ = y - Db (R y) := eq_sub_of_add_eq (hRinv y)
    simp [F, h1]
  have hFy₀ : F y₀ = A x₀ + b (x₀ : X) := by
    rw [← hF_eq y₀, hRy₀_sub, hRy₀]
  have hb_an : AnalyticAt 𝕜 b (x₀ : X) := hb (x₀ : X) hx₀
  have hF_an : AnalyticAt 𝕜 F y₀ := by
    have h1 : AnalyticAt 𝕜 (fun y : X => y) y₀ := analyticAt_id
    have h2 : AnalyticAt 𝕜 (fun y : X => Db (R y)) y₀ := (Db.comp R).analyticAt y₀
    have h3 : AnalyticAt 𝕜 (fun y : X => b (R y)) y₀ := by
      have : AnalyticAt 𝕜 b (R y₀) := by rwa [hRy₀]
      exact this.comp (R.analyticAt y₀)
    exact (h1.sub h2).add h3
  have hF_cd : ContDiffAt 𝕜 (⊤ : WithTop ℕ∞) F y₀ := hF_an.contDiffAt
  have hF_deriv : HasFDerivAt F ((ContinuousLinearEquiv.refl 𝕜 X : X ≃L[𝕜] X) : X →L[𝕜] X) y₀ := by
    have h1 : HasFDerivAt (fun y : X => y) (ContinuousLinearMap.id 𝕜 X) y₀ := hasFDerivAt_id y₀
    have h2 : HasFDerivAt (fun y : X => Db (R y)) (Db.comp R) y₀ := (Db.comp R).hasFDerivAt
    have h3 : HasFDerivAt (fun y : X => b (R y)) (Db.comp R) y₀ := by
      have hbd : HasFDerivAt b Db (R y₀) := by
        rw [hRy₀]
        exact hb_an.differentiableAt.hasFDerivAt
      exact hbd.comp y₀ R.hasFDerivAt
    have h4 : HasFDerivAt F (ContinuousLinearMap.id 𝕜 X - Db.comp R + Db.comp R) y₀ :=
      (h1.sub h2).add h3
    have h5 : ContinuousLinearMap.id 𝕜 X - Db.comp R + Db.comp R =
        ((ContinuousLinearEquiv.refl 𝕜 X : X ≃L[𝕜] X) : X →L[𝕜] X) := by
      ext v
      simp
    rwa [h5] at h4
  have hω : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  set G : X → X := hF_cd.localInverse (f := F) (f' := ContinuousLinearEquiv.refl 𝕜 X) hF_deriv hω
  have hG_cd : ContDiffAt 𝕜 (⊤ : WithTop ℕ∞) G (F y₀) :=
    hF_cd.to_localInverse (f := F) (f' := ContinuousLinearEquiv.refl 𝕜 X) hF_deriv hω
  have hG_an : AnalyticAt 𝕜 G (F y₀) := hG_cd.analyticAt
  have hG_y₀ : G (F y₀) = y₀ :=
    hF_cd.localInverse_apply_image (f := F) (f' := ContinuousLinearEquiv.refl 𝕜 X) hF_deriv hω
  have hF_strict : HasStrictFDerivAt F ((ContinuousLinearEquiv.refl 𝕜 X : X ≃L[𝕜] X) : X →L[𝕜] X) y₀ :=
    hF_cd.hasStrictFDerivAt' hF_deriv (by simp)
  have hG_ev_an : ∀ᶠ z in 𝓝 (F y₀), AnalyticAt 𝕜 G z := hG_an.eventually_analyticAt
  have hG_ev_inv : ∀ᶠ z in 𝓝 (F y₀), F (G z) = z := hF_strict.eventually_right_inverse
  have hG_ev_U : ∀ᶠ z in 𝓝 (F y₀), R (G z) ∈ U := by
    have hcont : ContinuousAt (fun z => R (G z)) (F y₀) :=
      R.continuous.continuousAt.comp hG_an.continuousAt
    have hmem : R (G (F y₀)) ∈ U := by rwa [hG_y₀, hRy₀]
    exact hcont.preimage_mem_nhds (hU.mem_nhds hmem)
  have hev : ∀ᶠ z in 𝓝 (F y₀), AnalyticAt 𝕜 G z ∧ F (G z) = z ∧ R (G z) ∈ U :=
    hG_ev_an.and (hG_ev_inv.and hG_ev_U)
  rcases eventually_nhds_iff.mp hev with ⟨V, hV_prop, hV_open, hV_mem⟩
  refine ⟨V, fun z => R (G z), hV_open, ?_, ?_, fun z _ => hRD (G z), ?_, ?_, ?_⟩
  · rwa [← hFy₀]
  · intro z hz
    exact (R.analyticAt (G z)).comp (hV_prop z hz).1
  · intro z hz
    exact (hV_prop z hz).2.2
  · intro z hz
    rw [hF_eq (G z)]
    exact (hV_prop z hz).2.1
  · dsimp only
    rw [← hFy₀, hG_y₀, hRy₀]
