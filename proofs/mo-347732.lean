import OMAStatements.S_mo_347732
import Mathlib

namespace OMA.S347

open scoped ContDiff

variable (𝕜 : Type) [RCLike 𝕜]

abbrev E := ZeroAtInftyContinuousMap ℕ 𝕜

theorem evle (x : E 𝕜) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF n

noncomputable def ev (n : ℕ) : E 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl } 1 (fun x => by simpa using evle 𝕜 x n)

theorem ev_apply (n : ℕ) (x : E 𝕜) : ev 𝕜 n x = x n := rfl

def mkFin (g : ℕ → 𝕜) (N : ℕ) (hg : ∀ m, N ≤ m → g m = 0) : E 𝕜 where
  toFun := g
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_atTop_of_eventually_const (i₀ := N) (fun m hm => hg m hm)

theorem mkFin_apply (g : ℕ → 𝕜) (N : ℕ) (hg : ∀ m, N ≤ m → g m = 0) (k : ℕ) :
    mkFin 𝕜 g N hg k = g k := rfl

noncomputable def δ (m : ℕ) : E 𝕜 :=
  mkFin 𝕜 (fun k => if k = m then 1 else 0) (m + 1) (by
    intro k hk
    have : k ≠ m := by omega
    simp [this])

theorem δ_apply (m k : ℕ) : δ 𝕜 m k = if k = m then 1 else 0 := rfl

theorem norm_le_one (x : E 𝕜) (h : ∀ m, ‖x m‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le zero_le_one).2 h

theorem term (z : 𝕜) : (starRingEnd 𝕜) z / (‖z‖ : 𝕜) * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : 𝕜) ≠ 0 := by
      rw [Ne, RCLike.ofReal_eq_zero, norm_eq_zero]; exact hz
    rw [div_mul_eq_mul_div, RCLike.conj_mul, div_eq_iff hn]
    ring

theorem term_norm (z : 𝕜) : ‖(starRingEnd 𝕜) z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm]
  exact div_self_le_one _

theorem sum_bound (φ : E 𝕜 →L[𝕜] 𝕜) (N : ℕ) :
    ∑ m ∈ Finset.range N, ‖φ (δ 𝕜 m)‖ ≤ ‖φ‖ := by
  set g : ℕ → 𝕜 := fun m => if m < N then
    (starRingEnd 𝕜) (φ (δ 𝕜 m)) / (‖φ (δ 𝕜 m)‖ : 𝕜) else 0 with hg
  have hg0 : ∀ m, N ≤ m → g m = 0 := by
    intro m hm; simp only [hg]; rw [if_neg (by omega)]
  set x := mkFin 𝕜 g N hg0
  have hx : x = ∑ m ∈ Finset.range N, g m • δ 𝕜 m := by
    ext k
    rw [← ev_apply 𝕜 k (∑ m ∈ Finset.range N, g m • δ 𝕜 m), map_sum]
    simp only [map_smul, ev_apply, δ_apply, smul_eq_mul, x, mkFin_apply]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hk : k < N
    · rw [if_pos (Finset.mem_range.2 hk)]
    · rw [if_neg (by simpa using hk), hg0 k (by omega)]
  have hφx : φ x = ((∑ m ∈ Finset.range N, ‖φ (δ 𝕜 m)‖ : ℝ) : 𝕜) := by
    rw [hx, map_sum, RCLike.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_smul, smul_eq_mul]
    simp only [hg]
    rw [if_pos (Finset.mem_range.1 hm), term]
  have hxn : ‖x‖ ≤ 1 := by
    apply norm_le_one
    intro m
    simp only [x, mkFin_apply, hg]
    split_ifs
    · exact term_norm 𝕜 _
    · simp
  have h1 := φ.le_opNorm x
  rw [hφx, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at h1
  calc _ ≤ ‖φ‖ * ‖x‖ := h1
    _ ≤ ‖φ‖ * 1 := by gcongr
    _ = ‖φ‖ := mul_one _

theorem summ (φ : E 𝕜 →L[𝕜] 𝕜) : Summable (fun m => φ (δ 𝕜 m)) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_bound 𝕜 φ))

noncomputable def ψ : (E 𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun φ : E 𝕜 →L[𝕜] 𝕜 => ∑' m, φ (δ 𝕜 m)
      map_add' := fun φ χ => by
        simp only [add_apply]
        exact (summ 𝕜 φ).tsum_add (summ 𝕜 χ)
      map_smul' := fun c φ => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact (summ 𝕜 φ).tsum_mul_left c } 1 (fun φ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    have hs := (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_bound 𝕜 φ))
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    exact le_of_tendsto' hs.hasSum.tendsto_sum_nat (sum_bound 𝕜 φ))

theorem ψ_apply (φ : E 𝕜 →L[𝕜] 𝕜) : ψ 𝕜 φ = ∑' m, φ (δ 𝕜 m) := rfl

theorem key : OMA.S_mo_347732.ExistsNonVectorFieldDerivation 𝕜 := by
  let A := OMA.S_mo_347732.smoothFunctions 𝕜 (E 𝕜)
  have hsm : ∀ f : A, ContDiff 𝕜 ∞ (f : E 𝕜 → 𝕜) := fun f => f.2
  have hdiff : ∀ f : A, Differentiable 𝕜 (f : E 𝕜 → 𝕜) :=
    fun f => (contDiff_infty_iff_fderiv.1 (hsm f)).1
  let Dfun : A → A := fun f => ⟨fun x => ψ 𝕜 (fderiv 𝕜 (f : E 𝕜 → 𝕜) x),
    by
      show ContDiff 𝕜 ∞ (fun x => ψ 𝕜 (fderiv 𝕜 (f : E 𝕜 → 𝕜) x))
      exact (ψ 𝕜).contDiff.comp (contDiff_infty_iff_fderiv.1 (hsm f)).2⟩
  have hD : ∀ f x, (Dfun f : E 𝕜 → 𝕜) x = ψ 𝕜 (fderiv 𝕜 (f : E 𝕜 → 𝕜) x) := fun _ _ => rfl
  let Dlin : A →ₗ[𝕜] A :=
    { toFun := Dfun
      map_add' := fun f g => by
        apply Subtype.ext; funext x
        change ψ 𝕜 (fderiv 𝕜 ((f : E 𝕜 → 𝕜) + (g : E 𝕜 → 𝕜)) x) = _
        rw [fderiv_add (hdiff f x) (hdiff g x), map_add]
        rfl
      map_smul' := fun c f => by
        apply Subtype.ext; funext x
        change ψ 𝕜 (fderiv 𝕜 (c • (f : E 𝕜 → 𝕜)) x) = _
        rw [fderiv_const_smul (hdiff f x), map_smul]
        rfl }
  refine ⟨E 𝕜, inferInstance, inferInstance, inferInstance, Derivation.mk' Dlin ?_, ?_⟩
  · intro f g
    apply Subtype.ext; funext x
    change ψ 𝕜 (fderiv 𝕜 ((f : E 𝕜 → 𝕜) * (g : E 𝕜 → 𝕜)) x) = _
    rw [fderiv_mul (hdiff f x) (hdiff g x), map_add, map_smul, map_smul]
    rfl
  · rintro ⟨H, _, hH⟩
    have h1 : ∀ n, H 0 n = 1 := by
      intro n
      let fn : A := ⟨fun x => ev 𝕜 n x, by
        show ContDiff 𝕜 ∞ (fun x => ev 𝕜 n x)
        exact (ev 𝕜 n).contDiff⟩
      have := hH fn 0
      have hfd : fderiv 𝕜 (fn : E 𝕜 → 𝕜) 0 = ev 𝕜 n := (ev 𝕜 n).fderiv
      rw [hfd, ev_apply] at this
      rw [← this]
      change ψ 𝕜 (fderiv 𝕜 (fn : E 𝕜 → 𝕜) 0) = 1
      rw [hfd, ψ_apply]
      simp only [ev_apply, δ_apply]
      simp_rw [@eq_comm ℕ n]
      simp
    have ht := (H 0).zero_at_infty'
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at ht
    have hc : Filter.Tendsto (fun n => (H 0) n) Filter.atTop (nhds (1 : 𝕜)) := by
      simp only [h1]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hc ht
    exact one_ne_zero this

end OMA.S347

theorem OMA.solution : type_of% @OMA.S_mo_347732.main :=
  ⟨OMA.S347.key ℝ, OMA.S347.key ℂ⟩
