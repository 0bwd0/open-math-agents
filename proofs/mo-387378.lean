import OMAStatements.S_mo_387378
import Mathlib
open Submodule OMA.S_mo_387378
private theorem intertwine {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (U : Submodule ℂ E) (W : Submodule ℂ F) (p : E →ₗ[ℂ] F)
    (hp : U ≤ W.comap p) (x : E) : compressed U W p (phi U (U.mkQ x)) = phi W (W.mkQ (p x)) := by
  let y := phi U (U.mkQ x)
  change phi W (W.mkQ (p y.val)) = _
  apply congrArg (phi W)
  change (Submodule.Quotient.mk (p y.val) : F ⧸ W) = Submodule.Quotient.mk (p x)
  rw [Submodule.Quotient.eq W, ← map_sub]
  apply hp
  apply (Submodule.Quotient.eq U).mp
  have he := (phi U).symm_apply_apply (U.mkQ x)
  change (U.quotientEquivOfIsCompl Uᗮ U.isCompl_orthogonal).symm y = _ at he
  rw [Submodule.quotientEquivOfIsCompl_symm_apply] at he
  exact he

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro E F G _ _ _ _ _ _ _ _ _ U W T p q hqp hp hq
  dsimp only
  let a := compressed U W p
  let b := compressed W T q
  have ba (x) : b (a x) = 0 := by
    change b (phi W (W.mkQ (p x.val))) = 0
    rw [show b = compressed W T q from rfl, intertwine W T q hq]
    have hh := LinearMap.congr_fun hqp x.val
    change q (p x.val) = 0 at hh
    simp [hh]
  have harm (h : Wᗮ) : a (LinearMap.adjoint a h) + LinearMap.adjoint b (b h) = 0 ↔ b h = 0 ∧ LinearMap.adjoint a h = 0 := by
    constructor
    · intro hh
      have he := congrArg (fun t => inner ℂ h t) hh
      simp only [inner_add_right, inner_zero_right, ← LinearMap.adjoint_inner_left a, LinearMap.adjoint_inner_right b, inner_self_eq_norm_sq_to_K] at he
      have hc : ((‖LinearMap.adjoint a h‖ ^ 2 + ‖b h‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa using he
      have hr : ‖LinearMap.adjoint a h‖ ^ 2 + ‖b h‖ ^ 2 = 0 := Complex.ofReal_injective hc
      constructor <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg ‖b h‖, sq_nonneg ‖LinearMap.adjoint a h‖]
    · rintro ⟨hb, ha⟩
      simp [hb, ha]
  refine ⟨intertwine U W p hp, intertwine W T q hq, LinearMap.ext ba, ?_, harm⟩
  intro z hz
  change b z = 0 at hz
  let R := LinearMap.range a
  let r := R.starProjection z
  have hr : r ∈ R := (R.orthogonalProjectionOnto z).property
  have ho : z - r ∈ Rᗮ := R.sub_starProjection_mem_orthogonal z
  have adj (v : Wᗮ) : LinearMap.adjoint a v = 0 ↔ v ∈ Rᗮ := by
    constructor
    · intro e t ht
      obtain ⟨x, rfl⟩ := ht
      rw [← LinearMap.adjoint_inner_right, e, inner_zero_right]
    · intro hv
      have he : inner ℂ (LinearMap.adjoint a v) (LinearMap.adjoint a v) = 0 := by
        rw [LinearMap.adjoint_inner_right]
        exact hv _ ⟨_, rfl⟩
      exact inner_self_eq_zero.mp he
  change ∃ x, a x = r at hr
  obtain ⟨u, hu⟩ := hr
  have br : b r = 0 := hu ▸ ba u
  refine ⟨z - r, ⟨(harm _).mpr ⟨by simp [map_sub, hz, br], (adj _).mpr ho⟩, ?_⟩, ?_⟩
  · simpa using (show ∃ x, a x = r from ⟨u, hu⟩)
  · rintro y ⟨hy, hzy⟩
    have hy' := (adj y).mp ((harm y).mp hy).2
    have hv : y - (z - r) ∈ Rᗮ := Rᗮ.sub_mem hy' ho
    have hw : y - (z - r) ∈ R := by
      convert R.sub_mem (show r ∈ R from ⟨u, hu⟩) hzy using 1 <;> abel
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp R.isCompl_orthogonal.disjoint) _ hw hv)
