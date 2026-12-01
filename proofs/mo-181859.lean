import OMAStatements.S_mo_181859
import Mathlib
open OMA.S_mo_181859
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_181859.main := by
  classical
  intro X H _ _ _ e s k hin he hk T x σ hσ
  let V := EuclideanSpace ℝ (Fin T)
  let W := WithLp 2 (H × V)
  let F := WithLp.fstL 2 ℝ H V
  let S := WithLp.sndL 2 ℝ H V
  let A : H →L[ℝ] V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T => ℝ)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (fun i => σ⁻¹ • innerSL ℝ (s (x i))))
  let L := S - A.comp F
  let P := L.ker
  haveI : IsClosed (P : Set W) := L.isClosed_ker
  letI : CompleteSpace P := IsClosed.completeSpace_coe
  let lift (g : H) : P := ⟨WithLp.toLp 2 (g, A g), by change A g - A g = 0; simp⟩
  let d := e.comp (F.toLinearMap.comp P.subtype)
  have hd (f : P) : d f = e (F f.val) := rfl
  have hS (f : P) : S f.val = A (F f.val) := sub_eq_zero.mp f.property
  have hA (f : H) (i : Fin T) : (A f) i = σ⁻¹ * e f (x i) := by rw [he]; rfl
  let K : Matrix (Fin T) (Fin T) ℝ := fun i j => k (x i) (x j)
  let M := K + σ^2 • 1
  have hK : K = Matrix.gram ℝ (s ∘ x) := by ext i j; exact (hk _ _).symm.trans (he _ _)
  have hM : M.PosDef := by
    dsimp only [M]; rw [hK, add_comm]; exact (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)).add_posSemidef (Matrix.posSemidef_gram ℝ _)
  let v (b : X) := fun i : Fin T => k (x i) b
  let c (b : X) := M⁻¹.mulVec (v b)
  let q (b : X) := s b - ∑ i, c b i • s (x i)
  have hq (a b : X) : e (q b) a = k a b - ∑ i, c b i * k a (x i) := by simp [q, hk]
  have hsym (a b : X) : k a b = k b a := by rw [← hk, ← hk, he, he, real_inner_comm]
  have hc (b : X) (i : Fin T) : e (q b) (x i) = σ^2 * c b i := by
    have eqn : M.mulVec (c b) = v b := by simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
    change (K + σ^2 • 1).mulVec _ = _ at eqn
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at eqn
    have ei := congrFun eqn i
    change (∑ j, k (x i) (x j) * c b j) + σ^2 * c b i = k (x i) b at ei
    rw [hq]; simp_rw [mul_comm (c b _)]; linarith
  refine ⟨P, inferInstance, inferInstance, inferInstance, d, fun b => lift (q b), ?_, ?_, ?_, ?_, ?_⟩
  · intro f g h
    have hh := hin h
    apply Subtype.ext
    apply (WithLp.linearEquiv 2 ℝ (H × V)).injective
    apply Prod.ext
    · exact hh
    · exact (hS f).trans ((congrArg A hh).trans (hS g).symm)
  · intro f b
    rw [hd]; change _ = inner ℝ (WithLp.toLp 2 (q b, A (q b))) f.val
    rw [WithLp.prod_inner_apply]
    change _ = inner ℝ (q b) (F f.val) + inner ℝ (A (q b)) (S f.val)
    rw [hS, PiLp.inner_apply]; simp only [Real.inner_apply]
    change _ = inner ℝ (q b) (F f.val) + ∑ i, (A (q b)) i * (A (F f.val)) i
    simp_rw [hA, hc]; rw [show inner ℝ (q b) (F f.val) = e (F f.val) b - ∑ i, c b i * e (F f.val) (x i) by simp [q, inner_sub_left, sum_inner, real_inner_smul_left, he]]
    have eqs (i : Fin T) : σ⁻¹ * (σ^2 * c b i) * (σ⁻¹ * e (F f.val) (x i)) = c b i * e (F f.val) (x i) := by field_simp [hσ.ne']
    simp_rw [eqs]; ring
  · intro a b
    change e (q b) a = _
    rw [hq]; unfold post; congr 1; unfold dotProduct; apply Finset.sum_congr rfl; intro i _; rw [hsym a, mul_comm]
  · apply Set.Subset.antisymm
    · rintro _ ⟨f,rfl⟩; exact ⟨_, hd f |>.symm⟩
    · rintro _ ⟨g,rfl⟩; exact ⟨lift g,rfl⟩
  · intro f g h
    have hh : F f.val = g := hin h
    change ‖f.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖F f.val‖^2 + ‖S f.val‖^2 = _
    rw [hS, hh, ← real_inner_self_eq_norm_sq (A g), PiLp.inner_apply, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; change (A g i) * (A g i) = _; rw [hA]
    field_simp [hσ.ne']
