import OMAStatements.S_mo_407314
import Mathlib
open OMA.S_mo_407314
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_407314.main := by
  constructor
  · intro F K G E H M _ _ _ _ J _ _ _ _ _ _ _ _ I _ _ _ _ _ smooth
    have diff (g : G) : MDifferentiable I I (fun y : M => g • y) :=
      (smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
    have mulD (g h : G) (x : M) (v : TangentSpace I x) :
        push I g (h • x) (push I h x v) = push I (g*h) x v := by
      unfold push
      have he : (fun y : M => (g*h) • y) = (fun y : M => g • y) ∘ (fun y : M => h • y) := by
        funext y; exact mul_smul g h y
      rw [he, mfderiv_comp x (diff g _) (diff h _)]
      rfl
    have idD (x : M) (v : TangentSpace I x) : push I (1 : G) x v = v := by
      unfold push
      have he : (fun y : M => (1:G) • y) = id := by funext y; simp
      rw [he, mfderiv_id]
      rfl
    constructor
    · rintro ⟨p,C,hC,h⟩
      let A (x : M) (g : G) : Seminorm ℝ (TangentSpace I x) :=
        (p (g • x)).toSeminorm.comp (push I g x).toLinearMap
      have ub (x : M) : BddAbove (Set.range (A x)) := by
        let r : Seminorm ℝ (TangentSpace I x) :=
          (p x).toSeminorm.comp (C • LinearMap.id)
        refine ⟨r, ?_⟩
        rintro _ ⟨g,rfl⟩ v
        change A x g v ≤ (p x).toSeminorm (C • v)
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hC]
        exact h g x v
      let q (x : M) := sSup (Set.range (A x))
      have leq (x : M) (g : G) (v : TangentSpace I x) : A x g v ≤ q x v :=
        (le_csSup (ub x) (Set.mem_range_self g)) v
      have oneD (x : M) (v : TangentSpace I x) : A x 1 v = (p x).toSeminorm v := by
        change (p ((1:G) • x)).toSeminorm (push I 1 x v) = _
        rw [idD,one_smul]
      have move (x : M) (h g : G) (v : TangentSpace I x) :
          A (h • x) g (push I h x v) = A x (g*h) v := by
        change (p (g • h • x)).toSeminorm (push I g _ (push I h x v)) = (p ((g*h) • x)).toSeminorm (push I (g*h) x v)
        rw [mulD, mul_smul]
      have bound (x : M) (g : G) (v : TangentSpace I x) : q (g • x) (push I g x v) ≤ q x v := by
        rw [show q (g • x) = sSup (Set.range (A (g • x))) from rfl, Seminorm.sSup_apply (ub _)]
        apply ciSup_le
        rintro ⟨_, h, rfl⟩
        exact (move x g h v).le.trans (leq x (h*g) v)
      refine ⟨fun x => ⟨q x, ?_⟩, ?_⟩
      · intro v hv
        apply (p x).definite
        exact le_antisymm (by simpa [oneD,hv] using leq x 1 v) (apply_nonneg _ _)
      · intro g x v
        apply le_antisymm (bound x g v)
        have hh := bound (g • x) g⁻¹ (push I g x v)
        rw [mulD, inv_mul_cancel, idD, inv_smul_smul] at hh
        exact hh
    · rintro ⟨p,h⟩
      exact ⟨p,1,one_pos,fun g x v => by simp [h]⟩
  · rintro ⟨p,C,hC,h⟩
    have hd (a : ℝ) : HasDerivAt (fun y : ℝ => Real.exp a * y + 0) (Real.exp a) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.exp a)).add_const 0)
    have hh := h (Real.log (C+1)) 0 0 1
    rw [(hd _).hasFDerivAt.fderiv] at hh
    simp [Real.exp_log (by linarith : 0 < C+1)] at hh
    have hp : 0 < (p 0).toSeminorm 1 := lt_of_le_of_ne (apply_nonneg _ _) (fun he => one_ne_zero ((p 0).definite 1 he.symm))
    have hs : (p 0).toSeminorm (C+1) = (C+1) * (p 0).toSeminorm 1 := by
      change (p 0).toAddGroupSeminorm.toFun (C+1) = (C+1) * (p 0).toAddGroupSeminorm.toFun 1
      simpa [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < C+1)] using (p 0).toSeminorm.smul' (C+1) 1
    rw [hs, add_mul, one_mul] at hh
    linarith
