import OMAStatements.S_mo_406553
import Mathlib
open OMA.S_mo_406553 Complex Set Filter
open scoped Topology ComplexConjugate
private noncomputable def D (s : ℂ) : M := !![exp s, 0; 0, exp (-s)]
private theorem detD (s : ℂ) : (D s).det = 1 := by simp [D, Matrix.det_fin_two, ← exp_add]
private theorem gramD (s t : ℂ) (hst : s.re = t.re) : (D s).conjTranspose * D s = (D t).conjTranspose * D t := by
  have aux (u v : ℂ) (hu : u.re = v.re) : conj (exp u) * exp u = conj (exp v) * exp v := by
    rw [← exp_conj, ← exp_conj, ← exp_add, ← exp_add]
    congr 1
    apply Complex.ext <;> simp [hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, aux s t hst, aux (-s) (-t) (by simpa using congrArg Neg.neg hst)]
private theorem holD (f : ℂ → ℂ) (x : ℂ) (hf : DifferentiableAt ℂ f x) : HolAt (fun z => D (f z)) x := by
  refine ⟨_, Eventually.of_forall (fun y => Or.inl rfl), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [D] <;> fun_prop
private theorem sqdiff (h : X → M) (hh : ∀ x, HolAt h x) (i : Fin 2) : Differentiable ℂ (fun z : ℂ => (h (z,z) i 0)^2) := by
  intro z
  obtain ⟨F,hF,hd⟩ := hh (z,z)
  have H : (fun x : X => (h x i 0)^2) =ᶠ[𝓝 (z,z)] fun x => (F x i 0)^2 := by
    filter_upwards [hF] with y hy
    rcases hy with hy | hy <;> simp [hy]
  exact (((hd i 0).pow 2).congr_of_eventuallyEq H).comp (f := fun w : ℂ => (w,w)) z (differentiableAt_id.prodMk differentiableAt_id)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406553.main) := by
  intro claim
  let g : X → M := fun x => D (-(x.1 * conj x.2))
  let b : X → M := fun x => D (-(conj x.1 * x.2))
  have vg : Valid univ g := fun x _ => detD _
  have vb : Valid univ b := fun x _ => detD _
  obtain ⟨h,vh,rh,hh⟩ := claim univ isOpen_univ g vg ⟨g,vg,fun _ _ => rfl,fun x _ => holD _ _ (by dsimp; fun_prop)⟩ ⟨b,vb,fun x _ => gramD _ _ (by simp [mul_re]),fun x _ => holD _ _ (by dsimp; fun_prop)⟩
  have sumrule (z : ℂ) : ‖h (z,z) 0 0‖^2 + ‖h (z,z) 1 0‖^2 = Real.exp (-2 * normSq z) := by
    have H := congrArg (fun A : M => (A 0 0).re) (rh (z,z) trivial)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at H
    change (conj (h (z,z) 0 0) * h (z,z) 0 0 + conj (h (z,z) 1 0) * h (z,z) 1 0).re = (conj (exp (-(z * conj z))) * exp (-(z * conj z)) + conj 0 * 0).re at H
    simp only [Complex.conj_mul', mul_zero, add_zero, add_re, ← ofReal_pow, ofReal_re, norm_exp, neg_re, mul_conj] at H
    rw [H, sq, ← Real.exp_add]
    congr 1 <;> ring
  have const (i : Fin 2) (z : ℂ) : (h (z,z) i 0)^2 = (h (0,0) i 0)^2 := by
    apply (sqdiff h (fun x => hh x trivial) i).apply_eq_apply_of_bounded (z := z) (w := 0)
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro _ ⟨w,rfl⟩
    rw [norm_pow]
    have H := sumrule w
    have L : Real.exp (-2 * normSq w) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [normSq_nonneg w])
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖h (w,w) 0 0‖, sq_nonneg ‖h (w,w) 1 0‖]
  have H0 := congrArg norm (const 0 1)
  have H1 := congrArg norm (const 1 1)
  simp only [norm_pow] at H0 H1
  have h0 := sumrule 0
  have h1 := sumrule 1
  rw [H0,H1] at h1
  norm_num at h0 h1
  linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]
