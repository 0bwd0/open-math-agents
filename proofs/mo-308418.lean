import OMAStatements.S_mo_308418
import Mathlib
namespace OMA.W283b

abbrev E := lp (fun _ : ℕ => ℝ) 2

noncomputable def v (k : ℕ) : E := lp.single 2 k (1 : ℝ)

theorem v_apply (k j : ℕ) : (v k : ℕ → ℝ) j = if j = k then 1 else 0 := by
  unfold v
  rw [lp.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem v_norm (k : ℕ) : ‖v k‖ = 1 := by
  unfold v
  rw [lp.norm_single (by norm_num)]
  simp

theorem v_li : LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun z : E => (z : ℕ → ℝ) i) hg
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, v_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_ite_eq] at h
  simpa [hi] using h

noncomputable def bas : Module.Basis ℕ ℝ (Submodule.span ℝ (Set.range v)) := Module.Basis.span v_li

noncomputable def A0 : Submodule.span ℝ (Set.range v) →ₗ[ℝ] E :=
  bas.constr ℝ (fun k => (k : ℝ) • v 0)

theorem v_mem (k : ℕ) : v k ∈ Submodule.span ℝ (Set.range v) :=
  Submodule.subset_span ⟨k, rfl⟩

theorem A0_v (k : ℕ) : A0 ⟨v k, v_mem k⟩ = (k : ℝ) • v 0 := by
  have : (⟨v k, v_mem k⟩ : Submodule.span ℝ (Set.range v)) = bas k := by
    apply Subtype.ext
    unfold bas
    rw [Module.Basis.span_apply]
  rw [this]
  unfold A0
  rw [Module.Basis.constr_basis]

noncomputable def AA (s : ℝ) : Submodule.span ℝ (Set.range v) →ₗ[ℝ] E :=
  A0 + s • (Submodule.span ℝ (Set.range v)).subtype

theorem AA_v (s : ℝ) (k : ℕ) : AA s ⟨v k, v_mem k⟩ = (k : ℝ) • v 0 + s • v k := by
  unfold AA
  rw [LinearMap.add_apply, A0_v]
  simp

theorem AA_unb (s : ℝ) : ¬ ∃ C : ℝ, ∀ u : Submodule.span ℝ (Set.range v),
    ‖AA s u‖ ≤ C * ‖(u : E)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C + |s|)
  have h1 := hC ⟨v k, v_mem k⟩
  rw [AA_v] at h1
  simp only [v_norm, mul_one] at h1
  have h2 : ‖(k : ℝ) • v 0‖ ≤ ‖(k : ℝ) • v 0 + s • v k‖ + ‖s • v k‖ := by
    have := norm_sub_le ((k : ℝ) • v 0 + s • v k) (s • v k)
    simpa using this
  rw [norm_smul, norm_smul, v_norm, v_norm] at h2
  simp only [Real.norm_eq_abs, mul_one, Nat.abs_cast] at h2
  linarith

end OMA.W283b

open OMA.W283b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := by
  intro H
  obtain ⟨h, hh⟩ := H ℝ E (fun _ => Submodule.span ℝ (Set.range v)) AA AA_unb 1
    (fun _ => v 1) (fun _ => Set.univ) (fun _ _ => v_mem 1) (fun _ => MeasurableSet.univ)
  have hs : ∀ s : ℝ, h s = (1 : ℝ) • v 0 + s • v 1 := by
    intro s
    rw [hh s]
    simp only [Fin.sum_univ_one, Set.indicator_univ]
    have := AA_v s 1
    simpa using this
  have hinj : Function.Injective (fun s : ℝ => h s) := by
    intro a b hab
    simp only [hs] at hab
    have := congrArg (fun z : E => (z : ℕ → ℝ) 1) hab
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, v_apply] at this
    simpa using this
  exact Set.infinite_range_of_injective hinj h.finite_range

