import OMAStatements.S_mo_184499
import Mathlib

open OMA.S_mo_184499

private theorem leastSpan {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : IsLeast {P : Submodule k (Module.End k V) | Stable ρ P ∧ 1 ∈ P}
      (Submodule.span k (Set.range ρ)) := by
  constructor
  · constructor
    · intro g f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h,rfl⟩ := hx
        exact Submodule.subset_span ⟨g*h, map_mul ρ g h⟩
      | zero => simp
      | add x y hx hy ih jh => simpa [mul_add] using Submodule.add_mem _ ih jh
      | smul a x hx ih => simpa [mul_smul_comm] using Submodule.smul_mem _ a ih
    · exact Submodule.subset_span ⟨1, map_one ρ⟩
  · intro P hP
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    simpa using hP.1 g 1 hP.2

private abbrev U := rootsOfUnity 4 ℂ
private noncomputable def rot : Representation ℝ U ℂ :=
  (Algebra.lmul ℝ ℂ).toRingHom.toMonoidHom.comp (Units.coeHom ℂ |>.comp (rootsOfUnity 4 ℂ).subtype)

private def iunit : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
private def quarter : U := ⟨iunit, by
  apply (mem_rootsOfUnity _ _).mpr
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change Complex.I ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
  norm_num⟩

private theorem rot_apply (g : U) (z : ℂ) : rot g z = (g.val : ℂ) * z := rfl

private theorem irrot : Irreducible rot := by
  refine ⟨inferInstance, ?_⟩
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hi : Complex.I * z ∈ W := hW quarter z hz
  apply top_unique
  intro w _
  have hm := W.add_mem (W.smul_mem (w/z).re hz) (W.smul_mem (w/z).im hi)
  convert hm using 1
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im, div_mul_cancel₀ _ hne]

theorem OMA.solution : type_of% @OMA.S_mo_184499.main := by
  constructor
  · intros; apply leastSpan
  · refine ⟨U, inferInstance, inferInstance, rot, irrot, _, (leastSpan rot).1.1, (leastSpan rot).1.2, ?_⟩
    intro h
    have hc : Complex.conjAe.toLinearMap ∈ Submodule.span ℝ (Set.range rot) := by rw [h]; trivial
    have H (f : Module.End ℝ ℂ) (hf : f ∈ Submodule.span ℝ (Set.range rot)) : f Complex.I = Complex.I * f 1 := by
      induction hf using Submodule.span_induction with
      | mem x hx => obtain ⟨g,rfl⟩ := hx; simp [rot_apply, mul_comm]
      | zero => simp
      | add x y hx hy ih jh => simp [ih, jh, mul_add]
      | smul a x hx ih => simp [ih, Complex.real_smul, mul_left_comm]
    have hh := congrArg Complex.im (H _ hc)
    norm_num at hh
