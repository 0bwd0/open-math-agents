import OMAStatements.S_mo_503899
import Mathlib

open OMA.S_mo_503899
open scoped ComplexOrder

private noncomputable def avg : A →L[ℂ] A :=
  ContinuousLinearMap.pi fun _ => (2:ℂ)⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Sites => ℂ) (false,true) + ContinuousLinearMap.proj (true,false))

private lemma avg_eq (f : A) (p : Sites) : avg f p = (2:ℂ)⁻¹ * (f (false,true) + f (true,false)) := rfl

private lemma diagNonneg (f : A) (hf : f ∈ cone) : 0 ≤ (f (false,false)).re := by
  let s : Set A := {a | 0 ≤ (a (false,false)).re}
  have hs : IsClosed s := isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply _))
  apply (closure_minimal (t := s) _ hs hf : f ∈ s)
  rintro a ⟨n,z,hz,rfl⟩
  change 0 ≤ ((∑ i, theta (z i) * z i) (false,false)).re
  simp only [Finset.sum_apply, Pi.mul_apply, theta, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i hi
  simp [Complex.star_def, Complex.mul_re]
  <;> nlinarith [sq_nonneg ((z i (false,false)).re), sq_nonneg ((z i (false,false)).im)]

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  refine ⟨avg, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M h p
    have hh := ((h (false,true)).add (h (true,false))).smul (show 0 ≤ (2:ℝ)⁻¹ by positivity)
    convert hh using 1
    ext i j
    simp [avg_eq, Algebra.smul_def]
  · funext p
    norm_num [avg_eq]
  · intro f hf
    exact ⟨fun _ => avg f (false,false), rfl⟩
  · rintro f ⟨g,rfl⟩
    funext p
    simp [theta, avg_eq, leftObs, add_comm]
  · let z := leftObs (fun b => if b then (-1:ℂ) else 1)
    have hz : theta z * z ∈ cone := by
      apply subset_closure
      refine ⟨1, fun _ => z, fun _ => ⟨_,rfl⟩, ?_⟩
      simp
    intro hp
    have h := diagNonneg _ (hp hz)
    norm_num [avg_eq, z, leftObs, theta] at h
