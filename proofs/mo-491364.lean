import OMAStatements.S_mo_491364
import Mathlib

open OMA.S_mo_491364

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491364.main) := by
  intro hmain
  let S : (ℂ → ℂ) → (ℂ → ℂ) := fun f z => (deriv f z) ^ 2 - 1
  have hS_anal : ∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → AnalyticOnNhd ℂ f U →
      (∀ z ∈ U, deriv f z ≠ 0) → AnalyticOnNhd ℂ (S f) U := by
    intro f U _ hf _
    exact (hf.deriv.pow 2).sub analyticOnNhd_const
  have hS_cocycle : ∀ (f l : ℂ → ℂ) (U V : Set ℂ),
      IsOpen U → IsOpen V →
      AnalyticOnNhd ℂ f V → (∀ z ∈ V, deriv f z ≠ 0) →
      AnalyticOnNhd ℂ l U → (∀ z ∈ U, deriv l z ≠ 0) →
      Set.MapsTo l U V →
      ∀ z ∈ U, S (f ∘ l) z = (deriv l z) ^ 2 * S f (l z) + S l z := by
    intro f l U V _ _ hf _ hl _ hmap z hz
    have hcomp : deriv (f ∘ l) z = deriv f (l z) * deriv l z :=
      deriv_comp z (hf (l z) (hmap hz)).differentiableAt (hl z hz).differentiableAt
    simp only [S, hcomp]
    ring
  obtain ⟨c, hc⟩ := hmain S hS_anal hS_cocycle
  let f : ℂ → ℂ := fun z => 2 * z
  have hf_anal : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_const.mul analyticOnNhd_id
  have hf_deriv : ∀ z : ℂ, deriv f z = 2 := by
    intro z
    exact ((hasDerivAt_id' z).const_mul (2 : ℂ)).deriv.trans (mul_one 2)
  have hf_ne : ∀ z ∈ (Set.univ : Set ℂ), deriv f z ≠ 0 := by
    intro z _
    rw [hf_deriv z]
    norm_num
  have h_eq := hc f Set.univ isOpen_univ hf_anal hf_ne 0 (Set.mem_univ 0)
  have h_schw : schwarzian f 0 = 0 := by
    have h1 : deriv f = fun _ => 2 := funext hf_deriv
    simp [schwarzian, h1]
  have h_Sf : S f 0 = 3 := by
    simp only [S, hf_deriv]
    norm_num
  rw [h_Sf, h_schw, mul_zero] at h_eq
  norm_num at h_eq
