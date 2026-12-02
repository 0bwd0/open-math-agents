import OMAStatements.S_mo_207370
import Mathlib

namespace OMA.W226A
open MeasureTheory Set

theorem mono_of (I : Set ℝ) (hI : Convex ℝ I) (f : ℝ → ℝ) (hd : DifferentiableOn ℝ f I)
    (h : ∀ x ∈ I, 0 ≤ derivWithin f I x) : MonotoneOn f I := by
  apply monotoneOn_of_deriv_nonneg hI hd.continuousOn (hd.mono interior_subset)
  intro x hx
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact h x (interior_subset hx)

theorem anti_of (I : Set ℝ) (hI : Convex ℝ I) (f : ℝ → ℝ) (hd : DifferentiableOn ℝ f I)
    (h : ∀ x ∈ I, derivWithin f I x < 0) : AntitoneOn f I := by
  apply antitoneOn_of_deriv_nonpos hI hd.continuousOn (hd.mono interior_subset)
  intro x hx
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact (h x (interior_subset hx)).le

theorem key (I : Set ℝ) (hI : Convex ℝ I) (k : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (hk : ∀ y ∈ I, DifferentiableOn ℝ (fun x => k x y) I ∧
      ∀ x ∈ I, derivWithin (fun z => k z y) I x < 0)
    (hG : Monotone G) (F : ℝ → ℝ) (hF : OMA.S_mo_207370.IsSolution I k G F) :
    ∀ x ∈ I, F x = G 0 := by
  obtain ⟨hd, hnn, hint, heq⟩ := hF
  have hmono := mono_of I hI F hd hnn
  have hanti : AntitoneOn F I := by
    intro a ha b hb hab
    rw [heq a ha, heq b hb]
    apply hG
    apply setIntegral_mono_on (hint b hb) (hint a ha) ((hI.isPreconnected).measurableSet)
    intro y hy
    exact mul_le_mul_of_nonneg_right
      (anti_of I hI (fun x => k x y) (hk y hy).1 (hk y hy).2 ha hb hab) (hnn y hy)
  have hconst : ∀ x ∈ I, ∀ z ∈ I, F x = F z := by
    intro x hx z hz
    rcases le_total x z with h | h
    · exact le_antisymm (hmono hx hz h) (hanti hx hz h)
    · exact le_antisymm (hanti hz hx h) (hmono hz hx h)
  have hder : ∀ y ∈ I, derivWithin F I y = 0 := by
    intro y hy
    rw [derivWithin_congr (f := fun _ => F y) (fun z hz => hconst z hz y hy) rfl]
    simp
  intro x hx
  rw [heq x hx]
  congr 1
  rw [setIntegral_congr_fun ((hI.isPreconnected).measurableSet)
    (g := fun _ => (0:ℝ)) (fun y hy => by simp [hder y hy])]
  simp

end OMA.W226A

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_207370.main := by
  intro I hI k G _ _ hk _ _ hG _ F₁ F₂ h1 h2 x hx
  rw [OMA.W226A.key I hI k G hk hG F₁ h1 x hx, OMA.W226A.key I hI k G hk hG F₂ h2 x hx]
