import OMAStatements.S_mo_301291
import Mathlib
open OMA.S_mo_301291
open Set

theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro k
  let U : Set (A k) := ({0}ᶜ : Set ℂ) ×ˢ univ
  let f : A k → A k := fun x => (x.1⁻¹, x.2)
  have ho : IsOpen U := isClosed_singleton.isOpen_compl.prod isOpen_univ
  have hd : Dense U := (dense_compl_singleton (0 : ℂ)).prod dense_univ
  have hm : MapsTo f U U := fun x hx => ⟨inv_ne_zero (by exact hx.1), trivial⟩
  have hi : LeftInvOn f f U := fun x _ => by simp [f]
  have hf : DifferentiableOn ℂ f U := fun x hx => ((differentiableAt_fst.inv (by exact hx.1)).prodMk differentiableAt_snd).differentiableWithinAt
  refine ⟨U,U,f,f,ho,hd,ho,hd,⟨hm,hm,hi,hi,hf,hf⟩,?_⟩
  rintro ⟨F,G,hB,he⟩
  have hc : Continuous F := (differentiableOn_univ.mp hB.2.2.2.2.1).continuous
  have eq : EqOn (fun x : A k => x.1 * (F x).1) (fun _ => (1:ℂ)) U := by
    intro x hx
    change x.1 * (F x).1 = 1
    rw [he hx]
    exact mul_inv_cancel₀ hx.1
  have hall := eq.closure (continuous_fst.mul (continuous_fst.comp hc)) continuous_const
  have hz := hall (x := (0 : A k)) (by rw [hd.closure_eq]; trivial)
  simp at hz
