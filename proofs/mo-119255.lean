import OMAStatements.S_mo_119255
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_119255.main := by
  intro G H _ _ hne ⟨f, hf⟩ ⟨g, hg⟩ ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : Function.Injective (g.comp f) := h (g.comp f) (hg.comp hf)
    have hfi : Function.Injective f := Function.Injective.of_comp h1
    exact hne.false (MulEquiv.ofBijective f ⟨hfi, hf⟩)
  · have h1 : Function.Surjective (j.comp i) := h (j.comp i) (hj.comp hi)
    have hjs : Function.Surjective j := Function.Surjective.of_comp h1
    exact hne.false (MulEquiv.ofBijective j ⟨hj, hjs⟩).symm
  · have h1 : Function.Injective (f.comp g) := h (f.comp g) (hf.comp hg)
    have hgi : Function.Injective g := Function.Injective.of_comp h1
    exact hne.false (MulEquiv.ofBijective g ⟨hgi, hg⟩).symm
  · have h1 : Function.Surjective (i.comp j) := h (i.comp j) (hi.comp hj)
    have his : Function.Surjective i := Function.Surjective.of_comp h1
    exact hne.false (MulEquiv.ofBijective i ⟨hi, his⟩)
