import OMAStatements.S_mo_272537
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_272537.main := by
  intro C inst preadd bip kernels cokernels h
  constructor
  · intro A B D e g _
    have : HasEqualizers C := Preadditive.hasEqualizers_of_hasKernels
    have : HasFiniteLimits C := hasFiniteLimits_of_hasEqualizers_and_finite_products
    infer_instance
  · intro A B f
    have : Mono (Abelian.coimageImageComparison f) := (h f).1
    refine ⟨Abelian.coimage f, Abelian.coimage.π f, Abelian.coimageImageComparison f ≫ Abelian.image.ι f, ?_, inferInstance, Abelian.coimage_image_factorisation f⟩
    change IsRegularEpi (cokernel.π (kernel.ι f))
    infer_instance
