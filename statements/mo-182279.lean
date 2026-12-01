import Mathlib

/-! # Pointwise a.e. formulation of a parabolic PDE

Source: https://mathoverflow.net/questions/182279

For a separable test space, the test-dependent and simultaneous a.e.
formulations coincide. We write the bounded bilinear form in curried form.
-/
namespace OMA.S_mo_182279
open MeasureTheory Set

theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (T : ℝ) (hT : 0 < T) (u : ℝ → V)
    (ut f : ℝ → (V →L[ℝ] ℝ))
    (a : ℝ → (V →L[ℝ] (V →L[ℝ] ℝ)))
    (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (hut : MemLp ut 2 (volume.restrict (Icc 0 T)))
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))),
    ((∀ v : V, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ut t v + a t (u t) v = f t v) ↔
     (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : V,
        ut t v + a t (u t) v = f t v)) := by sorry

end OMA.S_mo_182279
