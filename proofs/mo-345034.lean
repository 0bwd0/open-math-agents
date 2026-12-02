import OMAStatements.S_mo_345034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot_of_injective (algebraMap ℚ ℝ).injective)
  have hs : Function.Surjective g := by
    intro q
    refine ⟨algebraMap ℚ ℝ q, ?_⟩
    have := LinearMap.congr_fun hg q
    simpa using this
  let e := QuotientAddGroup.quotientKerEquivOfSurjective g.toAddMonoidHom hs
  refine ⟨g.toAddMonoidHom.ker, ?_, ?_⟩
  · exact e.toEquiv.countable_iff.mpr inferInstance
  · exact e.toEquiv.infinite_iff.mpr inferInstance
