import OMAStatements.S_mo_284949
import Mathlib

/-!
For the first part, change `u` on the finite set `p` so that it takes the values of `d` there:
the new function differs from the measurable `u` on a finite set only, so it is measurable and
agrees with `u` almost everywhere (finite sets are Lebesgue null). For the second part, two
functions that are continuous on an open set and agree almost everywhere on it agree everywhere
on it, because Lebesgue measure is positive on nonempty open sets.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_284949.main := by
  classical
  intro n Ω hΩ
  refine ⟨fun p _ u d hu => ?_, fun u v hu hv h => Measure.eqOn_open_of_ae_eq h hΩ hu hv⟩
  have hsub : ∀ x, x ∉ (↑p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      (if x ∈ p then d x else u x) = u x :=
    fun x hx => if_neg fun h => hx (Finset.mem_coe.mpr h)
  refine ⟨fun x => if x ∈ p then d x else u x, ?_, ?_, ?_⟩
  · refine hu.measurable_of_countable_ne (p.countable_toSet.mono ?_)
    intro x hx
    by_contra hxp
    exact hx (hsub x hxp).symm
  · rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp
      ((Measure.restrict_le_self _).trans_eq (p.finite_toSet.measure_zero volume)))
    intro x hx
    by_contra hxp
    exact hx (hsub x hxp)
  · intro x hx
    exact if_pos (Finset.mem_coe.mp hx)
