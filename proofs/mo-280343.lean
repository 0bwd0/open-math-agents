import OMAStatements.S_mo_280343
import Mathlib

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_280343.main := by
  intro S S' f F
  have : (Over.map f).IsCocontinuous (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S) := by
    refine ⟨fun {U R} hR => ?_⟩
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_functorPullback_map]
    rw [GrothendieckTopology.mem_over_iff] at hR
    exact hR
  exact ⟨(Functor.pushforwardContinuousSheafificationCompatibility (Over.map f) _
    (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).app F⟩
