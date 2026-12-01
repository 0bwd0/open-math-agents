import OMAStatements.S_mo_432513
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_432513

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro N M hM T b
  letI : IsProbabilityMeasure incLaw := by
    dsimp [incLaw]
    exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let A : Set (Fin N → ℝ) := {y | ∀ n ∈ T, b n < pos y n.val}
  have he : {x : Fin M → Fin N → ℝ | ∀ n ∈ T, b n < Finset.univ.inf' (by exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩) (fun i => pos (x i) n.val)} = Set.univ.pi (fun _ : Fin M => A) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, A]
    constructor
    · intro h i n hn
      exact (Finset.lt_inf'_iff _).mp (h n hn) i (Finset.mem_univ _)
    · intro h n hn
      exact (Finset.lt_inf'_iff _).mpr (fun i _ => h i n hn)
  rw [he, Measure.pi_pi]
  simp [A]
