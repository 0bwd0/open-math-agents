import OMAStatements.S_mo_355999

open OMA.S_mo_355999
open MeasureTheory

lemma mo355999_fdim_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (d : ℕ) :
    fdim d (∅ : Set E) = 0 := by
  have hsup (S : Set ℝ) (hS : S = ∅) : sSup (insert 0 S) = 0 := by
    subst S
    simp [csSup_singleton]
  unfold fdim
  apply hsup
  ext s
  constructor
  · intro hs
    obtain ⟨_, μ, hμ, hae, _⟩ := hs
    letI : IsProbabilityMeasure μ := hμ
    rw [ae_iff] at hae
    simpa using hae
  · intro hs
    exact False.elim hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355999.main) := by
  intro h
  have hradial :
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ (∅ : Set ℝ)} = ∅ := by
    ext x
    simp
  have he := h 2 (by decide) (∅ : Set ℝ) (Set.empty_subset _)
  rw [hradial] at he
  norm_num [mo355999_fdim_empty] at he
