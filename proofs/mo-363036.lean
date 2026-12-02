import OMAStatements.S_mo_363036

namespace OMA.X_mo_363036

private abbrev Two := {x : ℝ // x ∈ ({0,1} : Set ℝ)}

private theorem finite_two : Finite Two := by
  classical
  let f : Two → Bool := fun x => decide (x.val = 0)
  apply Finite.of_injective f
  intro x y he
  have hx : x.val = 0 ∨ x.val = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using x.property
  have hy : y.val = 0 ∨ y.val = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using y.property
  apply Subtype.ext
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all [f]

end OMA.X_mo_363036

open OMA.X_mo_363036 in
theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  classical
  letI : Finite Two := finite_two
  let f : Two → Two := fun x => if x.val = 0 then ⟨1, by simp⟩ else ⟨0, by simp⟩
  refine ⟨Two, inferInstance, ⟨⟨0, by simp⟩⟩, (Set.toFinite _).isCompact, f,
    continuous_of_discreteTopology, ?_⟩
  intro x he
  have h := congrArg Subtype.val he
  by_cases hx : x.val = 0
  · simp [f, hx] at h
  · exact hx (by simpa [f, hx] using h.symm)
