import OMAStatements.S_mo_437730

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  have hdir : Directed (· ⊆ ·) (fun n => convexHull ℝ (A n)) := by
    intro i j
    exact ⟨max i j, convexHull_mono (hA (le_max_left i j)),
      convexHull_mono (hA (le_max_right i j))⟩
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact convexHull_mono (Set.subset_iUnion A n) hn
  · apply convexHull_min
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, subset_convexHull ℝ (A n) hn⟩
    · exact hdir.convex_iUnion (fun n => convex_convexHull ℝ (A n))
