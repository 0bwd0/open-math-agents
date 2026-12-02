import OMAStatements.S_arxiv_2407_17965
import Mathlib

open OMA.S_arxiv_2407_17965

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  classical
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hle_m : ∀ x ∈ S, x ≤ m := by
      intro x hx
      let A : Finset P := Finset.univ.filter (fun y => y ∈ S ∧ x ≤ y)
      have hAne : A.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, le_rfl⟩⟩
      obtain ⟨y₀, hy₀A, hy₀max⟩ := Finset.exists_maximal hAne
      have hy₀_mem := (Finset.mem_filter.mp hy₀A).2
      have hmax_y₀ : Maximal (· ∈ S) y₀ := by
        refine ⟨hy₀_mem.1, fun z hz hyz => ?_⟩
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, le_trans hy₀_mem.2 hyz⟩
        exact hy₀max hzA hyz
      rw [← huniq y₀ hmax_y₀]
      exact hy₀_mem.2
    have hhull_sub : hull S ⊆ Set.Iic m :=
      Set.sInter_subset_of_mem ⟨hle_m, Set.ordConnected_Iic⟩
    have hm_hull : m ∈ hull S :=
      Set.mem_sInter.mpr (fun T hT => hT.1 hm.1)
    refine ⟨m, ⟨hm_hull, fun y hy _ => hhull_sub hy⟩, ?_⟩
    intro m' hm'
    exact le_antisymm (hhull_sub hm'.1) (hm'.2 hm_hull (hhull_sub hm'.1))
  · rintro ⟨m, hm, huniq⟩
    have hm_le : ∀ x ∈ S, m ≤ x := by
      intro x hx
      let A : Finset P := Finset.univ.filter (fun y => y ∈ S ∧ y ≤ x)
      have hAne : A.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, le_rfl⟩⟩
      obtain ⟨y₀, hy₀A, hy₀min⟩ := Finset.exists_minimal hAne
      have hy₀_mem := (Finset.mem_filter.mp hy₀A).2
      have hmin_y₀ : Minimal (· ∈ S) y₀ := by
        refine ⟨hy₀_mem.1, fun z hz hzy => ?_⟩
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, le_trans hzy hy₀_mem.2⟩
        exact hy₀min hzA hzy
      rw [← huniq y₀ hmin_y₀]
      exact hy₀_mem.2
    have hhull_sub : hull S ⊆ Set.Ici m :=
      Set.sInter_subset_of_mem ⟨hm_le, Set.ordConnected_Ici⟩
    have hm_hull : m ∈ hull S :=
      Set.mem_sInter.mpr (fun T hT => hT.1 hm.1)
    refine ⟨m, ⟨hm_hull, fun y hy _ => hhull_sub hy⟩, ?_⟩
    intro m' hm'
    exact le_antisymm (hm'.2 hm_hull (hhull_sub hm'.1)) (hhull_sub hm'.1)
