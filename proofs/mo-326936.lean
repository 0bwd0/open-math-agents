import OMAStatements.S_mo_326936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  set M := Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u with hM
  have key : ∀ S : Finset V, ∃ c : V → Finset ℕ,
      (∀ v ∈ S, (c v).card = w v) ∧ (∀ v ∉ S, c v = ∅) ∧
      (∀ u v, G.Adj u v → Disjoint (c u) (c v)) ∧ (∀ v, c v ⊆ Finset.range M) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ∅, by simp, fun _ _ => rfl, fun _ _ _ => by simp, fun _ => by simp⟩
    | @insert a S haS ih =>
      obtain ⟨c, hcard, hout, hdisj, hsub⟩ := ih
      have hle : ∀ v, (c v).card ≤ w v := by
        intro v
        by_cases hv : v ∈ S
        · rw [hcard v hv]
        · rw [hout v hv]; simp
      set used := (G.neighborFinset a).biUnion c with hused
      have hu : used.card ≤ ∑ u ∈ G.neighborFinset a, w u :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun u _ => hle u)
      have hMa : w a + ∑ u ∈ G.neighborFinset a, w u ≤ M :=
        Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ a)
      have havail : w a ≤ (Finset.range M \ used).card := by
        have := Finset.le_card_sdiff used (Finset.range M)
        rw [Finset.card_range] at this
        omega
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq havail
      refine ⟨Function.update c a T, ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hva : v = a
        · subst hva; simp [hTc]
        · rw [Function.update_of_ne hva]
          exact hcard v ((Finset.mem_insert.mp hv).resolve_left hva)
      · intro v hv
        have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hva]
        exact hout v fun h => hv (Finset.mem_insert_of_mem h)
      · have side : ∀ v, G.Adj a v → Disjoint T (c v) := by
          intro v hav
          have hcv : c v ⊆ used := by
            intro x hx
            rw [hused, Finset.mem_biUnion]
            exact ⟨v, (G.mem_neighborFinset a v).mpr hav, hx⟩
          have hTu : Disjoint T used :=
            Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint
          exact Finset.disjoint_of_subset_right hcv hTu
        intro u v huv
        by_cases hua : u = a
        · subst hua
          have hva : v ≠ u := fun h => G.irrefl (h ▸ huv)
          rw [Function.update_self, Function.update_of_ne hva]
          exact side v huv
        · by_cases hva : v = a
          · subst hva
            rw [Function.update_self, Function.update_of_ne hua]
            exact (side u huv.symm).symm
          · rw [Function.update_of_ne hua, Function.update_of_ne hva]
            exact hdisj u v huv
      · intro v
        by_cases hva : v = a
        · subst hva
          rw [Function.update_self]
          exact hT.trans Finset.sdiff_subset
        · rw [Function.update_of_ne hva]
          exact hsub v
  obtain ⟨c, hcard, -, hdisj, hsub⟩ := key Finset.univ
  exact ⟨c, fun v => hcard v (Finset.mem_univ v), hdisj, hsub⟩
