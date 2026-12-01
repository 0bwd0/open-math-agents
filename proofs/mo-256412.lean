import OMAStatements.S_mo_256412
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  intro k A M _ _ _ _ _ _ _ _ _ F G hF hG hone hmul hact exF exG hfin a i
  classical
  let f : M →ₗ[k] M := { toFun := fun x => a • x, map_add' := smul_add a, map_smul' := fun r x => by simp [smul_comm a r x] }
  let P := (LinearMap.range f).comap (G i).subtype
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian P
  have h : ∀ u ∈ s, ∃ n, (u : M) ∈ (G n).map f := by
    intro u hu
    have hp : u ∈ P := hs ▸ Submodule.subset_span hu
    obtain ⟨x, hx⟩ := hp
    obtain ⟨n, hn⟩ := exG x
    exact ⟨n, x, hn, hx⟩
  choose n hn using h
  let J := s.attach.sup (fun u => n u.1 u.2)
  refine ⟨J, ?_⟩
  have hle : P ≤ ((G J).map f).comap (G i).subtype := by
    rw [← hs, Submodule.span_le]
    intro u hu
    apply Submodule.map_mono (f := f) (hG (show n u hu ≤ J from Finset.le_sup (s := s.attach) (f := fun v => n v.1 v.2) (s.mem_attach ⟨u,hu⟩))) (hn u hu)
  intro m hm hx
  exact hle (show (⟨m, hm⟩ : G i) ∈ P from hx)
