import OMAStatements.S_mo_435179
import Mathlib
open Set OMA.S_mo_435179
private theorem popen {X : Type*} [TopologicalSpace X] {U : Set X} (h : Regular U) : IsOpen (patch U) := h.1.union isClosed_closure.isOpen_compl
private theorem member {X : Type*} [TopologicalSpace X] {U : Set X} (h : Regular U) (x : X) : x ∈ patch U ↔ x ∉ frontier U := by
  rw [h.1.frontier_eq]
  change (_ ∨ ¬ _) ↔ ¬ (_ ∧ ¬ _)
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  classical
  intro X _ W hw
  constructor
  · intro h U hu
    let C := closure (Wᶜ \ frontier U)
    have hc : C ⊆ Wᶜ := closure_minimal diff_subset hw.isClosed_compl
    have hsub : W ⊆ Cᶜ := fun x hx hxc => hc hxc hx
    have hd : DMDense (patch U) := ⟨popen hu, [U], by simpa using hu, inter_subset_left⟩
    have eqn : W ∩ patch U = Cᶜ ∩ patch U := by
      apply Subset.antisymm (inter_subset_inter_left _ hsub)
      rintro x ⟨hx, hp⟩
      refine ⟨?_, hp⟩
      by_contra hn
      exact hx (subset_closure ⟨hn, (member hu x).mp hp⟩)
    have e := h.2 Cᶜ (isClosed_closure.isOpen_compl) hsub ⟨_, hd, eqn⟩
    change C = Wᶜ
    rw [← e, compl_compl]
  · intro h
    have step (V U : Set X) (hv : IsOpen V) (hu : Regular U) (hs : V ∩ patch U ⊆ W) : V ⊆ W := by
      intro x hx
      by_contra hn
      have hcl : x ∈ closure (Wᶜ \ frontier U) := by rw [h U hu]; exact hn
      obtain ⟨y, hy, hyw, hyf⟩ := mem_closure_iff.mp hcl V hv hx
      exact hyw (hs ⟨hy, (member hu y).mpr hyf⟩)
    have discard (L : List (Set X)) (hl : ∀ U ∈ L, Regular U) (V : Set X) (hv : IsOpen V) (hs : V ∩ patches L ⊆ W) : V ⊆ W := by
      induction L generalizing V with
      | nil => simpa [patches] using hs
      | cons U L ih =>
        have hu := hl U (List.mem_cons_self ..)
        apply step V U hv hu
        apply ih (fun A ha => hl A (List.mem_cons_of_mem _ ha)) _ (hv.inter (popen hu))
        rintro x ⟨⟨hx, hp⟩, hL⟩
        exact hs ⟨hx, hp, hL⟩
    refine ⟨hw, ?_⟩
    rintro V hv hsub ⟨D, ⟨_, L, hl, hld⟩, he⟩
    apply Subset.antisymm _ hsub
    apply discard L hl V hv
    rintro x ⟨hx, hp⟩
    have hh : x ∈ V ∩ D := ⟨hx, hld hp⟩
    rw [← he] at hh
    exact hh.1
