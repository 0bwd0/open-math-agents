import OMAStatements.S_mo_157448

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_157448.main := by
  classical
  intro G _
  let X := {x : G // x ∉ center G}
  let W := ∀ x : X, {y : G // y ∉ centralizer ({x.val} : Set G)}
  let K (w : W) := closure (Set.range fun x => (w x).val)
  let A := {H : Subgroup G // centralizer (H : Set G) = center G}
  change (⨅ H : A, H.val) = ⨅ w : W, K w
  refine le_antisymm (le_iInf fun w => ?_) (le_iInf fun H => ?_)
  · have hc : centralizer (K w : Set G) = center G := by
      dsimp only [K]
      rw [centralizer_closure]
      refine le_antisymm ?_ (center_le_centralizer _)
      intro x hx
      by_contra hn
      let a : X := ⟨x, hn⟩
      exact (w a).property (mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp hx _ ⟨a, rfl⟩))
    exact iInf_le (fun H : A => H.val) ⟨K w, hc⟩
  · have hex (x : X) : ∃ y ∈ H.val, y ∉ centralizer ({x.val} : Set G) := by
      by_contra! h
      exact x.property (H.property.le (mem_centralizer_iff.mpr fun y hy =>
        mem_centralizer_singleton_iff.mp (h y hy)))
    choose y hy hc using hex
    let w : W := fun x => ⟨y x, hc x⟩
    exact (iInf_le K w).trans (closure_le _ |>.mpr fun _ ⟨x, hx⟩ => hx ▸ hy x)
