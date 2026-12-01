import OMAStatements.S_mo_434913
import Mathlib

open Set
namespace OMA.ZornTower
universe u
variable {P : Type u}

private inductive Stage (F : Set P → Set P) : Set P → Prop where
  | succ {a} : Stage F a → Stage F (F a)
  | union (A : Set (Set P)) : (∀ a ∈ A, Stage F a) → Stage F (⋃₀ A)

private theorem gap {F : Set P → Set P} (inc : ∀ a, a ⊆ F a) {a : Set P}
    (ha : Stage F a) : ∀ b, Stage F b → b ⊆ a ∨ F a ⊆ b := by
  classical
  have aux (s : Set P) (hs : ∀ b, Stage F b → b ⊂ s → F b ⊆ s) :
      ∀ b, Stage F b → b ⊆ s ∨ F s ⊆ b := by
    intro b hb
    induction hb with
    | @succ b hb ih =>
      rcases ih with h | h
      · by_cases e : b = s
        · subst b; exact Or.inr Subset.rfl
        · exact Or.inl (hs b hb (ssubset_of_subset_of_ne h e))
      · exact Or.inr (h.trans (inc _))
    | union A _ ih =>
      by_cases h : ∀ b ∈ A, b ⊆ s
      · exact Or.inl (sUnion_subset h)
      · push_neg at h
        obtain ⟨b,hb,hn⟩ := h
        exact Or.inr (((ih b hb).resolve_left hn).trans (subset_sUnion_of_mem hb))
  apply aux
  induction ha with
  | @succ a ha ih =>
    intro b hb h
    have hba := (aux a ih b hb).resolve_right h.not_ge
    by_cases e : b = a
    · subst b; exact Subset.rfl
    · exact (ih b hb (ssubset_of_subset_of_ne hba e)).trans (inc _)
  | union A hA ih =>
    intro b hb h
    have hn : ¬ ∀ a ∈ A, a ⊆ b := fun h' => h.not_ge (sUnion_subset h')
    simp only [not_forall] at hn
    obtain ⟨a,ha,hnb⟩ := hn
    have hba := (aux a (ih a ha) b hb).resolve_right (fun h' => hnb ((inc _).trans h'))
    exact (ih a ha b hb ⟨hba,hnb⟩).trans (subset_sUnion_of_mem ha)

end OMA.ZornTower

open OMA.ZornTower

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  classical
  intro tych P _ bounds
  by_contra noMax
  let I := {c : Set P // IsChain (· ≤ ·) c}
  let B := fun c : I => {b : P // ∀ x ∈ c.val, x < b}
  have ex (c : I) : Nonempty (B c) := by
    obtain ⟨b,hb⟩ := bounds c.val c.property
    have hn : ¬ IsMax b := fun h => noMax ⟨b,h⟩
    obtain ⟨y,hy⟩ := not_isMax_iff.mp hn
    exact ⟨⟨y,fun x hx => lt_of_le_of_lt (hb x hx) hy⟩⟩
  let X := fun c : I => Option (B c)
  letI T (c : I) : TopologicalSpace (X c) := TopologicalSpace.induced Option.isSome inferInstance
  have hc (c : I) : IsCompact (univ : Set (X c)) := by
    apply (Topology.IsInducing.induced Option.isSome).isCompact_iff.mpr
    exact (Set.toFinite _).isCompact
  let D := fun c : I => {p : ∀ i, X i | (p c).isSome = true}
  have hd (c : I) : IsClosed (D c) := by
    have h : Continuous (Option.isSome : X c → Bool) := continuous_induced_dom
    exact (isClosed_singleton (x := true)).preimage (h.comp (continuous_apply (A := X) c))
  have hf (s : Finset I) : (univ ∩ ⋂ c ∈ s, D c).Nonempty := by
    suffices h : ∃ p : ∀ i, X i, ∀ i ∈ s, (p i).isSome = true by simpa [D] using h
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by simp⟩
    | @insert c s hcs ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨b⟩ := ex c
      refine ⟨Function.update p c (some b), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · have hne : i ≠ c := fun e => hcs (e ▸ hi)
        rw [Function.update_of_ne hne]; exact hp i hi
  obtain ⟨p,_,hp⟩ := (tych I X hc).inter_iInter_nonempty D hd hf
  let sel (c : I) : B c := (p c).get (mem_iInter.mp hp c)
  let F := fun c : Set P => if h : IsChain (· ≤ ·) c then insert (sel ⟨c,h⟩).val c else c
  have inc (a : Set P) : a ⊆ F a := by dsimp [F]; split <;> simp
  have ch {a : Set P} (ha : Stage F a) : IsChain (· ≤ ·) a := by
    induction ha with
    | @succ a ha ih =>
      simp only [F, dif_pos ih]
      apply ih.insert
      intro x hx _
      exact Or.inr (sel ⟨a,ih⟩ |>.property x hx).le
    | union A hA ih =>
      intro x hx y hy hxy
      obtain ⟨a,ha,hx⟩ := mem_sUnion.mp hx
      obtain ⟨b,hb,hy⟩ := mem_sUnion.mp hy
      rcases gap inc (hA a ha) b (hA b hb) with h | h
      · exact ih a ha hx (h hy) hxy
      · exact ih b hb (h (inc a hx)) hy hxy
  let a := ⋃₀ {s | Stage F s}
  have ha : Stage F a := .union _ (fun _ h => h)
  have hsub : F a ⊆ a := subset_sUnion_of_mem (show Stage F (F a) from .succ ha)
  have hn := (sel ⟨a,ch ha⟩).property
  have hm : (sel ⟨a,ch ha⟩).val ∈ F a := by simp [F,ch ha]
  exact lt_irrefl _ (hn _ (hsub hm))
