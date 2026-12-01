import OMAStatements.S_mo_485705
import Mathlib
open OMA.S_mo_485705

private theorem open_iff {A : Type*} [Order.Frame A] (a c : A) :
    a ∈ openSub c ↔ ∀ b, b ⊓ c ≤ a → b ≤ a := by
  change (c ⇨ a) = a ↔ _
  constructor
  · intro h b hb
    exact (le_himp_iff.mpr hb).trans h.le
  · intro h
    exact le_antisymm (h _ (le_himp_iff.mp le_rfl)) (le_himp_iff.mpr inf_le_left)

private theorem fix_iff {A : Type*} [Order.Frame A] (F : LFilter A) (a : A) :
    pre F a = a ↔ ∀ c ∈ F.carrier, a ∈ openSub c := by
  constructor
  · intro h c hc
    apply (open_iff a c).2
    intro b hb
    exact (le_sSup (s := {b | ∃ c ∈ F.carrier, b ⊓ c ≤ a}) ⟨c,hc,hb⟩).trans h.le
  · intro h
    apply le_antisymm
    · apply sSup_le
      rintro b ⟨c,hc,hb⟩
      exact (open_iff a c).1 (h c hc) b hb
    · apply le_sSup
      exact ⟨⊤, F.top_mem, inf_le_left⟩

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro A _ S
  have equiv : (∃ F : LFilter A, S = {a | pre F a = a}) ↔ ∃ U : Set A, S = ⋂ c ∈ U, openSub c := by
    constructor
    · rintro ⟨F,rfl⟩
      refine ⟨F.carrier, ?_⟩
      ext a
      simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using fix_iff F a
    · rintro ⟨U,hU⟩
      have mem (a : A) : a ∈ S ↔ ∀ c ∈ U, a ∈ openSub c := by rw [hU]; simp only [Set.mem_iInter]
      let F : LFilter A := {
        carrier := {c | ∀ a ∈ S, a ∈ openSub c}
        top_mem := by intro a _; apply (open_iff _ _).2; simp
        upward := by
          intro c d hc hcd a ha
          apply (open_iff _ _).2
          intro b hb
          exact (open_iff _ _).1 (hc a ha) b ((inf_le_inf_left _ hcd).trans hb)
        meet_mem := by
          intro c d hc hd a ha
          apply (open_iff _ _).2
          intro b hb
          exact (open_iff _ _).1 (hc a ha) b ((open_iff _ _).1 (hd a ha) _ (by simpa [inf_assoc] using hb)) }
      refine ⟨F, ?_⟩
      ext a
      change a ∈ S ↔ pre F a = a
      rw [fix_iff]
      constructor
      · intro ha c hc; exact hc a ha
      · intro h; apply (mem a).2; intro c hc; exact h c (fun x hx => (mem x).1 hx c hc)
  refine ⟨equiv, ?_⟩
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨U,hU⟩ := equiv.1 hf
    refine ⟨U, ?_, hU⟩
    rw [hU] at hb
    simpa only [Set.mem_iInter, openSub, Set.mem_ofPred_eq] using hb
  · rintro ⟨U,hc,hU⟩
    refine ⟨?_, equiv.2 ⟨U,hU⟩⟩
    rw [hU]
    simpa only [Set.mem_iInter, openSub, Set.mem_ofPred_eq] using hc
