import OMAStatements.S_mo_484068
import Mathlib

theorem OMA.frame_part_484068 {L : Type*} [Order.Frame L] (f : L → L) (hf : Monotone f)
    (hc : ∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q) :
    ∃ j : Nucleus L, (∀ p, j p = sInf {q | f q ≤ q ∧ p ≤ q}) ∧
      IsLeast {i : Nucleus L | ∀ p, f p ≤ i p} j := by
  set J : L → L := fun p => sInf {q | f q ≤ q ∧ p ≤ q} with hJ
  have hmin : ∀ p q, f q ≤ q → p ≤ q → J p ≤ q := fun p q h1 h2 => sInf_le ⟨h1, h2⟩
  have hp : ∀ p, p ≤ J p := fun p => le_sInf fun q hq => hq.2
  have hJc : ∀ p, f (J p) ≤ J p := fun p =>
    le_sInf fun q hq => (hf (sInf_le hq)).trans hq.1
  have himp : ∀ a q, f q ≤ q → f (a ⇨ q) ≤ a ⇨ q := by
    intro a q hq
    rw [le_himp_iff, ← hc (a ⇨ q) a]
    exact inf_le_left.trans ((hf himp_inf_le).trans hq)
  have hmono : ∀ a b, a ≤ b → J a ≤ J b := fun a b h => hmin _ _ (hJc b) (h.trans (hp b))
  let j : Nucleus L :=
    { toFun := J
      map_inf' := by
        intro a b
        apply le_antisymm
        · exact le_inf (hmono _ _ inf_le_left) (hmono _ _ inf_le_right)
        · set c := J (a ⊓ b)
          have h1 : J b ≤ a ⇨ c := by
            apply hmin _ _ (himp _ _ (hJc _))
            rw [le_himp_iff, inf_comm]
            exact hp _
          have h2 : J a ≤ J b ⇨ c := by
            apply hmin _ _ (himp _ _ (hJc _))
            rw [le_himp_iff, inf_comm]
            rw [le_himp_iff] at h1
            exact h1
          rw [le_himp_iff] at h2
          exact h2
      idempotent' := fun x => hmin _ _ (hJc x) le_rfl
      le_apply' := hp }
  refine ⟨j, fun p => rfl, ?_, ?_⟩
  · intro p
    exact (hf (hp p)).trans (hJc p)
  · intro i hi p
    apply hmin _ _ _ (Nucleus.le_apply)
    exact (hi _).trans (Nucleus.idempotent _).le

theorem OMA.solution : type_of% @OMA.S_mo_484068.main := by
  refine ⟨?_, fun L _ f hf hc => OMA.frame_part_484068 f hf hc⟩
  intro f hf
  have hc : ∀ p q : Prop, f (p ⊓ q) ⊓ q = f p ⊓ q := by
    intro p q
    by_cases hq : q
    · have : (p ⊓ q) = p := by simp [hq]
      rw [this]
    · simp [hq]
  obtain ⟨j, hj, hl⟩ := OMA.frame_part_484068 f hf hc
  refine ⟨j, ?_, hl⟩
  intro p
  rw [hj p, sInf_Prop_eq]
  constructor
  · intro h q hq
    exact h q ⟨hq.1, hq.2⟩
  · intro h q hq
    exact h q ⟨hq.1, hq.2⟩
