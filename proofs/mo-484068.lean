import OMAStatements.S_mo_484068

namespace OMA.X_mo_484068

private theorem construct {L : Type*} [Order.Frame L] (f : L → L) (hf : Monotone f)
    (hmeet : ∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q) :
    ∃ j : Nucleus L, (∀ p, j p = sInf {q | f q ≤ q ∧ p ≤ q}) ∧
      IsLeast {i : Nucleus L | ∀ p, f p ≤ i p} j := by
  let j (p : L) := sInf {q | f q ≤ q ∧ p ≤ q}
  have le_j (p : L) : p ≤ j p := le_sInf fun _ h => h.2
  have j_le {p q : L} (hfq : f q ≤ q) (hpq : p ≤ q) : j p ≤ q :=
    sInf_le ⟨hfq,hpq⟩
  have hfix (p : L) : f (j p) ≤ j p := by
    apply le_sInf
    intro q ⟨hq,hpq⟩
    exact (hf (j_le hq hpq)).trans hq
  have hmono : Monotone j := fun _ q hpq => j_le (hfix q) (hpq.trans (le_j q))
  have hhimp {p q : L} (hq : f q ≤ q) : f (p ⇨ q) ≤ p ⇨ q := by
    apply le_himp_iff.mpr
    rw [← hmeet]
    exact inf_le_left.trans ((hf himp_inf_le).trans hq)
  have hmin (p q : L) : j (p ⊓ q) = j p ⊓ j q := by
    apply le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right))
    apply le_sInf
    intro r ⟨hr,h⟩
    have h₁ : j p ≤ q ⇨ r := j_le (hhimp hr) (le_himp_iff.mpr h)
    have h₂ : j q ≤ j p ⇨ r := j_le (hhimp hr) (le_himp_iff'.mpr (le_himp_iff.mp h₁))
    exact le_himp_iff'.mp h₂
  let J : Nucleus L :=
    { toFun := j
      map_inf' := hmin
      le_apply' := le_j
      idempotent' := fun p => j_le (hfix p) le_rfl }
  refine ⟨J, fun _ => rfl, ?_, ?_⟩
  · intro p
    exact (hf (le_j p)).trans (hfix p)
  · intro I hI p
    exact j_le ((hI (I p)).trans (le_of_eq (I.idempotent p))) I.le_apply

end OMA.X_mo_484068

open OMA.X_mo_484068

theorem OMA.solution : type_of% @OMA.S_mo_484068.main := by
  constructor
  · intro f hf
    have hmeet (p q : Prop) : f (p ⊓ q) ⊓ q = f p ⊓ q := by
      change (f (p ∧ q) ∧ q) = (f p ∧ q)
      by_cases hq : q <;> simp [hq]
    obtain ⟨j,hj,hleast⟩ := construct f hf hmeet
    refine ⟨j,?_,hleast⟩
    intro p
    rw [hj, sInf_Prop_eq]
    rfl
  · intro L _ f hf hm
    exact construct f hf hm
