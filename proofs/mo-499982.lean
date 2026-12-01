import OMAStatements.S_mo_499982
import Mathlib

open OMA.S_mo_499982

theorem OMA.solution : type_of% @OMA.S_mo_499982.main := by
  intro V _ _ _ G k
  unfold scan
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h x y
    split_ifs with he
    · exact Nat.zero_le _
    · by_contra! hn
      let W := Finset.univ.filter fun v => G.edist y v = G.edist x v
      have hc : k ≤ W.card := by dsimp [W]; omega
      have hy : y ∈ suspects G x W := fun v hv => (Finset.mem_filter.mp hv).2
      rw [h W hc x] at hy
      exact he (Set.mem_singleton_iff.mp hy).symm
  · intro h W hk x
    ext y
    constructor
    · intro hy
      by_contra hn
      have hxy : x ≠ y := fun he => hn (Set.mem_singleton_iff.mpr he.symm)
      have hh := h x y
      rw [if_neg hxy] at hh
      have hsub : W ⊆ Finset.univ.filter (fun v => G.edist y v = G.edist x v) := by
        intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy v hv⟩
      have hc := Finset.card_le_card hsub
      omega
    · rintro (rfl : y = x)
      exact fun _ _ => rfl
