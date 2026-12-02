import OMAStatements.S_mo_293692
import Mathlib

open QuotientGroup in
theorem OMA.solution : type_of% @OMA.S_mo_293692.main := by
  intro G _ g
  constructor
  · rintro ⟨-, h⟩ k hk
    exact ⟨_, inferInstance, h k hk⟩
  · intro h
    have hdiv : ∀ (N : Subgroup G) [N.Normal] (m : ℕ), g ^ m ∈ N →
        orderOf (QuotientGroup.mk g : G ⧸ N) ∣ m := by
      intro N _ m hm
      apply orderOf_dvd_of_pow_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hm
    refine ⟨?_, ?_⟩
    · by_contra h0
      obtain ⟨N, hN, hNo⟩ := h (orderOf g + 1) (by omega)
      have := hdiv N (orderOf g) (by rw [pow_orderOf_eq_one]; exact N.one_mem)
      rw [hNo] at this
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) this
      omega
    · intro k hk
      obtain ⟨N, hN, hNo⟩ := h k hk
      have hk1 : g ^ k ∈ Subgroup.normalClosure {g ^ k} :=
        Subgroup.subset_normalClosure (Set.mem_singleton _)
      have hd := hdiv _ k hk1
      set d := orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k})
      have hle : Subgroup.normalClosure {g ^ k} ≤ N := by
        apply Subgroup.normalClosure_le_normal
        rw [Set.singleton_subset_iff]
        have := pow_orderOf_eq_one (QuotientGroup.mk g : G ⧸ N)
        rw [hNo, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
        exact this
      have hgd : g ^ d ∈ Subgroup.normalClosure {g ^ k} := by
        have := pow_orderOf_eq_one (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k})
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
        exact this
      have h2 := hdiv N d (hle hgd)
      rw [hNo] at h2
      exact Nat.dvd_antisymm hd h2
