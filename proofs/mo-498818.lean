import OMAStatements.S_mo_498818

open OMA.S_mo_498818

namespace OMA.X_mo_498818

theorem card_sup_dvd {G : Type} [Group G] [Finite G] (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card K * Nat.card H := by
  have h1 := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) K (H ⊔ K) bot_le le_sup_right
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_sup_right] at h1
  rw [← h1]
  exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card K H)

theorem val_sup {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (H K : Subgroup G)
    [K.Normal] :
    padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ≤
      padicValNat p (Nat.card H) + padicValNat p (Nat.card K) := by
  have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hS : Nat.card (H ⊔ K : Subgroup G) ≠ 0 := Nat.card_pos.ne'
  have hd := card_sup_dvd H K
  have := padicValNat_dvd_iff_le (p := p) (mul_ne_zero hK hH) |>.mp
    ((pow_padicValNat_dvd (p := p) (n := Nat.card (H ⊔ K : Subgroup G))).trans hd)
  rw [padicValNat.mul hK hH] at this
  omega

/-- Triangle inequality for an infimum over witnesses closed under joins. -/
theorem sInf_tri (S1 S2 S3 : Set ℕ∞)
    (h : ∀ x ∈ S1, ∀ y ∈ S2, ∃ z ∈ S3, z ≤ x + y) : sInf S3 ≤ sInf S1 + sInf S2 := by
  rcases S1.eq_empty_or_nonempty with h1 | h1
  · simp [h1]
  rcases S2.eq_empty_or_nonempty with h2 | h2
  · simp [h2]
  obtain ⟨z, hz, hle⟩ := h _ (csInf_mem h1) _ (csInf_mem h2)
  exact (csInf_le (OrderBot.bddBelow _) hz).trans hle

end OMA.X_mo_498818

open OMA.X_mo_498818 in
theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · apply sInf_tri
    rintro x ⟨H, hHn, ⟨h, hh, hab⟩, rfl⟩ y ⟨K, hKn, ⟨k, hk, hbc⟩, rfl⟩
    refine ⟨_, ⟨H ⊔ K, Subgroup.sup_normal H K, ⟨h * k, Subgroup.mul_mem_sup hh hk, ?_⟩, rfl⟩, ?_⟩
    · rw [← hbc, ← hab]; group
    · exact_mod_cast val_sup p H K
  · apply sInf_tri
    rintro x ⟨H, hHn, hab, rfl⟩ y ⟨K, hKn, hbc, rfl⟩
    refine ⟨_, ⟨H ⊔ K, Subgroup.sup_normal H K, ?_, rfl⟩, ?_⟩
    · have := Subgroup.mul_mem_sup hab hbc
      simpa [mul_assoc] using this
    · exact_mod_cast val_sup p H K
