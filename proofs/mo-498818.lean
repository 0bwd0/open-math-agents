import OMAStatements.S_mo_498818
import Mathlib

namespace OMA.W255B
open OMA.S_mo_498818

lemma vp {G : Type} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (H K : Subgroup G) [K.Normal] :
    padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ≤
      padicValNat p (Nat.card H) + padicValNat p (Nat.card K) := by
  have := Fact.mk hp
  have e : Nat.card K * K.relIndex (H ⊔ K) = Nat.card (H ⊔ K : Subgroup G) := by
    have := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) K (H ⊔ K) bot_le le_sup_right
    simpa [Subgroup.relIndex_bot_left] using this
  rw [Subgroup.relIndex_sup_right] at e
  have hd : Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card K * Nat.card H := by
    rw [← e]; exact mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card K H)
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have h1 : p ^ padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ∣ Nat.card K * Nat.card H :=
    (pow_padicValNat_dvd).trans hd
  rw [padicValNat_dvd_iff_le (mul_ne_zero hK hH), padicValNat.mul hK hH] at h1
  omega

lemma tri {S1 S2 S3 : Set ℕ∞} (h : ∀ x ∈ S1, ∀ y ∈ S2, sInf S3 ≤ x + y) :
    sInf S3 ≤ sInf S1 + sInf S2 := by
  rcases S1.eq_empty_or_nonempty with h1 | h1
  · simp [h1]
  rcases S2.eq_empty_or_nonempty with h2 | h2
  · simp [h2]
  exact h _ (csInf_mem h1) _ (csInf_mem h2)

end OMA.W255B

theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  constructor
  · unfold OMA.S_mo_498818.dc
    apply OMA.W255B.tri
    rintro x ⟨H, hH, ⟨h, hh, hab⟩, rfl⟩ y ⟨K, hK, ⟨k, hk, hbc⟩, rfl⟩
    refine (sInf_le (a := ((padicValNat p (Nat.card (H ⊔ K : Subgroup G)) : ℕ) : ℕ∞))
      ?_).trans ?_
    · refine ⟨H ⊔ K, Subgroup.sup_normal H K, ⟨h * k, Subgroup.mul_mem_sup hh hk, ?_⟩, rfl⟩
      rw [← hbc, ← hab]; group
    · have := OMA.W255B.vp p hp H K
      exact_mod_cast this
  · unfold OMA.S_mo_498818.dt
    apply OMA.W255B.tri
    rintro x ⟨H, hH, hab, rfl⟩ y ⟨K, hK, hbc, rfl⟩
    refine (sInf_le (a := ((padicValNat p (Nat.card (H ⊔ K : Subgroup G)) : ℕ) : ℕ∞))
      ?_).trans ?_
    · refine ⟨H ⊔ K, Subgroup.sup_normal H K, ?_, rfl⟩
      have := Subgroup.mul_mem_sup hab hbc
      simpa [mul_assoc] using this
    · have := OMA.W255B.vp p hp H K
      exact_mod_cast this
