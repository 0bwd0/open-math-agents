import OMAStatements.S_mo_176179

namespace OMA.X_mo_176179

def homProd (K G H : Type) [Group K] [Group G] [Group H] :
    (K →* G × H) ≃ (K →* G) × (K →* H) where
  toFun φ := ((MonoidHom.fst G H).comp φ, (MonoidHom.snd G H).comp φ)
  invFun q := q.1.prod q.2
  left_inv φ := by ext x <;> rfl
  right_inv q := by ext x <;> rfl

theorem card_prod (K G H : Type) [Group K] [Group G] [Group H] :
    Nat.card (K →* G × H) = Nat.card (K →* G) * Nat.card (K →* H) := by
  rw [Nat.card_congr (homProd K G H), Nat.card_prod]

theorem card_pos (K G : Type) [Group K] [Group G] [Finite (K →* G)] :
    0 < Nat.card (K →* G) := Nat.card_pos

theorem pgroup_card (K : Type) [Group K] (p k : ℕ) [Fact p.Prime]
    [Finite (K →* Multiplicative (ZMod (p ^ k)))] :
    ∃ n, Nat.card (K →* Multiplicative (ZMod (p ^ k))) = p ^ n := by
  have hP : IsPGroup p (K →* Multiplicative (ZMod (p ^ k))) := by
    intro φ
    refine ⟨k, MonoidHom.ext fun x => ?_⟩
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    have hc : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have h := pow_card_eq_one' (G := Multiplicative (ZMod (p ^ k))) (x := φ x)
    rwa [hc] at h
  exact IsPGroup.iff_card.mp hP

end OMA.X_mo_176179

open OMA.S_mo_176179 OMA.X_mo_176179 in
theorem OMA.solution : type_of% @OMA.S_mo_176179.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro f ⟨f₁, f₂, ⟨K₁, _, h₁⟩, ⟨K₂, _, h₂⟩, hf⟩ p k _ _
    set C := Multiplicative (ZMod (p ^ k))
    obtain ⟨_, e₁⟩ := h₁ C
    obtain ⟨_, e₂⟩ := h₂ C
    obtain ⟨a, ha⟩ := pgroup_card K₁ p k
    have hdvd : f C ∣ p ^ a := ⟨f₂ C, by rw [hf C, e₁, ha]⟩
    obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
    exact ⟨l, hl⟩
  · rintro f ⟨K, _, hK⟩ G H _ _ _ _ i hi
    obtain ⟨_, eG⟩ := hK G
    obtain ⟨_, eH⟩ := hK H
    rw [eG, eH]
    refine Nat.card_le_card_of_injective (fun φ => i.comp φ) ?_
    intro φ ψ h
    ext x
    exact hi (DFunLike.congr_fun h x)
  · rintro f ⟨f₁, f₂, ⟨K₁, _, h₁⟩, ⟨K₂, _, h₂⟩, hf⟩ G H _ _ _ _
    obtain ⟨_, e₁G⟩ := h₁ G
    obtain ⟨_, e₁H⟩ := h₁ H
    obtain ⟨_, e₁GH⟩ := h₁ (G × H)
    obtain ⟨_, e₂G⟩ := h₂ G
    obtain ⟨_, e₂H⟩ := h₂ H
    obtain ⟨_, e₂GH⟩ := h₂ (G × H)
    have pG : 0 < f₂ G := by rw [e₂G]; exact card_pos K₂ G
    have pH : 0 < f₂ H := by rw [e₂H]; exact card_pos K₂ H
    have m₁ : f₁ (G × H) = f₁ G * f₁ H := by rw [e₁GH, e₁G, e₁H, card_prod]
    have m₂ : f₂ (G × H) = f₂ G * f₂ H := by rw [e₂GH, e₂G, e₂H, card_prod]
    have key := hf (G × H)
    rw [m₁, m₂, ← hf G, ← hf H] at key
    have hpos : 0 < f₂ G * f₂ H := Nat.mul_pos pG pH
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [key]
    ring
