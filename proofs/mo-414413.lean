import OMAStatements.S_mo_414413

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H
  let q : G → G ⧸ H := QuotientGroup.mk
  have hEq (x y : G) : q x = q y ↔ x⁻¹ * y ∈ H := QuotientGroup.eq
  have hsmul (g x : G) : g • q x = q (g * x) := rfl
  have hOne (x : G) : q 1 = q x ↔ x ∈ H := by simp [hEq]
  constructor
  · intro h g hg x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · obtain ⟨k, hk, hxk⟩ := h (q 1) (q g) (q 1) (q x)
        (fun he => hg ((hOne g).mp he)) (fun he => hx ((hOne x).mp he))
      rw [hsmul, mul_one] at hk
      rw [hsmul] at hxk
      refine Or.inr ⟨k, (hOne k).mp hk.symm, (k * g)⁻¹ * x, (hEq _ _).mp hxk, ?_⟩
      group
  · intro h a b c d hab hcd
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective (s := H) a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective (s := H) b
    obtain ⟨c', rfl⟩ := QuotientGroup.mk_surjective (s := H) c
    obtain ⟨d', rfl⟩ := QuotientGroup.mk_surjective (s := H) d
    change q a' ≠ q b' at hab
    change q c' ≠ q d' at hcd
    have hu : a'⁻¹ * b' ∉ H := fun hu => hab ((hEq _ _).mpr hu)
    have hv : c'⁻¹ * d' ∉ H := fun hv => hcd ((hEq _ _).mpr hv)
    rcases h (a'⁻¹ * b') hu (c'⁻¹ * d') with hv' | ⟨s, hs, t, ht, he⟩
    · exact (hv hv').elim
    · change ∃ k : G, k • q a' = q c' ∧ k • q b' = q d'
      refine ⟨c' * s * a'⁻¹, ?_, ?_⟩
      · rw [hsmul, hEq]
        rw [show (c' * s * a'⁻¹ * a')⁻¹ * c' = s⁻¹ by group]
        exact H.inv_mem hs
      · rw [hsmul, hEq]
        have h₁ : d' = c' * s * (a'⁻¹ * b') * t := by
          calc
            d' = c' * (c'⁻¹ * d') := by group
            _ = _ := by rw [he]; group
        have h₂ : (c' * s * a'⁻¹ * b')⁻¹ * d' = t := by rw [h₁]; group
        exact h₂ ▸ ht
