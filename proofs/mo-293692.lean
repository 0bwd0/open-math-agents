import OMAStatements.S_mo_293692

open QuotientGroup

theorem OMA.solution : type_of% @OMA.S_mo_293692.main := by
  intro G _ g
  constructor
  · rintro ⟨_, h⟩ k hk
    exact ⟨Subgroup.normalClosure {g ^ k}, inferInstance, h k hk⟩
  · intro h
    constructor
    · by_contra! hg
      obtain ⟨N, hN, horder⟩ := h (orderOf g + 1) (Nat.succ_pos _)
      have hd := orderOf_map_dvd (mk' N) g
      change orderOf (mk g : G ⧸ N) ∣ orderOf g at hd
      rw [horder] at hd
      exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hd)
    · intro k hk
      obtain ⟨N, hN, horder⟩ := h k hk
      let C := Subgroup.normalClosure ({g ^ k} : Set G)
      have hp : g ^ k ∈ N := by
        have he : (mk g : G ⧸ N) ^ k = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by rw [horder])
        change (mk' N g) ^ k = 1 at he
        rw [← map_pow (mk' N)] at he
        exact (eq_one_iff _).mp he
      have hCN : C ≤ N := Subgroup.normalClosure_le_normal (by simpa using hp)
      have hdiv : orderOf (mk g : G ⧸ C) ∣ k := by
        apply orderOf_dvd_iff_pow_eq_one.mpr
        change (mk' C g) ^ k = 1
        rw [← map_pow (mk' C)]
        exact (eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
      have hmap := orderOf_map_dvd (QuotientGroup.map C N (MonoidHom.id G) hCN) (mk g)
      have hcoe : QuotientGroup.map C N (MonoidHom.id G) hCN (mk g) = (mk g : G ⧸ N) :=
        QuotientGroup.map_mk C N (MonoidHom.id G) hCN g
      rw [hcoe, horder] at hmap
      exact Nat.dvd_antisymm hdiv hmap
