import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

private lemma freeGroup_fin_zero_eq_one (x : FreeGroup (Fin 0)) : x = 1 := by
  induction x using FreeGroup.induction_on with
  | C1 => rfl
  | of i => exact Fin.elim0 i
  | inv_of i => exact Fin.elim0 i
  | mul _ _ ih1 ih2 => rw [ih1, ih2, mul_one]

private lemma presentedGroup_fin_one_mem_zpowers (s : Set (FreeGroup (Fin 1)))
    (x : FreeGroup (Fin 1)) :
    PresentedGroup.mk s x ∈ Subgroup.zpowers (PresentedGroup.of (0 : Fin 1) : PresentedGroup s) := by
  induction x using FreeGroup.induction_on with
  | C1 =>
    rw [map_one]
    exact Subgroup.one_mem _
  | of i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact Subgroup.mem_zpowers _
  | inv_of i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [map_inv]
    exact inv_mem (Subgroup.mem_zpowers _)
  | mul a b iha ihb =>
    rw [map_mul]
    exact mul_mem iha ihb

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h_main n s hs htor
  by_cases hn0 : n = 0
  · subst hn0
    have : Subsingleton (PresentedGroup s) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨xa, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨xb, rfl⟩ := QuotientGroup.mk_surjective b
      rw [freeGroup_fin_zero_eq_one xa, freeGroup_fin_zero_eq_one xb]
    exact Finite.of_subsingleton
  · by_cases hn1 : n = 1
    · subst hn1
      let g : PresentedGroup s := PresentedGroup.of (0 : Fin 1)
      obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
      have hsurj : Function.Surjective (fun j : Fin k => g ^ (j : ℕ)) := by
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (presentedGroup_fin_one_mem_zpowers s x)
        have hk_int : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_pos
        have hmod_nonneg : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hk_int.ne'
        have hmod_lt : (m % (k : ℤ)).toNat < k := by
          have hlt := Int.emod_lt_of_pos m hk_int
          omega
        refine ⟨⟨(m % (k : ℤ)).toNat, hmod_lt⟩, ?_⟩
        change g ^ (m % (k : ℤ)).toNat = PresentedGroup.mk s x
        have hdiv : (k : ℤ) * (m / (k : ℤ)) + m % (k : ℤ) = m := Int.mul_ediv_add_emod m (k : ℤ)
        have hcast : ((m % (k : ℤ)).toNat : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        rw [← zpow_natCast g ((m % (k : ℤ)).toNat), hcast]
        symm
        conv_lhs => rw [← hm, ← hdiv, zpow_add, zpow_mul, zpow_natCast, hk_pow, one_zpow, one_mul]
      exact Finite.of_surjective _ hsurj
    · have hn2 : 2 ≤ n := by omega
      let R : Finset (FreeGroup (Fin n)) := hs.toFinset
      have hRs : (R : Set (FreeGroup (Fin n))) = s := hs.coe_toFinset
      by_cases hR : R.Nonempty
      · have htorR : IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) :=
          hRs.symm ▸ htor
        have hfinR : Finite (PresentedGroup (R : Set (FreeGroup (Fin n)))) :=
          h_main n R hn2 hR htorR
        exact hRs ▸ hfinR
      · exfalso
        have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
        have hs_empty : s = ∅ := by
          rw [← hRs, hR_empty, Finset.coe_empty]
        subst hs_empty
        let ψ : PresentedGroup (∅ : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
          PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ))
            (fun {_} hr => False.elim hr)
        let x0 : PresentedGroup (∅ : Set (FreeGroup (Fin n))) :=
          PresentedGroup.of (⟨0, by omega⟩ : Fin n)
        obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x0)
        have h1 : ψ (x0 ^ k) = 1 := by rw [hk_pow, map_one]
        rw [map_pow, PresentedGroup.toGroup.of] at h1
        change (k : ℕ) • (1 : ℤ) = 0 at h1
        simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
        omega
