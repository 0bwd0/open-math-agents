import OMAStatements.S_mo_394639

open OMA.S_mo_394639 Finset

private lemma prod_univ_units_eq_neg_one {K : Type*} [Field K] {inst : Fintype Kˣ} :
    @Finset.prod Kˣ Kˣ _ (@Finset.univ Kˣ inst) (fun u => u) = -1 := by
  let _ := inst
  classical
  change (∏ u : Kˣ, u) = -1
  have hsplit : (∏ u : Kˣ, u) =
      (∏ u ∈ (Finset.univ \ ({1, -1} : Finset Kˣ)), u) * (∏ u ∈ ({1, -1} : Finset Kˣ), u) := by
    rw [Finset.prod_sdiff (Finset.subset_univ _)]
  rw [hsplit]
  have hpair : ∏ u ∈ ({1, -1} : Finset Kˣ), u = -1 := by
    by_cases h : (1 : Kˣ) = -1
    · rw [← h, Finset.pair_eq_singleton, Finset.prod_singleton]
    · rw [Finset.prod_pair h, one_mul]
  have hrest : ∏ u ∈ (Finset.univ \ ({1, -1} : Finset Kˣ)), u = 1 := by
    refine Finset.prod_involution (fun u _ => u⁻¹) (fun u _ => mul_inv_cancel u) ?_ ?_
      (fun u _ => inv_inv u)
    · intro u hu _ heq
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu
      have hsq : (u : K) ^ 2 = 1 := by
        have h1 : u * u = 1 := by
          calc u * u = u * u⁻¹ := by rw [heq]
            _ = 1 := mul_inv_cancel u
        have h2 := congrArg Units.val h1
        simpa [sq] using h2
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact hu.2 (Or.inl (Units.ext h1))
      · exact hu.2 (Or.inr (Units.ext h1))
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (h1 | h1)
      · exact hu.2 (Or.inl (by simpa using congrArg Inv.inv h1))
      · exact hu.2 (Or.inr (by simpa using congrArg Inv.inv h1))
  rw [hrest, hpair, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := by
  intro p hp f hf
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  dsimp only [polyWilsonProduct]
  exact prod_univ_units_eq_neg_one
