import OMAStatements.S_mo_281107

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  refine ⟨1, Nat.one_pos, ?_⟩
  intro r k n i B hrk hkn hi hir
  dsimp only
  set V := Submodule.span ℚ (Set.range (fun a : Fin k => fun j : Fin n => (B a j : ℚ)))
  intro hrank
  set M := Finset.univ.sup (fun a : Fin k => Finset.univ.sup (fun j : Fin n => (B a j).natAbs))
  set LZ : Set (Fin n → ℤ) := (Submodule.span ℤ (Set.range (fun a : Fin k => B a)) : Set (Fin n → ℤ))
  set LQ : Set (Fin n → ℤ) := {v | (fun j : Fin n => (v j : ℚ)) ∈ V}
  let BQ : Fin k → (Fin n → ℚ) := fun a j => (B a j : ℚ)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range BQ)
  have hb_fin : b.Finite := (Set.finite_range BQ).subset hb_sub
  haveI : Fintype b := hb_fin.fintype
  have hcard : Fintype.card b = r := by
    have h1 := finrank_span_eq_card hb_li
    have hrange : Set.range (Subtype.val : b → Fin n → ℚ) = b := Subtype.range_coe
    rw [hrange, hb_span, hrank] at h1
    exact h1.symm
  let eb : Fin r ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ a : Fin i, (eb (Fin.castLE hir a) : Fin n → ℚ) ∈ Set.range BQ := fun a =>
    hb_sub (eb (Fin.castLE hir a)).2
  choose row hrow using fun a => Set.mem_range.1 (hmem a)
  let v : Fin i → Fin n → ℤ := fun a => B (row a)
  have hv_li : LinearIndependent ℚ (fun a : Fin i => fun j : Fin n => (v a j : ℚ)) := by
    have hinj : Function.Injective (fun a : Fin i => eb (Fin.castLE hir a)) :=
      eb.injective.comp (Fin.castLE_injective hir)
    have hli' := hb_li.comp _ hinj
    have heq : (fun a : Fin i => fun j : Fin n => (v a j : ℚ)) =
        (Subtype.val ∘ fun a : Fin i => eb (Fin.castLE hir a)) :=
      funext fun a => hrow a
    rw [heq]
    exact hli'
  have hv_mem : ∀ a : Fin i, v a ∈ LZ := fun a =>
    Submodule.subset_span ⟨row a, rfl⟩
  have hv_bound : ∀ a : Fin i, ∀ j : Fin n, (v a j).natAbs ≤ M := by
    intro a j
    have h1 : (B (row a) j).natAbs ≤ Finset.univ.sup (fun j' : Fin n => (B (row a) j').natAbs) :=
      Finset.le_sup (f := fun j' : Fin n => (B (row a) j').natAbs) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j' : Fin n => (B (row a) j').natAbs) ≤ M :=
      Finset.le_sup (f := fun a' : Fin k => Finset.univ.sup (fun j' : Fin n => (B a' j').natAbs))
        (Finset.mem_univ (row a))
    exact le_trans h1 h2
  have hle_M : OMA.S_mo_281107.minimumRadius i LZ ≤ M :=
    Nat.sInf_le ⟨v, hv_li, fun a => ⟨hv_mem a, hv_bound a⟩⟩
  have hM_pow : M ≤ 2 ^ (1 * (i + Nat.log 2 M)) := by
    rw [one_mul]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0]
      exact Nat.zero_le _
    · have hlt : M < 2 ^ (Nat.log 2 M + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
      have hpow : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (i + Nat.log 2 M) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_of_lt (lt_of_lt_of_le hlt hpow)
  exact le_trans (Nat.sub_le _ _) (le_trans hle_M hM_pow)
