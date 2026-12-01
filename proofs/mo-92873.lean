import OMAStatements.S_mo_92873

theorem OMA.solution : type_of% @OMA.S_mo_92873.main := by
  constructor
  · intro n m anchor u v k B
    constructor
    · rintro ⟨x, hx_anchor, hx_lt, hx_sum⟩
      refine ⟨fun e => Nat.find (k.covers (x (v e) - x (u e))), ?_, ?_⟩
      · simpa [OMA.S_mo_92873.cost] using hx_sum
      · refine ⟨fun i => (x i : ℝ), by simp [hx_anchor], fun e => ?_⟩
        refine ⟨?_, fun r hr => ?_⟩
        · dsimp only
          have hle : x (u e) + 1 ≤ x (v e) := hx_lt e
          exact_mod_cast hle
        · dsimp only
          have hspec := Nat.find_spec (k.covers (x (v e) - x (u e)))
          rw [hr, WithTop.coe_lt_coe] at hspec
          have hlt_ceil : x (v e) - x (u e) < ⌈r⌉ := Int.lt_ceil.mpr hspec
          have hle_int : x (v e) ≤ x (u e) + (⌈r⌉ - 1) := by omega
          exact_mod_cast hle_int
    · rintro ⟨j, hj_sum, y, hy_anchor, hy_cond⟩
      refine ⟨fun i => ⌊y i⌋, by simp [hy_anchor], fun e => ?_, ?_⟩
      · dsimp only
        have h1 : y (u e) + ((1 : ℤ) : ℝ) ≤ y (v e) := by simpa using (hy_cond e).1
        have h2 : ⌊y (u e)⌋ + 1 ≤ ⌊y (v e)⌋ := by
          simpa [Int.floor_add_intCast] using Int.floor_mono h1
        omega
      · refine le_trans (Finset.sum_le_sum fun e _ => ?_) hj_sum
        unfold OMA.S_mo_92873.cost
        apply Nat.succ_le_succ
        apply Nat.find_le
        cases hcut : k.cutoff (j e) with
        | top => exact WithTop.coe_lt_top _
        | coe r =>
          dsimp only
          rw [WithTop.coe_lt_coe]
          have hle_r : y (v e) ≤ y (u e) + ((⌈r⌉ - 1 : ℤ) : ℝ) := (hy_cond e).2 r hcut
          have hle_fl : ⌊y (v e)⌋ ≤ ⌊y (u e)⌋ + (⌈r⌉ - 1) := by
            have hfl := Int.floor_mono hle_r
            rwa [Int.floor_add_intCast] at hfl
          exact Int.lt_ceil.mp (by omega)
  · let x : Fin 7 → ℝ := ![1, 1, 5 / 2, 4, 4, 11 / 2, 11 / 2]
    refine ⟨x, rfl, ?_, rfl, ?_, ?_⟩
    · simp only [OMA.S_mo_92873.exampleGaps, List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
    · intro h
      obtain ⟨z, hz⟩ := h 2
      have hz' : (z : ℝ) = 5 / 2 := by
        simpa [x] using hz.symm
      have h2z : (2 * z : ℤ) = 5 := by
        have : ((2 * z : ℤ) : ℝ) = ((5 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · intro y _ _
      have hx_sum : ((OMA.S_mo_92873.exampleGaps x).map
          (fun g => if g < 10 then 1 else 2)).sum = 6 := by
        simp only [OMA.S_mo_92873.exampleGaps, x, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      rw [hx_sum]
      simp only [OMA.S_mo_92873.exampleGaps, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have h1 : ∀ a : ℝ, 1 ≤ (if a < 10 then (1 : ℕ) else 2) := fun a => by
        split_ifs <;> omega
      linarith [h1 (y 2 - y 0), h1 (y 3 - y 2), h1 (y 5 - y 3),
        h1 (y 2 - y 1), h1 (y 4 - y 2), h1 (y 6 - y 4)]
