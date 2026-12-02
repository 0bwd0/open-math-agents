import OMAStatements.S_mo_311790

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro hp k hk v hv
    haveI := Fact.mk hp
    have hm : ∀ m : ℕ, ∀ i, v (i + m * k) = v i := by
      intro m
      induction m with
      | zero => intro i; simp
      | succ m ih =>
        intro i
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hv, ih]
    intro j
    have := hm (j * k⁻¹).val 0
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one, zero_add] at this
    exact this
  · intro h
    by_contra hnp
    obtain ⟨a, hadvd, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    have hk : ((a : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    let v : ZMod n → ℝ := fun i => if i.val % a = 0 then 1 else 0
    have hv : ∀ i, v (i + (a : ZMod n)) = v i := by
      intro i
      simp only [v]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt han, Nat.mod_mod_of_dvd _ hadvd,
        Nat.add_mod_right]
    have := h _ hk v hv 1
    simp only [v, ZMod.val_one, ZMod.val_zero, Nat.zero_mod, if_true] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 < a)] at this
    simp at this
