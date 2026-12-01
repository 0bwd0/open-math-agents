import OMAStatements.S_mo_449579

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_449579.main := by
  intro V _ G p hp h
  classical
  obtain ⟨H, hd, hmax⟩ := exists_isTuranMaximal (V := V) hp
  letI : DecidableRel H.Adj := hd
  have he := hmax.2 h
  have hi := ((isTuranMaximal_iff_nonempty_iso_turanGraph hp).mp hmax).some.card_edgeFinset_eq
  rw [hi] at he
  have hb := (Nat.mul_le_mul_left (2*p) he).trans
    (mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := p))
  have hc := (show ((2*p*G.edgeFinset.card : ℕ) : ℝ) ≤
      (((p-1)*Fintype.card V^2 : ℕ) : ℝ) by exact_mod_cast hb)
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at hc
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    (G.edgeSet.ncard : ℝ) ≤ ((p : ℝ)-1) * (Fintype.card V : ℝ)^2 / (2*p) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hc)
    _ = _ := by field_simp <;> ring
