import OMAStatements.S_mo_360029
import Mathlib

private lemma neg_one_isSquare_of_card_sq {p : ℕ} {F : Type} [Field F] [Fintype F]
    (hp : p.Prime) (hcard : Fintype.card F = p ^ 2) :
    ∃ x : F, x ^ 2 = -1 := by
  classical
  have hcard_u : Fintype.card Fˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcard]
  rcases eq_or_ne p 2 with rfl | hp2
  · have h3 : Fintype.card Fˣ = 3 := by omega
    have hpow : (-1 : Fˣ) ^ 3 = 1 := by rw [← h3]; exact pow_card_eq_one
    have hsq : (-1 : Fˣ) ^ 2 = 1 := by simp
    have h1 : (-1 : Fˣ) = 1 := by
      have := hpow
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hsq, one_mul, pow_one] at this
      exact this
    refine ⟨1, ?_⟩
    have hval := congrArg Units.val h1
    simpa using hval.symm
  · have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have h4 : 4 ∣ Fintype.card Fˣ := by
      rw [hcard_u]
      have hge : 3 ≤ p := by
        have := hp.two_le
        omega
      have : p = 2 * (p / 2) + 1 := by omega
      refine ⟨(p / 2) * (p / 2 + 1), ?_⟩
      nlinarith
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card Fˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    obtain ⟨m, hm⟩ := h4
    have hm_pos : 0 < m := by
      have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
      omega
    let h : Fˣ := g ^ m
    have hh4 : (h ^ 2) ^ 2 = 1 := by
      dsimp only [h]
      rw [← pow_mul, ← pow_mul, show m * (2 * 2) = 4 * m from by ring, ← hm]
      exact pow_card_eq_one
    have hh2_ne : h ^ 2 ≠ 1 := by
      intro h1
      dsimp only [h] at h1
      rw [← pow_mul] at h1
      have hdvd : orderOf g ∣ m * 2 := orderOf_dvd_of_pow_eq_one h1
      rw [hord, hm] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hh2_eq : (h : F) ^ 2 = -1 := by
      have hval4 : ((h : F) ^ 2) ^ 2 = 1 := by
        have := congrArg Units.val hh4
        simpa using this
      have hval2_ne : (h : F) ^ 2 ≠ 1 := fun h1 =>
        hh2_ne (Units.ext (by simpa using h1))
      rcases sq_eq_one_iff.mp hval4 with hpos | hneg
      · exact absurd hpos hval2_ne
      · exact hneg
    exact ⟨(h : F), hh2_eq⟩

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ
  dsimp only
  change jacobiSum χ χ = _
  split_ifs with hsq
  · have hinv : χ = χ⁻¹ := eq_inv_of_mul_eq_one_left hsq
    have hJ : jacobiSum χ χ = -χ (-1) := by
      conv_lhs => rhs; rw [hinv]
      exact jacobiSum_nontrivial_inv hχ
    obtain ⟨x, hx⟩ := neg_one_isSquare_of_card_sq hp hcard
    have hneg1 : χ (-1) = 1 := by
      rw [← hx, sq, map_mul, ← MulChar.mul_apply, hsq]
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hx
        exact neg_ne_zero.mpr one_ne_zero hx.symm
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)
    rw [hJ, hneg1]
  · rw [sq]
    exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsq
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
