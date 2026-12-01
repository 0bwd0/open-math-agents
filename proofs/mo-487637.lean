import OMAStatements.S_mo_487637

/-!
Proof of `OMA.S_mo_487637.main`: no automorphism `g` of `PSL₂(K)` (with `K` algebraically closed)
has trivial fixed-point subgroup and surjective commutator-like map `A ↦ g A * A⁻¹`.

Proof:
1. Choose a standard involution `t₀ ∈ PSL₂(K)` (`t₀^2 = 1`, `t₀ ≠ 1`) — `[[1, 1], [0, 1]]` when
   `char K = 2`, and `[[i, 0], [0, -i]]` (`i^2 = -1`) when `char K ≠ 2`.
2. Show every involution `x ∈ PSL₂(K)` (`x^2 = 1`, `x ≠ 1`) is conjugate to `t₀` in `PSL₂(K)` via
   explicit `2×2` matrices in `SL₂(K)`.
3. Then `g t₀` is also an involution, hence `g t₀ = c * t₀ * c⁻¹` for some `c`. Writing
   `c = g a * a⁻¹` gives `g (a⁻¹ * t₀ * a) = a⁻¹ * t₀ * a`, so `a⁻¹ * t₀ * a = 1`, contradicting
   `t₀ ≠ 1`.
-/

namespace OMA.P_mo_487637

private abbrev SL2 (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

private def mkSL {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) : SL2 K :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

@[local simp] private lemma mkSL_00 {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    (mkSL a b c d h).1 0 0 = a := rfl
@[local simp] private lemma mkSL_01 {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    (mkSL a b c d h).1 0 1 = b := rfl
@[local simp] private lemma mkSL_10 {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    (mkSL a b c d h).1 1 0 = c := rfl
@[local simp] private lemma mkSL_11 {K : Type} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    (mkSL a b c d h).1 1 1 = d := rfl

@[local simp] private lemma sl_one_00 {K : Type} [Field K] : (1 : SL2 K).1 0 0 = 1 := rfl
@[local simp] private lemma sl_one_01 {K : Type} [Field K] : (1 : SL2 K).1 0 1 = 0 := rfl
@[local simp] private lemma sl_one_10 {K : Type} [Field K] : (1 : SL2 K).1 1 0 = 0 := rfl
@[local simp] private lemma sl_one_11 {K : Type} [Field K] : (1 : SL2 K).1 1 1 = 1 := rfl

private lemma sl_ext {K : Type} [Field K] {M N : SL2 K}
    (h00 : M.1 0 0 = N.1 0 0) (h01 : M.1 0 1 = N.1 0 1)
    (h10 : M.1 1 0 = N.1 1 0) (h11 : M.1 1 1 = N.1 1 1) : M = N := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

@[local simp] private lemma mul_entry_00 {K : Type} [Field K] (M N : SL2 K) :
    (M * N).1 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[local simp] private lemma mul_entry_01 {K : Type} [Field K] (M N : SL2 K) :
    (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[local simp] private lemma mul_entry_10 {K : Type} [Field K] (M N : SL2 K) :
    (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[local simp] private lemma mul_entry_11 {K : Type} [Field K] (M N : SL2 K) :
    (M * N).1 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_sl {K : Type} [Field K] (M : SL2 K) :
    M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  have h := M.2
  rwa [Matrix.det_fin_two] at h

private lemma mem_center_sl2 {K : Type} [Field K] {Z : SL2 K}
    (hZ : Z ∈ Subgroup.center (SL2 K)) :
    Z = 1 ∨ Z = mkSL (-1) 0 0 (-1) (by ring) := by
  let E12 : SL2 K := mkSL 1 1 0 1 (by ring)
  let E21 : SL2 K := mkSL 1 0 1 1 (by ring)
  have h12 : Z * E12 = E12 * Z := (Subgroup.mem_center_iff.mp hZ E12).symm
  have h21 : Z * E21 = E21 * Z := (Subgroup.mem_center_iff.mp hZ E21).symm
  have h10 : Z.1 1 0 = 0 := by
    have h := congrArg (fun M : SL2 K => M.1 0 0) h12
    simp [E12] at h
    exact h
  have h01 : Z.1 0 1 = 0 := by
    have h := congrArg (fun M : SL2 K => M.1 0 0) h21
    simp [E21] at h
    exact h
  have hdiag : Z.1 0 0 = Z.1 1 1 := by
    have h := congrArg (fun M : SL2 K => M.1 0 1) h12
    simp [E12] at h
    linear_combination h
  have hdet := det_sl Z
  rw [h10, h01, ← hdiag] at hdet
  have hsq : Z.1 0 0 ^ 2 = 1 := by linear_combination hdet
  rcases sq_eq_one_iff.mp hsq with hd1 | hd1
  · left
    apply sl_ext <;> simp [hd1, ← hdiag, h01, h10]
  · right
    apply sl_ext <;> simp [hd1, ← hdiag, h01, h10]

private lemma exists_sqrt_of_algClosed {K : Type} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 2 = c := by
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hp_deg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      dsimp [p]
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact ⟨r, hr⟩

private lemma exists_involution_and_all_conj {K : Type} [Field K] [IsAlgClosed K] :
    ∃ t₀ : SL2 K ⧸ Subgroup.center (SL2 K),
      t₀ ≠ 1 ∧ t₀ ^ 2 = 1 ∧
      ∀ x : SL2 K ⧸ Subgroup.center (SL2 K), x ≠ 1 → x ^ 2 = 1 →
        ∃ P : SL2 K ⧸ Subgroup.center (SL2 K), P⁻¹ * x * P = t₀ := by
  by_cases h2 : (2 : K) = 0
  · let T0 : SL2 K := mkSL 1 1 0 1 (by ring)
    refine ⟨QuotientGroup.mk T0, ?_, ?_, ?_⟩
    · intro hq
      rw [QuotientGroup.eq_one_iff] at hq
      rcases mem_center_sl2 hq with h | h
      · have h01 := congrArg (fun M : SL2 K => M.1 0 1) h
        simp [T0] at h01
      · have h01 := congrArg (fun M : SL2 K => M.1 0 1) h
        simp [T0] at h01
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hsq : T0 ^ 2 = 1 := by
        rw [sq]
        apply sl_ext <;> simp [T0]
        calc (1 : K) + 1 = 2 := by ring
          _ = 0 := h2
      rw [hsq]
      exact Subgroup.one_mem _
    · intro x hx1 hx2
      obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx2
      have hM_ne1 : M ≠ 1 := fun h => hx1 (by rw [h, QuotientGroup.mk_one])
      have hM2_eq1 : M ^ 2 = 1 := by
        rcases mem_center_sl2 hx2 with h | h
        · exact h
        · rw [h]
          apply sl_ext <;> simp
          · calc (-1 : K) = 1 - 2 := by ring
              _ = 1 - 0 := by rw [h2]
              _ = 1 := by ring
          · calc (-1 : K) = 1 - 2 := by ring
              _ = 1 - 0 := by rw [h2]
              _ = 1 := by ring
      set a := M.1 0 0
      set b := M.1 0 1
      set c := M.1 1 0
      set d := M.1 1 1
      have hdet : a * d - b * c = 1 := det_sl M
      have hM2_00 : a * a + b * c = 1 := by
        have h := congrArg (fun N : SL2 K => N.1 0 0) hM2_eq1
        rw [sq] at h
        simpa using h
      have hM2_01 : (a + d) * b = 0 := by
        have h := congrArg (fun N : SL2 K => N.1 0 1) hM2_eq1
        rw [sq] at h
        simp only [mul_entry_01, sl_one_01] at h
        linear_combination h
      have hM2_10 : (a + d) * c = 0 := by
        have h := congrArg (fun N : SL2 K => N.1 1 0) hM2_eq1
        rw [sq] at h
        simp only [mul_entry_10, sl_one_10] at h
        linear_combination h
      have had : a + d = 0 := by
        by_contra hne
        have hb0 : b = 0 := (mul_eq_zero.mp hM2_01).resolve_left hne
        have hc0 : c = 0 := (mul_eq_zero.mp hM2_10).resolve_left hne
        have ha2 : a ^ 2 = 1 := by
          rw [sq]; linear_combination hM2_00 - c * hb0
        have had_sum : a * (a + d) = 0 := by
          calc a * (a + d) = (a * a + b * c) + (a * d - b * c) := by ring
            _ = 1 + 1 := by rw [hM2_00, hdet]
            _ = 2 := by ring
            _ = 0 := h2
        have ha0 : a = 0 := (mul_eq_zero.mp had_sum).resolve_right hne
        rw [ha0, zero_pow (by decide)] at ha2
        exact zero_ne_one ha2
      have hd_eq : d = a := by
        calc d = d + 2 * a := by rw [h2, zero_mul, add_zero]
          _ = (a + d) + a := by ring
          _ = a := by rw [had, zero_add]
      have ha2bc : a ^ 2 + b * c = 1 := by rw [sq]; exact hM2_00
      by_cases hc0 : c = 0
      · have ha2 : a ^ 2 = 1 := by linear_combination ha2bc - b * hc0
        have ha1 : a = 1 := by
          have hsq0 : (a - 1) ^ 2 = 0 := by
            calc (a - 1) ^ 2 = a ^ 2 - 2 * a + 1 := by ring
              _ = 1 - 0 * a + 1 := by rw [ha2, h2]
              _ = 2 := by ring
              _ = 0 := h2
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hb0 : b ≠ 0 := by
          intro hb
          apply hM_ne1
          apply sl_ext <;> simp [a, b, c, d, ha1, hd_eq, hb, hc0]
        obtain ⟨β, hβ⟩ := exists_sqrt_of_algClosed b
        have hβ0 : β ≠ 0 := fun h => hb0 (by rw [← hβ, h, zero_pow (by decide)])
        let P : SL2 K := mkSL β 0 0 β⁻¹ (by field_simp; ring)
        refine ⟨QuotientGroup.mk P, ?_⟩
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        congr 1
        rw [mul_assoc, inv_mul_eq_iff_eq_mul]
        apply sl_ext <;> simp [P, T0, a, c, d, ha1, hd_eq, hc0]
        calc b * β⁻¹ = β ^ 2 * β⁻¹ := by rw [hβ]
          _ = β := by field_simp
      · obtain ⟨α, hα⟩ := exists_sqrt_of_algClosed c⁻¹
        have hα0 : α ≠ 0 := fun h => inv_ne_zero hc0 (by rw [← hα, h, zero_pow (by decide)])
        have hαc : α ^ 2 * c = 1 := by rw [hα, inv_mul_cancel₀ hc0]
        have hdetP : (α * (a - 1)) * 0 - α * (α * c) = 1 := by
          calc (α * (a - 1)) * 0 - α * (α * c) = -(α ^ 2 * c) := by ring
            _ = -1 := by rw [hαc]
            _ = 1 - 2 := by ring
            _ = 1 - 0 := by rw [h2]
            _ = 1 := by ring
        let P : SL2 K := mkSL (α * (a - 1)) α (α * c) 0 hdetP
        refine ⟨QuotientGroup.mk P, ?_⟩
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        congr 1
        rw [mul_assoc, inv_mul_eq_iff_eq_mul]
        apply sl_ext <;> simp [P, T0, a, c]
        · calc a * (α * (a - 1)) + b * (α * c) = α * ((a ^ 2 + b * c) - a) := by ring
            _ = α * (1 - a) := by rw [ha2bc]
            _ = α * (a - 1) + α * (2 * (1 - a)) := by ring
            _ = α * (a - 1) := by rw [h2]; ring
        · ring
        · calc c * (α * (a - 1)) + d * (α * c) = α * c * ((a + d) - 1) := by ring
            _ = α * c * (0 - 1) := by rw [had]
            _ = α * c * (1 - 2) := by ring
            _ = α * c := by rw [h2]; ring
        · ring
  · obtain ⟨i, hi⟩ := exists_sqrt_of_algClosed (-1 : K)
    have hi0 : i ≠ 0 := fun h => by
      rw [h, zero_pow (by decide)] at hi
      exact neg_ne_zero.mpr one_ne_zero hi.symm
    let T1 : SL2 K := mkSL i 0 0 (-i) (by linear_combination -hi)
    refine ⟨QuotientGroup.mk T1, ?_, ?_, ?_⟩
    · intro hq
      rw [QuotientGroup.eq_one_iff] at hq
      rcases mem_center_sl2 hq with h | h
      · have h00 := congrArg (fun M : SL2 K => M.1 0 0) h
        simp [T1] at h00
        have h1 : (1 : K) ^ 2 = -1 := by
          calc (1 : K) ^ 2 = i ^ 2 := by rw [← h00]
            _ = -1 := hi
        have h2' : (2 : K) = 0 := by linear_combination h1
        exact h2 h2'
      · have h00 := congrArg (fun M : SL2 K => M.1 0 0) h
        simp [T1] at h00
        have h1 : (-1 : K) ^ 2 = -1 := by
          calc (-1 : K) ^ 2 = i ^ 2 := by rw [← h00]
            _ = -1 := hi
        have h2' : (2 : K) = 0 := by linear_combination h1
        exact h2 h2'
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hsq : T1 ^ 2 = mkSL (-1) 0 0 (-1) (by ring) := by
        rw [sq]
        apply sl_ext <;> simp [T1]
        · exact (sq i).symm.trans hi
        · exact (sq i).symm.trans hi
      rw [hsq, Subgroup.mem_center_iff]
      intro N
      apply sl_ext <;> simp <;> ring
    · intro x hx1 hx2
      obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx2
      set a := M.1 0 0
      set b := M.1 0 1
      set c := M.1 1 0
      set d := M.1 1 1
      have hdet : a * d - b * c = 1 := det_sl M
      have hM2_neg1 : M ^ 2 = mkSL (-1) 0 0 (-1) (by ring) := by
        rcases mem_center_sl2 hx2 with hM2 | hM2
        · exfalso
          have h00 := congrArg (fun N : SL2 K => N.1 0 0) hM2
          have h01 := congrArg (fun N : SL2 K => N.1 0 1) hM2
          have h10 := congrArg (fun N : SL2 K => N.1 1 0) hM2
          have h11 := congrArg (fun N : SL2 K => N.1 1 1) hM2
          rw [sq] at h00 h01 h10 h11
          simp only [mul_entry_00, mul_entry_01, mul_entry_10, mul_entry_11,
            sl_one_00, sl_one_01, sl_one_10, sl_one_11] at h00 h01 h10 h11
          have had0 : a + d ≠ 0 := by
            intro had
            have ha2 : a ^ 2 + b * c = 1 := by rw [sq]; exact h00
            have hd_eq : d = -a := eq_neg_of_add_eq_zero_right had
            have hdet' : -a ^ 2 - b * c = 1 := by rw [hd_eq] at hdet; linear_combination hdet
            exact h2 (by linear_combination -(ha2 + hdet'))
          have hb0 : b = 0 := by
            have : (a + d) * b = 0 := by linear_combination h01
            exact (mul_eq_zero.mp this).resolve_left had0
          have hc0 : c = 0 := by
            have : (a + d) * c = 0 := by linear_combination h10
            exact (mul_eq_zero.mp this).resolve_left had0
          have ha2 : a ^ 2 = 1 := by rw [sq]; linear_combination h00 - c * hb0
          have hd_eq : d = a := by
            have h1 : a * d = 1 := by linear_combination hdet + c * hb0
            have h2' : a * a = 1 := by linear_combination ha2
            exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at h2'; exact zero_ne_one h2')
              (h1.trans h2'.symm)
          apply hx1
          rw [QuotientGroup.eq_one_iff]
          rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
          · have hM1 : M = 1 := sl_ext ha1 hb0 hc0 (hd_eq.trans ha1)
            rw [hM1]; exact Subgroup.one_mem _
          · have hMneg1 : M = mkSL (-1) 0 0 (-1) (by ring) :=
              sl_ext ha1 hb0 hc0 (hd_eq.trans ha1)
            rw [hMneg1, Subgroup.mem_center_iff]
            intro N
            apply sl_ext <;> simp <;> ring
        · exact hM2
      have h00 := congrArg (fun N : SL2 K => N.1 0 0) hM2_neg1
      have h01 := congrArg (fun N : SL2 K => N.1 0 1) hM2_neg1
      have h10 := congrArg (fun N : SL2 K => N.1 1 0) hM2_neg1
      have h11 := congrArg (fun N : SL2 K => N.1 1 1) hM2_neg1
      rw [sq] at h00 h01 h10 h11
      simp only [mul_entry_00, mul_entry_01, mul_entry_10, mul_entry_11,
        mkSL_00, mkSL_01, mkSL_10, mkSL_11] at h00 h01 h10 h11
      have had : a + d = 0 := by
        have hch : (a + d) * a = 0 ∧ (a + d) * b = 0 := by
          refine ⟨?_, ?_⟩
          · linear_combination h00 + hdet
          · linear_combination h01
        by_contra had0
        have ha0 : a = 0 := (mul_eq_zero.mp hch.1).resolve_left had0
        have hb0 : b = 0 := (mul_eq_zero.mp hch.2).resolve_left had0
        rw [ha0, hb0] at hdet
        ring_nf at hdet
        exact zero_ne_one hdet
      have hd_eq : d = -a := eq_neg_of_add_eq_zero_right had
      have ha2bc : a ^ 2 + b * c = -1 := by
        rw [hd_eq] at hdet; linear_combination -hdet
      by_cases hc0 : c = 0
      · have ha2 : a ^ 2 = -1 := by linear_combination ha2bc - b * hc0
        have hsq_ai : (a - i) * (a + i) = 0 := by linear_combination ha2 - hi
        rcases mul_eq_zero.mp hsq_ai with hai | hai
        · have ha_eq : a = i := sub_eq_zero.mp hai
          let P : SL2 K := mkSL 1 (-b / (2 * i)) 0 1 (by ring)
          refine ⟨QuotientGroup.mk P, ?_⟩
          rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
          congr 1
          rw [mul_assoc, inv_mul_eq_iff_eq_mul]
          apply sl_ext <;> simp [P, T1, a, b, c, d, ha_eq, hd_eq, hc0]
          field_simp; ring
        · have ha_eq : a = -i := eq_neg_of_add_eq_zero_left hai
          let P : SL2 K := mkSL (b / (2 * i)) (-1) 1 0 (by ring)
          refine ⟨QuotientGroup.mk P, ?_⟩
          rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
          congr 1
          rw [mul_assoc, inv_mul_eq_iff_eq_mul]
          apply sl_ext <;> simp [P, T1, a, b, c, d, ha_eq, hd_eq, hc0]
          field_simp; ring
      · have hdetP : (a + i) * (1 / (2 * i)) - ((a - i) / (2 * i * c)) * c = 1 := by
          field_simp; ring
        let P : SL2 K := mkSL (a + i) ((a - i) / (2 * i * c)) c (1 / (2 * i)) hdetP
        refine ⟨QuotientGroup.mk P, ?_⟩
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        congr 1
        rw [mul_assoc, inv_mul_eq_iff_eq_mul]
        have hd' : M.1 1 1 = -M.1 0 0 := hd_eq
        have ha2bc' : M.1 0 0 ^ 2 + M.1 0 1 * M.1 1 0 = -1 := ha2bc
        apply sl_ext <;> simp [P, T1]
        · change M.1 0 0 * (M.1 0 0 + i) + M.1 0 1 * M.1 1 0 = (M.1 0 0 + i) * i
          linear_combination ha2bc' - hi
        · field_simp
          dsimp only [a, b, c]
          linear_combination ha2bc' - hi
        · rw [hd']; ring
        · rw [hd']; field_simp; ring

private theorem main_proof : ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K ≠ 0 →
    ¬ ∃ g : (Matrix.SpecialLinearGroup (Fin 2) K ⧸
          Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) ≃*
        (Matrix.SpecialLinearGroup (Fin 2) K ⧸
          Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)),
      (∀ A, g A = A → A = 1) ∧ (∀ B, ∃ A, g A * A⁻¹ = B) := by
  intro K _ _ _ ⟨g, hg_fix, hg_surj⟩
  obtain ⟨t₀, ht₀_ne1, ht₀_sq, hconj⟩ := exists_involution_and_all_conj (K := K)
  have hgt_ne1 : g t₀ ≠ 1 := fun h => ht₀_ne1 (g.injective (by simpa using h))
  have hgt_sq : g t₀ ^ 2 = 1 := by rw [← map_pow, ht₀_sq, map_one]
  obtain ⟨P, hP⟩ := hconj (g t₀) hgt_ne1 hgt_sq
  have hgt_conj : g t₀ = P * t₀ * P⁻¹ := by
    calc g t₀ = P * (P⁻¹ * g t₀ * P) * P⁻¹ := by group
      _ = P * t₀ * P⁻¹ := by rw [hP]
  obtain ⟨A, hA⟩ := hg_surj P
  have hP_eq : P = g A * A⁻¹ := hA.symm
  have hfix : g (A⁻¹ * t₀ * A) = A⁻¹ * t₀ * A := by
    calc g (A⁻¹ * t₀ * A) = (g A)⁻¹ * g t₀ * g A := by simp [map_mul, map_inv]
      _ = (g A)⁻¹ * (P * t₀ * P⁻¹) * g A := by rw [hgt_conj]
      _ = (g A)⁻¹ * ((g A * A⁻¹) * t₀ * (g A * A⁻¹)⁻¹) * g A := by rw [hP_eq]
      _ = A⁻¹ * t₀ * A := by group
  have h1 := hg_fix (A⁻¹ * t₀ * A) hfix
  have ht1 : t₀ = 1 := by
    calc t₀ = A * (A⁻¹ * t₀ * A) * A⁻¹ := by group
      _ = A * 1 * A⁻¹ := by rw [h1]
      _ = 1 := by group
  exact ht₀_ne1 ht1

end OMA.P_mo_487637

theorem OMA.solution : type_of% @OMA.S_mo_487637.main :=
  OMA.P_mo_487637.main_proof
