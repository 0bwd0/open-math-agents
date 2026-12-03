import OMAStatements.S_arxiv_2608_30571
import Mathlib

namespace OMA.S_arxiv_2608_30571

open Matrix

private lemma dot_mulVec_eq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma mulVec_dot_eq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin k → ℝ) (v : Fin m → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, dot_mulVec_eq, dotProduct_comm]

private lemma quad_form_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  intro U
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h3 : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    have hs' : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hs
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs'
  exact ⟨h1, h2, h3⟩

private theorem main_proof : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (b : Fin n → ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    (Finset.univ.filter fun i => hA.eigenvalues i < 0).card = 1 →
    b ≠ 0 →
    Set.range V.mulVec = {y | b ⬝ᵥ y = 0} →
    A * P * A = A → P * A * P = P → (A * P)ᵀ = A * P → (P * A)ᵀ = P * A →
    ((Vᵀ * A * V).PosSemidef ↔ (b ∈ Set.range A.mulVec ∧ b ⬝ᵥ (P *ᵥ b) ≤ 0)) := by
  intro n A hA b V P hcard hb hV hAPA _ _ _
  have hAT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  set lam : Fin n → ℝ := hA.eigenvalues
  obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.1 hcard
  have hlam_neg : lam i0 < 0 := by
    have : i0 ∈ Finset.univ.filter (fun i => lam i < 0) := by rw [hi0_eq]; simp
    exact (Finset.mem_filter.1 this).2
  have hlam_nonneg : ∀ i, i ≠ i0 → 0 ≤ lam i := by
    intro i hi
    by_contra hlt
    push Not at hlt
    have : i ∈ Finset.univ.filter (fun j => lam j < 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
    rw [hi0_eq, Finset.mem_singleton] at this
    exact hi this
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUUT, hUTU, hspec0⟩ := quad_form_eigen A hA
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := hspec0
  set c : Fin n → ℝ := Uᵀ *ᵥ b
  have hb_eq : b = U *ᵥ c := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  have hdot_coord : ∀ x : Fin n → ℝ, b ⬝ᵥ (U *ᵥ x) = c ⬝ᵥ x := by
    intro x
    rw [hb_eq, dot_mulVec_eq, Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
  have hquad_coord : ∀ x : Fin n → ℝ,
      (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ x)) = ∑ i : Fin n, lam i * x i ^ 2 := by
    intro x
    have h1 : A *ᵥ (U *ᵥ x) = U *ᵥ (Matrix.diagonal lam *ᵥ x) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [h1, dot_mulVec_eq, Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpsd_iff : (Vᵀ * A * V).PosSemidef ↔ ∀ x : Fin n → ℝ, c ⬝ᵥ x = 0 →
      0 ≤ ∑ i : Fin n, lam i * x i ^ 2 := by
    have hVAV_herm : (Vᵀ * A * V).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAT, Matrix.mul_assoc]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hquadV : ∀ u : Fin (n - 1) → ℝ,
        star u ⬝ᵥ ((Vᵀ * A * V) *ᵥ u) = (V *ᵥ u) ⬝ᵥ (A *ᵥ (V *ᵥ u)) := by
      intro u
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_eq, Matrix.transpose_transpose,
        ← Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨_, hnn⟩ x hx
      have hmem : U *ᵥ x ∈ Set.range V.mulVec := by
        rw [hV]; exact (hdot_coord x).trans hx
      rcases hmem with ⟨u, hu⟩
      have h0 := hnn u
      rw [hquadV u, hu, hquad_coord] at h0
      exact h0
    · intro hall
      refine ⟨hVAV_herm, fun u => ?_⟩
      rw [hquadV u]
      let x := Uᵀ *ᵥ (V *ᵥ u)
      have hUx : U *ᵥ x = V *ᵥ u := by
        dsimp only [x]; rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
      rw [← hUx, hquad_coord]
      apply hall x
      rw [← hdot_coord, hUx]
      have : V *ᵥ u ∈ Set.range V.mulVec := ⟨u, rfl⟩
      rw [hV] at this
      exact this
  rw [hpsd_iff]
  constructor
  · intro hall
    have hci0_ne : c i0 ≠ 0 := by
      intro h0
      let ei0 : Fin n → ℝ := Pi.single i0 1
      have hdot : c ⬝ᵥ ei0 = 0 := by
        simp [dotProduct, ei0, Pi.single_apply, h0]
      have hnn := hall ei0 hdot
      have hsum : (∑ i : Fin n, lam i * (ei0 i) ^ 2) = lam i0 := by
        rw [Finset.sum_eq_single i0]
        · simp [ei0]
        · intro i _ hi; simp [ei0, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum] at hnn
      linarith
    have hzero_c : ∀ j, lam j = 0 → c j = 0 := by
      intro j hj
      have hji0 : j ≠ i0 := fun h => by rw [h] at hj; linarith
      by_contra hcj
      let x : Fin n → ℝ := fun i => (if i = i0 then c j else 0) + (if i = j then -c i0 else 0)
      have hdot : c ⬝ᵥ x = 0 := by
        simp only [dotProduct, x, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hnn := hall x hdot
      have hsum : (∑ i : Fin n, lam i * x i ^ 2) = lam i0 * c j ^ 2 := by
        rw [Finset.sum_eq_single i0]
        · simp [x, hji0.symm]
        · intro i _ hi
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp [x, hi, hij]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum] at hnn
      have hneg : lam i0 * c j ^ 2 < 0 := mul_neg_of_neg_of_pos hlam_neg (sq_pos_of_ne_zero hcj)
      linarith
    let z0 : Fin n → ℝ := fun i => if lam i = 0 then 0 else c i / lam i
    let z : Fin n → ℝ := U *ᵥ z0
    have hAz : A *ᵥ z = b := by
      rw [hspec, hb_eq]
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      congr 1
      ext i
      simp only [Matrix.mulVec_diagonal, z0]
      by_cases h0 : lam i = 0
      · rw [if_pos h0, h0, zero_mul, hzero_c i h0]
      · rw [if_neg h0, mul_div_cancel₀ _ h0]
    refine ⟨⟨z, hAz⟩, ?_⟩
    have hPeq : b ⬝ᵥ (P *ᵥ b) = ∑ i : Fin n, lam i * z0 i ^ 2 := by
      calc b ⬝ᵥ (P *ᵥ b)
          = (A *ᵥ z) ⬝ᵥ (P *ᵥ (A *ᵥ z)) := by rw [hAz]
        _ = z ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ (A *ᵥ z))) := mulVec_dot_eq A z _
        _ = z ⬝ᵥ ((A * P * A) *ᵥ z) := by
            rw [hAT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = z ⬝ᵥ (A *ᵥ z) := by rw [hAPA]
        _ = ∑ i : Fin n, lam i * z0 i ^ 2 := hquad_coord z0
    rw [hPeq]
    let S : ℝ := ∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi =>
      mul_nonneg (hlam_nonneg i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
    have htot : (∑ i : Fin n, lam i * z0 i ^ 2) = c i0 ^ 2 / lam i0 + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      congr 1
      simp only [z0, if_neg hlam_neg.ne]
      field_simp [hlam_neg.ne]
    rw [htot]
    by_cases hS0 : S = 0
    · rw [hS0, add_zero]
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlam_neg.le
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      let x : Fin n → ℝ := fun i => if i = i0 then -S / c i0 else z0 i
      have hdot : c ⬝ᵥ x = 0 := by
        rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        simp only [x, ↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase i0, c i * (if i = i0 then -S / c i0 else z0 i) = S := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_neg (Finset.ne_of_mem_erase hi)]
          dsimp only [z0]
          by_cases h0 : lam i = 0
          · rw [if_pos h0, hzero_c i h0]; ring
          · rw [if_neg h0]; field_simp [h0]
        rw [hrest]
        field_simp [hci0_ne]
        ring
      have hnn := hall x hdot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hnn
      have hrest2 : ∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2 = S := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [x, if_neg (Finset.ne_of_mem_erase hi)]
      rw [hrest2] at hnn
      simp only [x, ↓reduceIte] at hnn
      have hmul : 0 ≤ (lam i0 * (-S / c i0) ^ 2 + S) * (c i0 ^ 2 / (S * (-lam i0))) :=
        mul_nonneg hnn (div_nonneg (sq_nonneg _) (mul_nonneg hS_pos.le (by linarith)))
      have hsimp : (lam i0 * (-S / c i0) ^ 2 + S) * (c i0 ^ 2 / (S * (-lam i0))) =
          -(c i0 ^ 2 / lam i0 + S) := by
        field_simp [hci0_ne, hS_pos.ne', hlam_neg.ne]
        ring
      linarith
  · rintro ⟨⟨z, hz⟩, hPneg⟩ x hx
    let z0 : Fin n → ℝ := Uᵀ *ᵥ z
    have hUz0 : U *ᵥ z0 = z := by
      dsimp only [z0]; rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
    have hc_eq : ∀ i, c i = lam i * z0 i := by
      have h1 : Matrix.diagonal lam *ᵥ z0 = c := by
        have h2 : U *ᵥ (Matrix.diagonal lam *ᵥ z0) = U *ᵥ c := by
          calc U *ᵥ (Matrix.diagonal lam *ᵥ z0)
              = (U * Matrix.diagonal lam * (Uᵀ * U)) *ᵥ z0 := by
                  rw [hUTU, Matrix.mul_one, Matrix.mulVec_mulVec]
            _ = ((U * Matrix.diagonal lam * Uᵀ) * U) *ᵥ z0 := by
                  simp only [Matrix.mul_assoc]
            _ = A *ᵥ z := by rw [← hspec, ← Matrix.mulVec_mulVec, hUz0]
            _ = U *ᵥ c := by rw [hz, hb_eq]
        have h3 := congrArg (Uᵀ.mulVec) h2
        calc Matrix.diagonal lam *ᵥ z0
            = (Uᵀ * U) *ᵥ (Matrix.diagonal lam *ᵥ z0) := by rw [hUTU, Matrix.one_mulVec]
          _ = Uᵀ *ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ z0)) := by rw [← Matrix.mulVec_mulVec]
          _ = Uᵀ *ᵥ (U *ᵥ c) := h3
          _ = (Uᵀ * U) *ᵥ c := by rw [Matrix.mulVec_mulVec]
          _ = c := by rw [hUTU, Matrix.one_mulVec]
      intro i
      have := congrFun h1 i
      simpa [Matrix.mulVec_diagonal] using this.symm
    have hzAz : ∑ i : Fin n, lam i * z0 i ^ 2 ≤ 0 := by
      have hPeq : b ⬝ᵥ (P *ᵥ b) = ∑ i : Fin n, lam i * z0 i ^ 2 := by
        calc b ⬝ᵥ (P *ᵥ b)
            = (A *ᵥ z) ⬝ᵥ (P *ᵥ (A *ᵥ z)) := by rw [hz]
          _ = z ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ (A *ᵥ z))) := mulVec_dot_eq A z _
          _ = z ⬝ᵥ ((A * P * A) *ᵥ z) := by
              rw [hAT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = z ⬝ᵥ (A *ᵥ z) := by rw [hAPA]
          _ = ∑ i : Fin n, lam i * z0 i ^ 2 := by rw [← hUz0, hquad_coord]
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hzAz
    have hzi0_ne : z0 i0 ≠ 0 := by
      intro h0
      rw [h0] at hzAz
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2 :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hlam_nonneg i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
      have hsum0 : ∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2 = 0 := by linarith
      have hc0 : c = 0 := by
        ext i
        rw [hc_eq i]
        by_cases hi : i = i0
        · subst hi; simp [h0]
        · have him : i ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
          have hterm0 : lam i * z0 i ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
              mul_nonneg (hlam_nonneg j (Finset.ne_of_mem_erase hj)) (sq_nonneg _))).1 hsum0 i him
          rcases mul_eq_zero.1 hterm0 with hl | hz2
          · simp [hl]
          · simp [sq_eq_zero_iff.1 hz2]
      apply hb
      rw [hb_eq, hc0, Matrix.mulVec_zero]
    have hdot_split : (-lam i0) * z0 i0 * x i0 =
        ∑ i ∈ Finset.univ.erase i0, lam i * z0 i * x i := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hx
      simp_rw [hc_eq] at hx
      linarith
    have hcs : (∑ i ∈ Finset.univ.erase i0, lam i * z0 i * x i) ^ 2 ≤
        (∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2) *
        (∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
        (fun i => Real.sqrt (lam i) * z0 i)
        (fun i => Real.sqrt (lam i) * x i)
      have hL : ∑ i ∈ Finset.univ.erase i0,
          (Real.sqrt (lam i) * z0 i) * (Real.sqrt (lam i) * x i) =
          ∑ i ∈ Finset.univ.erase i0, lam i * z0 i * x i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnn := hlam_nonneg i (Finset.ne_of_mem_erase hi)
        calc (Real.sqrt (lam i) * z0 i) * (Real.sqrt (lam i) * x i)
            = (Real.sqrt (lam i) * Real.sqrt (lam i)) * z0 i * x i := by ring
          _ = lam i * z0 i * x i := by rw [Real.mul_self_sqrt hnn]
      have hR1 : ∑ i ∈ Finset.univ.erase i0, (Real.sqrt (lam i) * z0 i) ^ 2 =
          ∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_pow, Real.sq_sqrt (hlam_nonneg i (Finset.ne_of_mem_erase hi))]
      have hR2 : ∑ i ∈ Finset.univ.erase i0, (Real.sqrt (lam i) * x i) ^ 2 =
          ∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_pow, Real.sq_sqrt (hlam_nonneg i (Finset.ne_of_mem_erase hi))]
      rw [hL, hR1, hR2] at h1
      exact h1
    rw [← hdot_split] at hcs
    have hsum_x_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hlam_nonneg i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
    have hbound : ((-lam i0) * z0 i0 * x i0) ^ 2 ≤
        ((-lam i0) * z0 i0 ^ 2) * (∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2) := by
      have hle : ∑ i ∈ Finset.univ.erase i0, lam i * z0 i ^ 2 ≤ (-lam i0) * z0 i0 ^ 2 := by
        linarith
      exact le_trans hcs (mul_le_mul_of_nonneg_right hle hsum_x_nn)
    have hpos : 0 < (-lam i0) * z0 i0 ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero hzi0_ne)
    have hfac : ((-lam i0) * z0 i0 ^ 2) * ((-lam i0) * x i0 ^ 2) ≤
        ((-lam i0) * z0 i0 ^ 2) * (∑ i ∈ Finset.univ.erase i0, lam i * x i ^ 2) := by
      have heq : ((-lam i0) * z0 i0 ^ 2) * ((-lam i0) * x i0 ^ 2) =
          ((-lam i0) * z0 i0 * x i0) ^ 2 := by ring
      rw [heq]
      exact hbound
    have hle_final := le_of_mul_le_mul_left hfac hpos
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    linarith

end OMA.S_arxiv_2608_30571

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main := OMA.S_arxiv_2608_30571.main_proof
