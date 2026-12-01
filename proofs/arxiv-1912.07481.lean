import OMAStatements.S_arxiv_1912_07481
-- Credit: @Oceanswave

/-!
The anti-diagonal coupling matrix `A n` acts as a reversed first difference on vectors,
yielding both the zero-chain property of `A n ^ 2` (Proposition 3.1) and an exact
single-entry residual for `yhat n α` under `A n ^ 2 + α I`, from which uniqueness and the
Euclidean error bound (Lemma 3.3) follow by positive definiteness.
-/

open Matrix
open OMA.S_arxiv_1912_07481 (A q yhat e1)

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481.main := by
  have hAmul : ∀ (n : ℕ) (w : Fin n → ℝ) (i : Fin n),
      (A n *ᵥ w) i =
        w ⟨n - 1 - i.val, by have := i.isLt; omega⟩ -
          if h : 0 < i.val then w ⟨n - i.val, by have := i.isLt; omega⟩ else 0 := by
    intro n w i
    change ∑ j : Fin n, A n i j * w j = _
    unfold A
    let j₁ : Fin n := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]
      let j₂ : Fin n := ⟨n - i.val, by have := i.isLt; omega⟩
      have hne : j₂ ≠ j₁ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [j₁, j₂] at hv
        have := i.isLt
        omega
      have hj₂ : j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ hj₂]
      have h1 : (if i.val + j₁.val + 1 = n then (1 : ℝ) else if i.val + j₁.val = n then -1 else 0) *
          w j₁ = w j₁ := by
        rw [if_pos (by dsimp only [j₁]; have := i.isLt; omega), one_mul]
      have h2 : (if i.val + j₂.val + 1 = n then (1 : ℝ) else if i.val + j₂.val = n then -1 else 0) *
          w j₂ = -w j₂ := by
        rw [if_neg (by dsimp only [j₂]; have := i.isLt; omega),
          if_pos (by dsimp only [j₂]; have := i.isLt; omega), neg_one_mul]
      have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂,
          (if i.val + j.val + 1 = n then (1 : ℝ) else if i.val + j.val = n then -1 else 0) *
            w j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne2 : j ≠ j₂ := Finset.ne_of_mem_erase hj
        have hne1 : j ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hv1 : i.val + j.val + 1 ≠ n := fun heq =>
          hne1 (Fin.ext (by dsimp only [j₁]; have := i.isLt; omega))
        have hv2 : i.val + j.val ≠ n := fun heq =>
          hne2 (Fin.ext (by dsimp only [j₂]; have := i.isLt; omega))
        rw [if_neg hv1, if_neg hv2, zero_mul]
      rw [h1, h2, hrest, add_zero, sub_eq_add_neg]
    · rw [dif_neg hi, sub_zero]
      rw [Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ j₁)]
      · rw [if_pos (by dsimp only [j₁]; have := i.isLt; omega), one_mul]
      · intro j _ hne1
        have hv1 : i.val + j.val + 1 ≠ n := fun heq =>
          hne1 (Fin.ext (by dsimp only [j₁]; have := i.isLt; omega))
        have hv2 : i.val + j.val ≠ n := by have := j.isLt; omega
        rw [if_neg hv1, if_neg hv2, zero_mul]
  constructor
  · intro n k v hk _ hv i hi
    have hAv : ∀ m : Fin n, m.val + k < n → (A n *ᵥ v) m = 0 := by
      intro m hm
      rw [hAmul, hv ⟨n - 1 - m.val, by have := m.isLt; omega⟩ (by dsimp only; omega)]
      by_cases hm0 : 0 < m.val
      · rw [dif_pos hm0, hv ⟨n - m.val, by have := m.isLt; omega⟩ (by dsimp only; omega), sub_self]
      · rw [dif_neg hm0, sub_self]
    rw [sq, ← Matrix.mulVec_mulVec, hAmul, dif_pos (by omega)]
    rw [hAv ⟨n - 1 - i.val, by have := i.isLt; omega⟩ (by dsimp only; have := i.isLt; omega),
      hAv ⟨n - i.val, by have := i.isLt; omega⟩ (by dsimp only; have := i.isLt; omega), sub_self]
  · intro n α hn hα
    let s : ℝ := Real.sqrt ((2 + α) ^ 2 - 4)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = (2 + α) ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hs_lt : s < 2 + α := by nlinarith
    have hs_gt : α < s := by nlinarith
    have hq_pos : 0 < q α := by unfold q; change 0 < ((2 + α) - s) / 2; linarith
    have hq_lt : q α < 1 := by unfold q; change ((2 + α) - s) / 2 < 1; linarith
    have hq_eq : 1 - (2 + α) * q α + q α ^ 2 = 0 := by
      unfold q
      change 1 - (2 + α) * (((2 + α) - s) / 2) + (((2 + α) - s) / 2) ^ 2 = 0
      linear_combination hs2 / 4
    have hq_min : ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t := by
      intro t ht
      have hfac : (2 * t - (2 + α) - s) * (2 * t - (2 + α) + s) = 0 := by
        linear_combination 4 * ht - hs2
      unfold q
      change ((2 + α) - s) / 2 ≤ t
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    have hq_ne : 1 - q α ≠ 0 := by linarith
    have hAsymm : (A n)ᵀ = A n := by
      ext i j
      rw [Matrix.transpose_apply]
      unfold A
      simp only [add_comm j.val i.val]
    let M : Matrix (Fin n) (Fin n) ℝ := A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hpd : ∀ x : Fin n → ℝ, α * ∑ i : Fin n, x i ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
      intro x
      have hquad : x ⬝ᵥ (M *ᵥ x) =
          (A n *ᵥ x) ⬝ᵥ (A n *ᵥ x) + α * ∑ i : Fin n, x i ^ 2 := by
        have hxx : x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 :=
          Finset.sum_congr rfl fun i _ => (sq (x i)).symm
        dsimp only [M]
        rw [Matrix.add_mulVec, dotProduct_add, sq, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hxx]
      have hnn : 0 ≤ (A n *ᵥ x) ⬝ᵥ (A n *ᵥ x) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      linarith
    have hinj : Function.Injective M.mulVecLin := by
      intro x z hxz
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hxz
      have hd0 : M *ᵥ (x - z) = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hxz
      have hle : α * ∑ i : Fin n, (x - z) i ^ 2 ≤ 0 := by
        calc α * ∑ i : Fin n, (x - z) i ^ 2 ≤ (x - z) ⬝ᵥ (M *ᵥ (x - z)) := hpd (x - z)
          _ = 0 := by rw [hd0, dotProduct_zero]
      have hsum0 : ∑ i : Fin n, (x - z) i ^ 2 = 0 :=
        le_antisymm (by nlinarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hpt : ∀ i : Fin n, (x - z) i ^ 2 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((x - z) j))).mp
          hsum0 i (Finset.mem_univ i)
      funext i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt i))
    have hsurj : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    rcases hsurj (e1 n) with ⟨y, hy⟩
    have hy' : M *ᵥ y = e1 n := by rwa [Matrix.mulVecLin_apply] at hy
    have hAyhat : ∀ m : Fin n,
        (A n *ᵥ yhat n α) m =
          if m.val = 0 then q α ^ n / (1 - q α) else q α ^ (n - m.val) := by
      intro m
      rw [hAmul]
      by_cases hm : m.val = 0
      · rw [if_pos hm, dif_neg (by omega), sub_zero]
        unfold yhat
        dsimp only
        rw [show n - 1 - m.val + 1 = n by omega]
      · rw [if_neg hm, dif_pos (by omega)]
        unfold yhat
        dsimp only
        have he1 : n - 1 - m.val + 1 = n - m.val := by have := m.isLt; omega
        rw [he1, pow_succ, ← sub_div]
        exact (div_eq_iff hq_ne).mpr (by ring)
    have hres : ∀ i : Fin n,
        (M *ᵥ yhat n α) i - e1 n i =
          if i.val + 1 = n then q α ^ (n + 1) / (1 - q α) else 0 := by
      intro i
      dsimp only [M]
      rw [Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAmul]
      simp_rw [hAyhat]
      by_cases hi0 : i.val = 0
      · by_cases hin : i.val + 1 = n
        · rw [dif_neg (by omega), sub_zero, if_pos (by omega), if_pos hin]
          unfold yhat e1
          have hqn : q α ^ n = q α := by rw [show n = 1 by omega, pow_one]
          have hqi : q α ^ (i.val + 1) = q α := by rw [hi0, zero_add, pow_one]
          have hqn1 : q α ^ (n + 1) = q α ^ 2 := by rw [show n + 1 = 2 by omega]
          rw [if_pos hi0, hqn, hqi, hqn1]
          apply mul_right_cancel₀ hq_ne
          rw [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hq_ne, div_mul_cancel₀ _ hq_ne]
          linear_combination -hq_eq
        · rw [dif_neg (by omega), sub_zero, if_neg (by omega), if_neg hin]
          unfold yhat e1
          rw [if_pos hi0, hi0, show n - (n - 1 - 0) = 1 by omega, zero_add, pow_one]
          apply mul_right_cancel₀ hq_ne
          rw [zero_mul, sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hq_ne]
          linear_combination -hq_eq
      · by_cases hin : i.val + 1 = n
        · rw [dif_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos hin]
          unfold yhat e1
          have hqn : q α ^ n = q α ^ i.val * q α := by rw [← pow_succ, hin]
          have hqn1 : q α ^ (n + 1) = q α ^ i.val * q α ^ 2 := by
            rw [pow_succ, hqn, mul_assoc, sq]
          have hni : n - (n - i.val) = i.val := by omega
          rw [if_neg hi0, sub_zero, hin, hni, hqn, hqn1]
          apply mul_right_cancel₀ hq_ne
          rw [add_mul, sub_mul, div_mul_cancel₀ _ hq_ne, mul_assoc, div_mul_cancel₀ _ hq_ne,
            div_mul_cancel₀ _ hq_ne]
          linear_combination -q α ^ i.val * hq_eq
        · rw [dif_pos (by omega), if_neg (by have := i.isLt; omega),
            if_neg (by have := i.isLt; omega), if_neg hin]
          unfold yhat e1
          rw [if_neg hi0, sub_zero,
            show n - (n - 1 - i.val) = i.val + 1 by have := i.isLt; omega,
            show n - (n - i.val) = i.val by have := i.isLt; omega, pow_succ]
          apply mul_right_cancel₀ hq_ne
          rw [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hq_ne]
          linear_combination -q α ^ i.val * hq_eq
    refine ⟨⟨hq_pos, hq_lt, hq_eq, hq_min⟩, y, hy',
      fun z hz => hinj (by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hz, hy']), ?_⟩
    let d : Fin n → ℝ := yhat n α - y
    let R : ℝ := q α ^ (n + 1) / (1 - q α)
    have hMd : ∀ i : Fin n, (M *ᵥ d) i = if i.val + 1 = n then R else 0 := by
      intro i
      dsimp only [d]
      rw [Matrix.mulVec_sub, Pi.sub_apply, hy']
      exact hres i
    let ilast : Fin n := ⟨n - 1, by omega⟩
    have hdot : d ⬝ᵥ (M *ᵥ d) = d ilast * R := by
      unfold dotProduct
      rw [Finset.sum_eq_single_of_mem ilast (Finset.mem_univ ilast)]
      · rw [hMd, if_pos (by dsimp only [ilast]; omega)]
      · intro i _ hne
        rw [hMd, if_neg (fun heq => hne (Fin.ext (by dsimp only [ilast]; omega))), mul_zero]
    have hpd_d : α * ∑ i : Fin n, d i ^ 2 ≤ d ilast * R := by
      rw [← hdot]
      exact hpd d
    have hlast_le : d ilast ^ 2 ≤ ∑ i : Fin n, d i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ ilast)
    have hS_nn : 0 ≤ ∑ i : Fin n, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hbound_sq : ∑ i : Fin n, d i ^ 2 ≤ (q α ^ (n + 1) / (α * (1 - q α))) ^ 2 := by
      have hReq : q α ^ (n + 1) / (α * (1 - q α)) = R / α := by
        dsimp only [R]
        rw [div_div, mul_comm α (1 - q α)]
      rw [hReq, div_pow, le_div_iff₀ (sq_pos_of_pos hα)]
      have hαS_nn : 0 ≤ α * ∑ i : Fin n, d i ^ 2 := mul_nonneg hα.le hS_nn
      have hsq_le : (α * ∑ i : Fin n, d i ^ 2) ^ 2 ≤ (d ilast * R) ^ 2 := by nlinarith
      have hRsq : (d ilast * R) ^ 2 ≤ (∑ i : Fin n, d i ^ 2) * R ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hlast_le (sq_nonneg R)
      rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
      · rw [← hS0, zero_mul]
        exact sq_nonneg R
      · have hmul : (∑ i : Fin n, d i ^ 2) * ((∑ i : Fin n, d i ^ 2) * α ^ 2) ≤
            (∑ i : Fin n, d i ^ 2) * R ^ 2 := by
          have heq : (∑ i : Fin n, d i ^ 2) * ((∑ i : Fin n, d i ^ 2) * α ^ 2) =
              (α * ∑ i : Fin n, d i ^ 2) ^ 2 := by ring
          linarith
        exact le_of_mul_le_mul_left hmul hSpos
    exact Real.sqrt_le_iff.mpr
      ⟨div_nonneg (pow_nonneg hq_pos.le _) (mul_nonneg hα.le (by linarith)), hbound_sq⟩
