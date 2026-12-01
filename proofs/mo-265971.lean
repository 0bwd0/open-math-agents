import OMAStatements.S_mo_265971
import Mathlib
open Matrix OMA.S_mo_265971
private theorem diag_shape {n} (μ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (i : I n) : shape μ R i i = μ := by
  cases i <;> simp [shape, Matrix.fromBlocks]
private theorem extract {n} (μ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (hr : Rᵀ * R = 1) :
    let K := shape μ R; let S := candidate K μ; Sᵀ * S = 1 ∧ K = shape μ S := by
  dsimp only
  by_cases h : Real.sqrt (μ^2-1) = 0
  · simp [candidate, shape, h]
  · have hc : candidate (shape μ R) μ = R := by
      unfold candidate
      rw [if_neg h]
      change _ • (Real.sqrt (μ^2-1) • R) = R
      rw [smul_smul, inv_mul_cancel₀ h, one_smul]
    rw [hc]
    exact ⟨hr,rfl⟩
private theorem small {n} (B : Mat n ℝ) (hd : (OMA.S_mo_265971.gram B).det = 1) (W : Mat n ℤ) (μ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (hk : moved B W = shape μ R) (i j : I n) : |W i j| ≤ (bound B μ : ℤ) := by
  let X := B * W.map (Int.cast : ℤ → ℝ)
  have hs : ∑ k, (X k j)^2 = μ := by
    have hh := congrFun (congrFun hk j) j
    rw [diag_shape] at hh
    change (Xᵀ * X) j j = μ at hh
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using hh
  have hx (k : I n) : |X k j| ≤ Real.sqrt μ := by
    have hle : (X k j)^2 ≤ μ := hs ▸ Finset.single_le_sum (f := fun l => (X l j)^2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    exact (Real.sqrt_sq_eq_abs (X k j)) ▸ Real.sqrt_le_sqrt hle
  have hu : IsUnit B.det := by
    simp [OMA.S_mo_265971.gram, Matrix.det_mul] at hd
    apply isUnit_iff_ne_zero.mpr
    intro h
    simp [h] at hd
  have hinv : B⁻¹ * X = W.map (Int.cast : ℤ → ℝ) := by
    dsimp [X]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hu, Matrix.one_mul]
  have he := congrFun (congrFun hinv i) j
  change (∑ k, B⁻¹ i k * X k j) = (W i j : ℝ) at he
  have row (a : I n) : 0 ≤ ∑ k, |B⁻¹ a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : (∑ k, |B⁻¹ i k|) ≤ ∑ a, ∑ k, |B⁻¹ a k| := by
    exact Finset.single_le_sum (fun a _ => row a) (Finset.mem_univ i)
  have hh : |(W i j : ℝ)| ≤ (bound B μ : ℝ) := calc
    _ = |∑ k, B⁻¹ i k * X k j| := congrArg abs he.symm
    _ ≤ ∑ k, |B⁻¹ i k * X k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |B⁻¹ i k| * Real.sqrt μ := Finset.sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a, ∑ k, |B⁻¹ a k|) * Real.sqrt μ := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
    _ ≤ _ := Nat.le_ceil _
  apply (Int.cast_le (R := ℝ)).mp
  simpa only [Int.cast_abs,Int.cast_natCast] using hh

theorem OMA.solution : type_of% @OMA.S_mo_265971.main := by
  intro n hn B hd μ hm
  constructor
  · rintro ⟨W,R,hw,hr,hk⟩
    let N := bound B μ
    have hb (i j : I n) : -(N : ℤ) ≤ W i j ∧ W i j ≤ (N : ℤ) := abs_le.mp (small B hd W μ R hk i j)
    let F : Mat n (Fin (2*N+1)) := fun i j => ⟨(W i j + (N : ℤ)).toNat, by have := hb i j; omega⟩
    refine ⟨F, ?_⟩
    have he : decode F = W := by
      ext i j
      change ((W i j + (N : ℤ)).toNat : ℤ) - N = W i j
      have := hb i j
      omega
    dsimp only
    rw [he, hk]
    exact ⟨hw,extract μ R hr⟩
  · rintro ⟨F,hF⟩
    exact ⟨decode F, candidate (moved B (decode F)) μ, hF⟩
