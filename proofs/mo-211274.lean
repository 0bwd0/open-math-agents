import OMAStatements.S_mo_211274
import Mathlib

open OMA.S_mo_211274
open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  intro n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨fun A => A * A, ?_, ?_, ?_, ?_, ?_⟩
  · -- Not additive (hence nonlinear)
    intro hadd
    have h1 := hadd (1 : Matrix (Fin n) (Fin n) ℂ) 1
    simp only [mul_add, mul_one] at h1
    have hent := congrFun (congrFun h1 i0) i0
    simp only [Matrix.add_apply, Matrix.one_apply_eq] at hent
    norm_num at hent
  · -- Positive (1-positive)
    intro A hA
    have hH : Aᴴ = A := hA.isHermitian
    change (A * A).PosSemidef
    nth_rw 1 [← hH]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  · -- Hermiticity preserving (in fact *-preserving)
    intro A
    rw [Matrix.conjTranspose_mul]
  · -- Not scalar-valued (even on PSD matrices)
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => if i = i0 then 1 else 0)
    refine ⟨D, ?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      split_ifs <;> norm_num
    · intro c hc
      have h0 := congrFun (congrFun hc i0) i0
      have h1 := congrFun (congrFun hc i1) i1
      simp [D, hi01.symm] at h0 h1
      rw [← h1] at h0
      norm_num at h0
  · -- Not completely positive (not 2-positive)
    intro hcp
    let v1 : Fin 2 × Fin n → ℂ := fun p =>
      if (p.1 = 0 ∧ p.2 = i0) ∨ (p.1 = 1 ∧ p.2 = i1) then 1 else 0
    let v2 : Fin 2 × Fin n → ℂ := fun p =>
      if p.1 = 0 ∧ p.2 = i1 then 1 else if p.1 = 1 ∧ p.2 = i0 then 2 else 0
    let M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
      Matrix.vecMulVec v1 (star v1) + Matrix.vecMulVec v2 (star v2)
    have hM : M.PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star v1).add (Matrix.posSemidef_vecMulVec_self_star v2)
    have hQ : (amplify 2 (fun A => A * A) M).PosSemidef := hcp 2 M hM
    let x : Fin 2 × Fin n → ℂ := fun p =>
      if p = (0, i1) then 1 else if p = (1, i1) then -1 else 0
    have hnonneg : 0 ≤ RCLike.re (star x ⬝ᵥ (amplify 2 (fun A => A * A) M *ᵥ x)) :=
      hQ.re_dotProduct_nonneg x
    have hM_entry (b1 b2 : Fin 2) (a c : Fin n) :
        M (b1, a) (b2, c) = v1 (b1, a) * star (v1 (b2, c)) + v2 (b1, a) * star (v2 (b2, c)) := rfl
    have hQ00 : amplify 2 (fun A => A * A) M (0, i1) (0, i1) = 1 := by
      change ∑ c : Fin n, M (0, i1) (0, c) * M (0, c) (0, i1) = 1
      simp only [hM_entry]
      rw [Finset.sum_eq_single i1]
      · simp [v1, v2, hi01.symm]
      · intro c _ hc
        simp [v1, v2, hi01.symm, hc]
      · intro h; exact (h (Finset.mem_univ i1)).elim
    have hQ01 : amplify 2 (fun A => A * A) M (0, i1) (1, i1) = 2 := by
      change ∑ c : Fin n, M (0, i1) (1, c) * M (0, c) (1, i1) = 2
      simp only [hM_entry]
      rw [Finset.sum_eq_single i0]
      · simp [v1, v2, hi01, hi01.symm]
      · intro c _ hc
        simp [v1, v2, hi01.symm, hc]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    have hQ10 : amplify 2 (fun A => A * A) M (1, i1) (0, i1) = 2 := by
      change ∑ c : Fin n, M (1, i1) (0, c) * M (1, c) (0, i1) = 2
      simp only [hM_entry]
      rw [Finset.sum_eq_single i0]
      · simp [v1, v2, hi01, hi01.symm]
      · intro c _ hc
        simp [v1, v2, hi01.symm, hc]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    have hQ11 : amplify 2 (fun A => A * A) M (1, i1) (1, i1) = 1 := by
      change ∑ c : Fin n, M (1, i1) (1, c) * M (1, c) (1, i1) = 1
      simp only [hM_entry]
      rw [Finset.sum_eq_single i1]
      · simp [v1, v2, hi01.symm]
      · intro c _ hc
        simp [v1, v2, hi01.symm, hc]
      · intro h; exact (h (Finset.mem_univ i1)).elim
    have hmul (p : Fin 2 × Fin n) :
        (amplify 2 (fun A => A * A) M *ᵥ x) p =
          amplify 2 (fun A => A * A) M p (0, i1) - amplify 2 (fun A => A * A) M p (1, i1) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_add (0, i1) (1, i1)]
      · simp [x, sub_eq_add_neg]
      · simp
      · intro q _ ⟨hq0, hq1⟩
        simp [x, hq0, hq1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdot : star x ⬝ᵥ (amplify 2 (fun A => A * A) M *ᵥ x) = -2 := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_add (0, i1) (1, i1)]
      · simp [x, hmul, hQ00, hQ01, hQ10, hQ11]
        norm_num
      · simp
      · intro q _ ⟨hq0, hq1⟩
        simp [x, hq0, hq1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdot] at hnonneg
    norm_num at hnonneg
