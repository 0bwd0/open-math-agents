import OMAStatements.S_mo_211255
import Mathlib
open OMA.S_mo_211255 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_211255.main := by
  intro k inst
  classical
  have hs : Function.Surjective (principal k) := by
    intro q
    obtain ⟨f,rfl⟩ := (integral k).mkQ_surjective q
    let N := f.order.natAbs + 1
    let p := ∑ n ∈ Finset.range N, monomial n (f.coeff (-(n : ℤ)))
    refine ⟨p, ?_⟩
    apply (Submodule.Quotient.eq (integral k)).mpr
    intro i hi
    have hmon (n : ℕ) (a : k) : atInfinity k (monomial n a) = a • HahnSeries.single (-(n : ℤ)) 1 := by simp [atInfinity, Polynomial.lsum, Polynomial.sum_monomial_index]
    change ((atInfinity k p) - f).coeff i = 0
    simp only [HahnSeries.coeff_sub, sub_eq_zero, p, map_sum, hmon, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : (-i).toNat < N
    · rw [Finset.sum_eq_single_of_mem (-i).toNat (Finset.mem_range.mpr h)]
      · rw [show -(((-i).toNat : ℕ) : ℤ) = i by omega, if_pos rfl]
      · intro b hb hne
        simp [show i ≠ -(b : ℤ) by omega]
    · have hf : f.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by have hh := Int.le_natAbs (a := -f.order); rw [Int.natAbs_neg] at hh; dsimp [N] at h; omega)
      rw [hf]
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      simp [show i ≠ -(b : ℤ) by omega]
  refine ⟨hs, ?_⟩
  rw [LinearMap.range_eq_top.mpr hs]
  exact Module.finrank_zero_of_subsingleton
