import OMAStatements.S_arxiv_2610_22629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := by
  intro K A _ _ _ h2 br
  have two_cancel : ∀ w : A, 2 * w = 0 → w = 0 := by
    intro w hw
    have h : (algebraMap K A 2⁻¹) * (2 * w) = w := by
      rw [← mul_assoc, show (2:A) = algebraMap K A 2 from (map_ofNat (algebraMap K A) 2).symm, ← map_mul,
        inv_mul_cancel₀ h2, map_one, one_mul]
    rw [← h, hw, mul_zero]
  constructor
  · rintro ⟨halt, hjac, htl⟩
    have anti : ∀ x y, br x y = - br y x := by
      intro x y
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt] at h
      linear_combination h
    have key : ∀ z y, br z y = 2 * (z * br 1 y) - br 1 (z * y) := by
      intro z y
      have h := htl 1 y z
      simp only [mul_one] at h
      linear_combination -h
    have leib : ∀ a b, br 1 (a * b) = a * br 1 b + b * br 1 a := by
      intro a b
      have h1 := key a b
      have h2 := key b a
      have h3 := anti a b
      rw [mul_comm b a] at h2
      have : 2 * (br 1 (a * b) - (a * br 1 b + b * br 1 a)) = 0 := by
        linear_combination h1 + h2 - h3
      exact sub_eq_zero.mp (two_cancel _ this)
    let D : Derivation K A A :=
      { toLinearMap := br 1
        map_one_eq_zero' := halt 1
        leibniz' := by
          intro a b
          simp only [smul_eq_mul]
          exact leib a b }
    refine ⟨D, ?_, ?_⟩
    · intro x y
      show br x y = x * br 1 y - y * br 1 x
      have h := key x y
      rw [leib] at h
      linear_combination h
    · intro D' hD'
      ext y
      have h := hD' 1 y
      simp only [Derivation.map_one_eq_zero, mul_zero, one_mul, sub_zero] at h
      show D' y = br 1 y
      exact h.symm
  · rintro ⟨D, hD, -⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hD]
      ring
    · intro x y z
      simp only [hD, Derivation.leibniz, smul_eq_mul, map_sub]
      ring
    · intro x y z
      simp only [hD, Derivation.leibniz, smul_eq_mul]
      ring
