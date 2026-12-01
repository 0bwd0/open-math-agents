import OMAStatements.S_arxiv_2610_22629
import Mathlib
open OMA.S_arxiv_2610_22629
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := by
  intro K A _ _ _ ht br
  constructor
  · rintro ⟨alt, _, tr⟩
    have skew (x y : A) := alt (x+y)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at skew
    have eqn (x y : A) := tr 1 y x
    simp only [mul_one] at eqn
    have prod (x y : A) : br 1 (x*y) = x * br 1 y + y * br 1 x := by
      have h := eqn y x
      rw [mul_comm y x] at h
      have hz : (2:K) • (br 1 (x*y) - (x * br 1 y + y * br 1 x)) = 0 := by
        rw [two_smul]
        linear_combination -(eqn x y) - h - skew x y
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht)
    let D : Derivation K A A := ⟨br 1, alt 1, prod⟩
    refine ⟨D, ?_, ?_⟩
    · intro x y
      change br x y = x * br 1 y - y * br 1 x
      linear_combination -(eqn x y) - prod x y
    · intro E he
      apply Derivation.ext
      intro x
      change E x = br 1 x
      simpa using (he 1 x).symm
  · rintro ⟨D, h, _⟩
    refine ⟨fun x => by rw [h, sub_self], ?_, ?_⟩
    · intro x y z
      simp only [h, map_sub, D.leibniz, smul_eq_mul]
      ring
    · intro x y z
      simp only [h, D.leibniz, smul_eq_mul]
      ring