import OMAStatements.S_mo_455475
import Mathlib

open OMA.S_mo_455475

namespace OMA.P_mo_455475

/-- A primitive cube root of unity in a field satisfies `z ^ 2 + z + 1 = 0`. -/
lemma root_eq {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 3) : z ^ 2 + z + 1 = 0 := by
  have h3 : z ^ 3 = 1 := hz.pow_eq_one
  have h1 : z ≠ 1 := hz.ne_one (by norm_num)
  have h : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

/-- The explicit point on `x ^ 3 + y ^ 3 = 53 * z`, valid in any field of characteristic zero. -/
lemma point {K : Type*} [Field K] [CharZero K] {z : K} (h : z ^ 2 + z + 1 = 0) :
    ((35245697 / 10125882 : K) * z - 3491845 / 3375294) ^ 3 +
      ((-14721037 / 3375294 : K) * z - 381172 / 5062941) ^ 3 = 53 * z := by
  linear_combination
    ((-37641676609614671 / 922801376501316 : K) * z - 2044257639283091 / 1845602753002632) * h

end OMA.P_mo_455475

theorem OMA.solution : type_of% @OMA.S_mo_455475.main := by
  refine ⟨53, by norm_num, by norm_num, fun u hu => ?_⟩
  refine ⟨_, _, (OMA.P_mo_455475.point (OMA.P_mo_455475.root_eq hu)).trans ?_⟩
  norm_num
