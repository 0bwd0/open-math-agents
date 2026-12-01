import OMAStatements.S_mo_421926

/-!
# Proof of mo-421926 (A coefficient of a quadratic-form theta series)
-/

namespace OMA.P_mo_421926

private lemma main_proof : OMA.S_mo_421926.reps.card = 8 ∧
    ∀ x y : ℤ, x ^ 2 + y ^ 2 = 5 → -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  refine ⟨by decide, fun x y hxy => ?_⟩
  have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end OMA.P_mo_421926

theorem OMA.solution : type_of% @OMA.S_mo_421926.main :=
  OMA.P_mo_421926.main_proof