import OMAStatements.S_mo_418417
import Mathlib
open OMA.S_mo_418417
private abbrev sg := @Equiv.Perm.sign (Fin 3) _ _
theorem OMA.solution : type_of% @OMA.S_mo_418417.main := by
  classical
  constructor
  · intro A _ M p
    let F := fun s : P => sg s • ∑ r : P, word M s r
    constructor
    · unfold detLike
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft p) (fun s => sg p • F s)]
      apply Finset.sum_congr rfl
      intro s _
      change _ = sg p • sg (p*s) • ∑ r : P, word M (p*s) r
      rw [map_mul, ← mul_smul, ← mul_assoc, Int.units_mul_self, one_mul]
      rfl
    · unfold detLike
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight p⁻¹) (fun s => sg p • F s)]
      apply Finset.sum_congr rfl
      intro s _
      change _ = sg p • sg (s*p⁻¹) • ∑ r : P, word M (s*p⁻¹) r
      rw [map_mul, Equiv.Perm.sign_inv, ← mul_smul, mul_left_comm, Int.units_mul_self, mul_one]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft p) (word M (s*p⁻¹))]
      apply Finset.sum_congr rfl
      intro r _
      simp [word, Equiv.Perm.mul_apply]
  · intro R _ M
    rw [detLike, Matrix.det_apply, ← Finset.sum_nsmul]
    apply Finset.sum_congr rfl
    intro s _
    have h (r : P) : word M s r = 2 • ∏ i, M (s i) i := by
      rw [← Equiv.prod_comp r (fun i => M (s i) i), Fin.prod_univ_three]
      simp [word, mul_assoc, two_mul]
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, ← mul_smul]
    have hc : Fintype.card P = 6 := by norm_num [P, Fintype.card_perm, Nat.factorial]
    rw [hc, smul_comm]
    rfl