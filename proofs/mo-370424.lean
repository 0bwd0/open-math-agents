import OMAStatements.S_mo_370424
import Mathlib
namespace W271B
open OMA.S_mo_370424

theorem period_transfer {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (f : Fin k → ι)
    (hf : Function.Bijective f) (M : Matrix ι ι ℤ) (t : ℕ)
    (h : IsPeriod (M.submatrix f f) t) : IsPeriod M t := by
  let φ := Matrix.reindexAlgEquiv ℤ ℤ (Equiv.ofBijective f hf).symm
  have hφ : ∀ A : Matrix ι ι ℤ, φ A = A.submatrix f f := fun A => rfl
  have key : ∀ s, (M ^ s = 1 ↔ (M.submatrix f f) ^ s = 1) := by
    intro s
    rw [← φ.injective.eq_iff, map_pow, map_one, hφ]
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, (key t).2 h1, fun s hs hst hs1 => h2 s hs hst ((key s).1 hs1)⟩

theorem cox_sub {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Bool) {k : ℕ}
    (f : Fin k → Ideals le) (hf : Function.Bijective f) :
    (Cox le).submatrix f f = -((C le).submatrix f f)⁻¹ * ((C le).submatrix f f).transpose := by
  have e1 : ((C le).submatrix f f)⁻¹ = (C le)⁻¹.submatrix f f :=
    Matrix.inv_submatrix_equiv (C le) (Equiv.ofBijective f hf) (Equiv.ofBijective f hf)
  rw [e1, Matrix.transpose_submatrix]
  have e2 := Matrix.submatrix_mul_equiv (-(C le)⁻¹) (C le).transpose f (Equiv.ofBijective f hf) f
  rw [Cox, ← e2]
  rfl

def LA1 : Fin 2 → Finset (RootA 1) := ![∅, {⟨(0, 1), by decide⟩}]

theorem hLA1 : ∀ i, IsIdeal (leA 1) (LA1 i) := by decide +kernel

def fA1 : Fin 2 → Ideals (leA 1) := fun i => ⟨LA1 i, hLA1 i⟩

theorem bijA1 : Function.Bijective fA1 := by decide +kernel

theorem CA1 : (C (leA 1)).submatrix fA1 fA1 = !![1, 1; 0, 1] := by decide +kernel

theorem invA1 : ((C (leA 1)).submatrix fA1 fA1)⁻¹ = !![1, -1; 0, 1] := by
  apply Matrix.inv_eq_right_inv
  rw [CA1]
  decide +kernel

def KA1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, -1]

theorem coxA1 : (Cox (leA 1)).submatrix fA1 fA1 = KA1 := by
  rw [cox_sub _ _ bijA1, invA1, CA1]
  decide +kernel

theorem pA1_1 : KA1 ^ 1 = KA1 := pow_one _

theorem pA1_2 : KA1 ^ 2 = !![-1, -1; 1, 0] := by
  rw [show KA1 ^ 2 = KA1 ^ 1 * KA1 from pow_succ KA1 1, pA1_1]
  decide +kernel

theorem pA1_3 : KA1 ^ 3 = 1 := by
  rw [show KA1 ^ 3 = KA1 ^ 2 * KA1 from pow_succ KA1 2, pA1_2]
  decide +kernel

theorem perA1 : IsPeriod KA1 3 := by
  refine ⟨by norm_num, pA1_3, ?_⟩
  intro s h1 h2
  interval_cases s <;> simp only [pA1_1, pA1_2] <;> decide +kernel

theorem finalA1 : IsPeriod (Cox (leA 1)) 3 := period_transfer fA1 bijA1 _ _ (by rw [coxA1]; exact perA1)

def LA2 : Fin 5 → Finset (RootA 2) := ![∅, {⟨(0, 1), by decide⟩}, {⟨(1, 2), by decide⟩}, {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩}, {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩}]

theorem hLA2 : ∀ i, IsIdeal (leA 2) (LA2 i) := by decide +kernel

def fA2 : Fin 5 → Ideals (leA 2) := fun i => ⟨LA2 i, hLA2 i⟩

theorem bijA2 : Function.Bijective fA2 := by decide +kernel

theorem CA2 : (C (leA 2)).submatrix fA2 fA2 = !![1, 1, 1, 1, 1; 0, 1, 0, 1, 1; 0, 0, 1, 1, 1; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1] := by decide +kernel

theorem invA2 : ((C (leA 2)).submatrix fA2 fA2)⁻¹ = !![1, -1, -1, 1, 0; 0, 1, 0, -1, 0; 0, 0, 1, -1, 0; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1] := by
  apply Matrix.inv_eq_right_inv
  rw [CA2]
  decide +kernel

def KA2 : Matrix (Fin 5) (Fin 5) ℤ := !![0, 0, 0, -1, 0; 0, 0, 1, 1, 0; 0, 1, 0, 1, 0; 0, 0, 0, 0, 1; -1, -1, -1, -1, -1]

theorem coxA2 : (Cox (leA 2)).submatrix fA2 fA2 = KA2 := by
  rw [cox_sub _ _ bijA2, invA2, CA2]
  decide +kernel

theorem pA2_1 : KA2 ^ 1 = KA2 := pow_one _

theorem pA2_2 : KA2 ^ 2 = !![0, 0, 0, 0, -1; 0, 1, 0, 1, 1; 0, 0, 1, 1, 1; -1, -1, -1, -1, -1; 1, 0, 0, 0, 0] := by
  rw [show KA2 ^ 2 = KA2 ^ 1 * KA2 from pow_succ KA2 1, pA2_1]
  decide +kernel

theorem pA2_3 : KA2 ^ 3 = !![1, 1, 1, 1, 1; -1, -1, 0, 0, 0; -1, 0, -1, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, -1, 0] := by
  rw [show KA2 ^ 3 = KA2 ^ 2 * KA2 from pow_succ KA2 2, pA2_2]
  decide +kernel

theorem pA2_4 : KA2 ^ 4 = !![-1, 0, 0, 0, 0; 0, 0, -1, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1] := by
  rw [show KA2 ^ 4 = KA2 ^ 3 * KA2 from pow_succ KA2 3, pA2_3]
  decide +kernel

theorem pA2_5 : KA2 ^ 5 = !![0, 0, 0, 1, 0; 0, -1, 0, -1, 0; 0, 0, -1, -1, 0; 0, 0, 0, 0, -1; 1, 1, 1, 1, 1] := by
  rw [show KA2 ^ 5 = KA2 ^ 4 * KA2 from pow_succ KA2 4, pA2_4]
  decide +kernel

theorem pA2_6 : KA2 ^ 6 = !![0, 0, 0, 0, 1; 0, 0, -1, -1, -1; 0, -1, 0, -1, -1; 1, 1, 1, 1, 1; -1, 0, 0, 0, 0] := by
  rw [show KA2 ^ 6 = KA2 ^ 5 * KA2 from pow_succ KA2 5, pA2_5]
  decide +kernel

theorem pA2_7 : KA2 ^ 7 = !![-1, -1, -1, -1, -1; 1, 0, 1, 0, 0; 1, 1, 0, 0, 0; -1, 0, 0, 0, 0; 0, 0, 0, 1, 0] := by
  rw [show KA2 ^ 7 = KA2 ^ 6 * KA2 from pow_succ KA2 6, pA2_6]
  decide +kernel

theorem pA2_8 : KA2 ^ 8 = 1 := by
  rw [show KA2 ^ 8 = KA2 ^ 7 * KA2 from pow_succ KA2 7, pA2_7]
  decide +kernel

theorem perA2 : IsPeriod KA2 8 := by
  refine ⟨by norm_num, pA2_8, ?_⟩
  intro s h1 h2
  interval_cases s <;> simp only [pA2_1, pA2_2, pA2_3, pA2_4, pA2_5, pA2_6, pA2_7] <;> decide +kernel

theorem finalA2 : IsPeriod (Cox (leA 2)) 8 := period_transfer fA2 bijA2 _ _ (by rw [coxA2]; exact perA2)

def LB2 : Fin 6 → Finset (Fin 4) := ![∅, {0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}]

theorem hLB2 : ∀ i, IsIdeal leB2 (LB2 i) := by decide +kernel

def fB2 : Fin 6 → Ideals leB2 := fun i => ⟨LB2 i, hLB2 i⟩

theorem bijB2 : Function.Bijective fB2 := by decide +kernel

theorem CB2 : (C leB2).submatrix fB2 fB2 = !![1, 1, 1, 1, 1, 1; 0, 1, 0, 1, 1, 1; 0, 0, 1, 1, 1, 1; 0, 0, 0, 1, 1, 1; 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 1] := by decide +kernel

theorem invB2 : ((C leB2).submatrix fB2 fB2)⁻¹ = !![1, -1, -1, 1, 0, 0; 0, 1, 0, -1, 0, 0; 0, 0, 1, -1, 0, 0; 0, 0, 0, 1, -1, 0; 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 1] := by
  apply Matrix.inv_eq_right_inv
  rw [CB2]
  decide +kernel

def KB2 : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 0, -1, 0, 0; 0, 0, 1, 1, 0, 0; 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1]

theorem coxB2 : (Cox leB2).submatrix fB2 fB2 = KB2 := by
  rw [cox_sub _ _ bijB2, invB2, CB2]
  decide +kernel

theorem pB2_1 : KB2 ^ 1 = KB2 := pow_one _

theorem pB2_2 : KB2 ^ 2 = !![0, 0, 0, 0, -1, 0; 0, 1, 0, 1, 1, 0; 0, 0, 1, 1, 1, 0; 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0] := by
  rw [show KB2 ^ 2 = KB2 ^ 1 * KB2 from pow_succ KB2 1, pB2_1]
  decide +kernel

theorem pB2_3 : KB2 ^ 3 = !![0, 0, 0, 0, 0, -1; 0, 0, 1, 1, 1, 1; 0, 1, 0, 1, 1, 1; -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0] := by
  rw [show KB2 ^ 3 = KB2 ^ 2 * KB2 from pow_succ KB2 2, pB2_2]
  decide +kernel

theorem pB2_4 : KB2 ^ 4 = !![1, 1, 1, 1, 1, 1; -1, 0, -1, 0, 0, 0; -1, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0] := by
  rw [show KB2 ^ 4 = KB2 ^ 3 * KB2 from pow_succ KB2 3, pB2_3]
  decide +kernel

theorem pB2_5 : KB2 ^ 5 = !![-1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, -1] := by
  rw [show KB2 ^ 5 = KB2 ^ 4 * KB2 from pow_succ KB2 4, pB2_4]
  decide +kernel

theorem pB2_6 : KB2 ^ 6 = !![0, 0, 0, 1, 0, 0; 0, 0, -1, -1, 0, 0; 0, -1, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1] := by
  rw [show KB2 ^ 6 = KB2 ^ 5 * KB2 from pow_succ KB2 5, pB2_5]
  decide +kernel

theorem pB2_7 : KB2 ^ 7 = !![0, 0, 0, 0, 1, 0; 0, -1, 0, -1, -1, 0; 0, 0, -1, -1, -1, 0; 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0] := by
  rw [show KB2 ^ 7 = KB2 ^ 6 * KB2 from pow_succ KB2 6, pB2_6]
  decide +kernel

theorem pB2_8 : KB2 ^ 8 = !![0, 0, 0, 0, 0, 1; 0, 0, -1, -1, -1, -1; 0, -1, 0, -1, -1, -1; 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0] := by
  rw [show KB2 ^ 8 = KB2 ^ 7 * KB2 from pow_succ KB2 7, pB2_7]
  decide +kernel

theorem pB2_9 : KB2 ^ 9 = !![-1, -1, -1, -1, -1, -1; 1, 0, 1, 0, 0, 0; 1, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0] := by
  rw [show KB2 ^ 9 = KB2 ^ 8 * KB2 from pow_succ KB2 8, pB2_8]
  decide +kernel

theorem pB2_10 : KB2 ^ 10 = 1 := by
  rw [show KB2 ^ 10 = KB2 ^ 9 * KB2 from pow_succ KB2 9, pB2_9]
  decide +kernel

theorem perB2 : IsPeriod KB2 10 := by
  refine ⟨by norm_num, pB2_10, ?_⟩
  intro s h1 h2
  interval_cases s <;> simp only [pB2_1, pB2_2, pB2_3, pB2_4, pB2_5, pB2_6, pB2_7, pB2_8, pB2_9] <;> decide +kernel

theorem finalB2 : IsPeriod (Cox leB2) 10 := period_transfer fB2 bijB2 _ _ (by rw [coxB2]; exact perB2)

def LG2 : Fin 8 → Finset (Fin 6) := ![∅, {0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4, 5}]

theorem hLG2 : ∀ i, IsIdeal leG2 (LG2 i) := by decide +kernel

def fG2 : Fin 8 → Ideals leG2 := fun i => ⟨LG2 i, hLG2 i⟩

theorem bijG2 : Function.Bijective fG2 := by decide +kernel

theorem CG2 : (C leG2).submatrix fG2 fG2 = !![1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 0, 1, 1, 1, 1, 1; 0, 0, 1, 1, 1, 1, 1, 1; 0, 0, 0, 1, 1, 1, 1, 1; 0, 0, 0, 0, 1, 1, 1, 1; 0, 0, 0, 0, 0, 1, 1, 1; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 1] := by decide +kernel

theorem invG2 : ((C leG2).submatrix fG2 fG2)⁻¹ = !![1, -1, -1, 1, 0, 0, 0, 0; 0, 1, 0, -1, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0, 0, 0; 0, 0, 0, 1, -1, 0, 0, 0; 0, 0, 0, 0, 1, -1, 0, 0; 0, 0, 0, 0, 0, 1, -1, 0; 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 0, 0, 1] := by
  apply Matrix.inv_eq_right_inv
  rw [CG2]
  decide +kernel

def KG2 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1, -1, -1]

theorem coxG2 : (Cox leG2).submatrix fG2 fG2 = KG2 := by
  rw [cox_sub _ _ bijG2, invG2, CG2]
  decide +kernel

theorem pG2_1 : KG2 ^ 1 = KG2 := pow_one _

theorem pG2_2 : KG2 ^ 2 = !![0, 0, 0, 0, -1, 0, 0, 0; 0, 1, 0, 1, 1, 0, 0, 0; 0, 0, 1, 1, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [show KG2 ^ 2 = KG2 ^ 1 * KG2 from pow_succ KG2 1, pG2_1]
  decide +kernel

theorem pG2_3 : KG2 ^ 3 = !![0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 1, 1, 1, 1, 0, 0; 0, 1, 0, 1, 1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0] := by
  rw [show KG2 ^ 3 = KG2 ^ 2 * KG2 from pow_succ KG2 2, pG2_2]
  decide +kernel

theorem pG2_4 : KG2 ^ 4 = !![0, 0, 0, 0, 0, 0, -1, 0; 0, 1, 0, 1, 1, 1, 1, 0; 0, 0, 1, 1, 1, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1; -1, -1, -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0] := by
  rw [show KG2 ^ 4 = KG2 ^ 3 * KG2 from pow_succ KG2 3, pG2_3]
  decide +kernel

theorem pG2_5 : KG2 ^ 5 = !![0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 1, 1, 1, 1, 1, 1; 0, 1, 0, 1, 1, 1, 1, 1; -1, -1, -1, -1, -1, -1, -1, -1; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0] := by
  rw [show KG2 ^ 5 = KG2 ^ 4 * KG2 from pow_succ KG2 4, pG2_4]
  decide +kernel

theorem pG2_6 : KG2 ^ 6 = !![1, 1, 1, 1, 1, 1, 1, 1; -1, 0, -1, 0, 0, 0, 0, 0; -1, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0] := by
  rw [show KG2 ^ 6 = KG2 ^ 5 * KG2 from pow_succ KG2 5, pG2_5]
  decide +kernel

theorem pG2_7 : KG2 ^ 7 = !![-1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1] := by
  rw [show KG2 ^ 7 = KG2 ^ 6 * KG2 from pow_succ KG2 6, pG2_6]
  decide +kernel

theorem pG2_8 : KG2 ^ 8 = !![0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, -1, 0, 0, 0, 0; 0, -1, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [show KG2 ^ 8 = KG2 ^ 7 * KG2 from pow_succ KG2 7, pG2_7]
  decide +kernel

theorem pG2_9 : KG2 ^ 9 = !![0, 0, 0, 0, 1, 0, 0, 0; 0, -1, 0, -1, -1, 0, 0, 0; 0, 0, -1, -1, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0, 0, 0] := by
  rw [show KG2 ^ 9 = KG2 ^ 8 * KG2 from pow_succ KG2 8, pG2_8]
  decide +kernel

theorem pG2_10 : KG2 ^ 10 = !![0, 0, 0, 0, 0, 1, 0, 0; 0, 0, -1, -1, -1, -1, 0, 0; 0, -1, 0, -1, -1, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0] := by
  rw [show KG2 ^ 10 = KG2 ^ 9 * KG2 from pow_succ KG2 9, pG2_9]
  decide +kernel

theorem pG2_11 : KG2 ^ 11 = !![0, 0, 0, 0, 0, 0, 1, 0; 0, -1, 0, -1, -1, -1, -1, 0; 0, 0, -1, -1, -1, -1, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1; 1, 1, 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0] := by
  rw [show KG2 ^ 11 = KG2 ^ 10 * KG2 from pow_succ KG2 10, pG2_10]
  decide +kernel

theorem pG2_12 : KG2 ^ 12 = !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, -1, -1, -1, -1, -1, -1; 0, -1, 0, -1, -1, -1, -1, -1; 1, 1, 1, 1, 1, 1, 1, 1; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0] := by
  rw [show KG2 ^ 12 = KG2 ^ 11 * KG2 from pow_succ KG2 11, pG2_11]
  decide +kernel

theorem pG2_13 : KG2 ^ 13 = !![-1, -1, -1, -1, -1, -1, -1, -1; 1, 0, 1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0] := by
  rw [show KG2 ^ 13 = KG2 ^ 12 * KG2 from pow_succ KG2 12, pG2_12]
  decide +kernel

theorem pG2_14 : KG2 ^ 14 = 1 := by
  rw [show KG2 ^ 14 = KG2 ^ 13 * KG2 from pow_succ KG2 13, pG2_13]
  decide +kernel

theorem perG2 : IsPeriod KG2 14 := by
  refine ⟨by norm_num, pG2_14, ?_⟩
  intro s h1 h2
  interval_cases s <;> simp only [pG2_1, pG2_2, pG2_3, pG2_4, pG2_5, pG2_6, pG2_7, pG2_8, pG2_9, pG2_10, pG2_11, pG2_12, pG2_13] <;> decide +kernel

theorem finalG2 : IsPeriod (Cox leG2) 14 := period_transfer fG2 bijG2 _ _ (by rw [coxG2]; exact perG2)
end W271B

open OMA.S_mo_370424 W271B in
theorem OMA.solution : type_of% @OMA.S_mo_370424.main :=
  ⟨finalA1, finalA2, finalB2, finalG2⟩
