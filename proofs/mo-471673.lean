import OMAStatements.S_mo_471673
import Mathlib

open OMA.S_mo_471673

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  rintro ⟨A, correct, localA⟩
  let p : Name := fun _ => 0
  let f : ℝ → ℝ := fun _ => 0
  have hf : ContinuousOn f (Set.Icc 0 2) := continuousOn_const
  have hp : Names p f := by
    intro n x hx
    simp [p,f]
    positivity
  have h1 : Covers 1 f := by
    refine ⟨fun _ => (1,0), ?_⟩
    intro x hx
    refine ⟨0, ?_⟩
    dsimp [f]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hle := (correct p f hf hp).2 1 h1
  obtain ⟨N, hN⟩ := localA p f hf hp
  let t : ℚ := 1 / (2 * ((N : ℚ) + 1))
  let g : ℝ → ℝ := fun x => (t : ℝ) * x
  let q : Name := fun n => if n < N then 0 else Polynomial.C t * Polynomial.X
  have ht : (0 : ℝ) < (t : ℝ) := by dsimp [t]; push_cast; positivity
  have hg : ContinuousOn g (Set.Icc 0 2) := by dsimp [g]; fun_prop
  have hq : Names q g := by
    intro n x hx
    by_cases hn : n < N
    · simp only [q, if_pos hn, Polynomial.eval₂_zero, zero_sub, abs_neg, g]
      rw [abs_of_nonneg (mul_nonneg ht.le hx.1)]
      calc
        _ ≤ (t : ℝ) * 2 := mul_le_mul_of_nonneg_left hx.2 ht.le
        _ = 1 / ((N : ℝ) + 1) := by dsimp [t]; push_cast; field_simp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn.le 1)
    · simp [q, hn, g]
      positivity
  have he := hN q g hg hq (by intro i hi; simp [p,q,hi])
  obtain ⟨c, hc⟩ := (correct q g hg hq).1
  obtain ⟨i, hi⟩ := hc 0 (by constructor <;> norm_num)
  obtain ⟨j, hj⟩ := hc 2 (by constructor <;> norm_num)
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst j
  dsimp [g] at hi hj
  have hsq : (c i).2 ^ 2 + ((t : ℝ) * 2 - (c i).2)^2 ≤ 0 := by
    nlinarith [sq_nonneg ((c i).1 - 1)]
  have hy : (c i).2 = 0 := by nlinarith [sq_nonneg ((t : ℝ) * 2 - (c i).2), sq_nonneg (c i).2]
  rw [hy] at hsq
  nlinarith [sq_pos_of_pos ht]
