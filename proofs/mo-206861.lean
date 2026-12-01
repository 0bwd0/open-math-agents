import OMAStatements.S_mo_206861
import Mathlib

open OMA.S_mo_206861

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  classical
  intro p w hp hp' hw hw' n hn
  let b := 2*p/(2-p)
  let c := -(2:ℝ)/(2-p)
  let q := w ^ b
  let a := w ^ c
  have hq : 0 < q := Real.rpow_pos_of_pos hw _
  have ha : 0 < a := Real.rpow_pos_of_pos hw _
  have hq' : q ≤ 1 := Real.rpow_le_one hw.le hw' (by dsimp [b]; positivity)
  have hm (k : Fin 3) : 0 ≤ mass q k := by unfold mass; split <;> linarith
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hsum : (∑ k, mass q k) = 1 := by rw [Fin.sum_univ_three]; norm_num [mass,h21]; ring
  let P : Atom n → ℝ := fun x => ∏ i, mass q (x i)
  have hP (x) : 0 ≤ P x := Finset.prod_nonneg fun i _ => hm _
  have tensor (g : Fin n → Fin 3 → ℝ) : (∑ x : Atom n, P x * ∏ i, g i (x i)) = ∏ i, ∑ k, mass q k * g i k := by
    rw [Fintype.prod_sum]; simp only [P, Finset.prod_mul_distrib]
  have marginal (j : Fin n) (f : Fin 3 → ℝ) : (∑ x : Atom n, P x * f (x j)) = ∑ k, mass q k * f k := by
    have H := tensor (fun i k => if i = j then f k else 1)
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at H
    rw [H]; trans ∏ i : Fin n, if i = j then (∑ k, mass q k * f k) else 1
    · apply Finset.prod_congr rfl; intro i _; by_cases h : i = j <;> simp [h, hsum]
    · simp
  have moment (j : Fin n) (r : ℝ) (hr : 0 < r) : (∑ x : Atom n, P x * |val a (x j)| ^ r) = q * a ^ r := by
    rw [marginal j (fun k => |val a k| ^ r), Fin.sum_univ_three]; norm_num [mass, val,h20,h21, abs_of_pos ha, Real.zero_rpow hr.ne']; ring
  refine ⟨a,q,P,ha,hq,hq',hP,?_,fun g => tensor (fun i k => g i (val a k)),?_,by simp [Atom],?_⟩
  · simpa [hsum] using tensor (fun _ _ => 1)
  · intro j; rw [moment j p (by linarith), moment j 2 (by norm_num)]
    have hd : 2-p ≠ 0 := by linarith
    dsimp [q,a]; rw [← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le, ← Real.rpow_add hw, ← Real.rpow_add hw]
    have h1 : b+c*p = 0 := by dsimp [b,c]; field_simp; ring
    have h2 : b+c*2 = -2 := by dsimp [b,c]; field_simp; ring
    rw [h1,h2, Real.rpow_zero, Real.rpow_neg hw.le]; norm_num [Real.rpow_two, inv_pow]
  · let T : (Atom n → ℝ) →ₗ[ℝ] (Atom n → ℝ) := {
      toFun := fun h x => (P x) ^ (1/p) * h x
      map_add' := by intro f g; ext x; simp [mul_add]
      map_smul' := by intro r f; ext x; simp; ring }
    refine ⟨T, fun h => Finset.sum_congr rfl fun x _ => ?_⟩
    change |P x ^ (1/p) * h x| ^ p = _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hP x) _), Real.mul_rpow (Real.rpow_nonneg (hP x) _) (abs_nonneg _), ← Real.rpow_mul (hP x)]
    have H : (1/p)*p=1 := by field_simp [show p ≠ 0 by linarith]
    rw [H,Real.rpow_one]
