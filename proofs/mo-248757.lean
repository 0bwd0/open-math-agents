import OMAStatements.S_mo_248757
import Mathlib
open OMA.S_mo_248757 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_248757.main := by
  classical
  intro d m n hd hm hn v hv he hvol f hf hsum
  let w := fun x : Fin n → Fin m => ∏ i, f (x i)
  let miss := fun (j : Fin m) (x : Fin n → Fin m) => if j ∈ range x then (0 : ℝ) else 1
  have bound (x : Fin n → Fin m) : loss v x ≤ ∑ j, miss j x := by
    by_cases h : Function.Surjective x
    · have hr : range (v ∘ x) = range v := by rw [range_comp, h.range_eq]; simp
      have hm0 (j : Fin m) : miss j x = 0 := if_pos (h j)
      simp [loss, hr, hm0]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hmj : miss j x = 1 := if_neg hj
      have h1 : loss v x ≤ 1 := by
        apply (div_le_one hvol).2
        exact measureReal_mono sdiff_subset (fun ht => by simp [measureReal_def, ht] at hvol)
      calc
        loss v x ≤ 1 := h1
        _ = miss j x := hmj.symm
        _ ≤ _ := Finset.single_le_sum (f := fun k => miss k x) (fun k _ => by dsimp [miss]; split <;> norm_num) (Finset.mem_univ j)
  have mass (j : Fin m) : (∑ x, w x * miss j x) = (1 - f j)^n := by
    let g := fun k : Fin m => if k = j then 0 else f k
    have hg : ∑ k, g k = 1 - f j := by
      have hs : (∑ k, g k) + (∑ k, if k = j then f k else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hsum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k = j <;> simp [g, h]
      simp at hs
      linarith
    calc
      (∑ x, w x * miss j x) = ∑ x : Fin n → Fin m, ∏ i, g (x i) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hj : j ∈ range x
        · obtain ⟨i, hi⟩ := hj
          have hz : ∏ k, g (x k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
          rw [show miss j x = 0 from if_pos (show j ∈ range x from ⟨i,hi⟩), hz, mul_zero]
        · simp only [miss, if_neg hj, mul_one, w]
          apply Finset.prod_congr rfl
          intro i hi
          simp [g, show x i ≠ j from fun h => hj ⟨i,h⟩]
      _ = ∏ _i : Fin n, ∑ k, g k := (Fintype.prod_sum (fun (_ : Fin n) k => g k)).symm
      _ = _ := by simp [hg]
  calc
    (∑ x, w x * loss v x) ≤ ∑ x, w x * ∑ j, miss j x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (Finset.prod_nonneg fun i _ => (hf (x i)).le)
    _ = ∑ j, ∑ x, w x * miss j x := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun j _ => mass j
