import OMAStatements.S_mo_424394
import Mathlib

open OMA.S_mo_424394

private theorem sums {N : ℕ} (a : Profile N) (k : Fin N) (v : Fin N → ℕ) :
    (∑ i, v i * Function.update a k (a k + 1) i) = (∑ i, v i * a i) + v k := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun i => v i * a i) (Finset.mem_univ k)]
  simp only [Function.update_self]
  have h : (∑ i ∈ Finset.univ.erase k, v i * Function.update a k (a k + 1) i) = ∑ i ∈ Finset.univ.erase k, v i * a i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h]; ring

private theorem dens {N : ℕ} (a : Profile N) (k : Fin N) :
    den (Function.update a k (a k + 1)) = den a * (a k + 1 : ℕ) * (k.val+1).factorial := by
  classical
  let F (x : Profile N) (i : Fin N) : ℚ := (x i).factorial * ((i.val+1).factorial : ℚ)^x i
  change (∏ i, F _ i) = (∏ i, F a i) * _ * _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase _ (F a) (Finset.mem_univ k)]
  have h : (∏ i ∈ Finset.univ.erase k, F (Function.update a k (a k + 1)) i) = ∏ i ∈ Finset.univ.erase k, F a i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [F, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h]
  simp only [F, Function.update_self, Nat.factorial_succ (a k), Nat.cast_mul, pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_424394.main := by
  intro N n hn hN k a
  have hw := sums a k (fun i => i.val+1)
  change weight _ = weight a + (k.val+1) at hw
  have hb : blocks (Function.update a k (a k + 1)) = blocks a + 1 := by simpa [blocks] using sums a k (fun _ => 1)
  unfold partialCoeff cumulant face
  rw [hw, hb, dens]
  simp only [Nat.add_sub_cancel]
  split_ifs with h h' h'
  · have hc := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k.val+1) (by omega)
    have H : (n.choose (k.val+1) : ℚ) * (k.val+1).factorial * (n-(k.val+1)).factorial = n.factorial := by exact_mod_cast hc
    rw [← H]
    have hd : den a ≠ 0 := by unfold den; positivity
    field_simp
  · omega
  · have hh : n < k.val+1 := by omega
    simp [Nat.choose_eq_zero_of_lt hh]
  · simp
