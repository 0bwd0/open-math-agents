import OMAStatements.S_mo_368095
import Mathlib
open scoped BigOperators
open OMA.S_mo_368095

private lemma fullProd {K : ℕ} (s : Multiset (Fin K)) (f : Fin K → ℂ) :
    (s.map f).prod = ∏ i, f i ^ s.count i := by
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h)), pow_zero]

private lemma orth {B : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z B) (c : ℕ) :
    (∑ j : Fin B, (z ^ c) ^ j.val) = if B ∣ c then (B : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd c).2 h]
  · have he : (z ^ c) ^ B = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hg := geom_sum_mul (z ^ c) B
    rw [he, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (fun hh => h ((hz.pow_eq_one_iff_dvd c).1 hh)))

theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  classical
  intro K B m hK hB hm p hp hs
  let z := Complex.exp (2 * Real.pi * Complex.I / B)
  have hz : IsPrimitiveRoot z B := Complex.isPrimitiveRoot_exp B hB.ne'
  let S := (Finset.univ : Finset (Fin K)).sym (B*m)
  let w (s : Sym (Fin K) (B*m)) : ℂ := ((s : Multiset (Fin K)).countPerms : ℂ) * ∏ i, (p i : ℂ) ^ (s : Multiset (Fin K)).count i
  let g (s : Sym (Fin K) (B*m)) (i : Fin K) (j : Fin B) := (z ^ (s : Multiset (Fin K)).count i) ^ j.val
  have expand (t : Fin K → Fin B) : (∑ i, (p i : ℂ) * z ^ (t i).val) ^ (B*m) = ∑ s ∈ S, w s * ∏ i, g s i (t i) := by
    rw [Finset.sum_pow]
    apply Finset.sum_congr rfl
    intro s _
    rw [fullProd]
    simp only [mul_pow, Finset.prod_mul_distrib, w, g, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  change (mass K B m p : ℂ) = (∑ t : Fin K → Fin B, (∑ i, (p i : ℂ) * z ^ (t i).val) ^ (B*m)) / _
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hB.ne'))]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Fintype.prod_sum, g, orth hz, Fintype.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold mass
  rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp_all [w, Complex.ofReal_prod]
