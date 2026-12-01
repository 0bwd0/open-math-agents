import OMAStatements.S_mo_204613
import Mathlib
open OMA.S_mo_204613
private theorem traceComm {r : ℕ} (a b : MonoidAlgebra ℂ (G r)) :
    (a*b).coeff 1 = (b*a).coeff 1 := by
  classical
  simp only [MonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i * j = 1
  · simp [h, mul_eq_one_comm.mp h, mul_comm]
  · have h' : j * i ≠ 1 := fun e => h (mul_eq_one_comm.mp e)
    simp [h, h']
private theorem ident {r : ℕ} (T : Tableau r) : (young T).coeff 1 = 1 := by
  classical
  have onlyId (p q : G r) (hp : p ∈ rows T) (hq : q ∈ cols T) (h : p*q = 1) : q = 1 := by
    have hr : ∀ i, (T.pos (p i)).val.1 = (T.pos i).val.1 := (Finset.mem_filter.mp hp).2
    have hc : ∀ i, (T.pos (q i)).val.2 = (T.pos i).val.2 := (Finset.mem_filter.mp hq).2
    apply Equiv.ext
    intro i
    change q i = i
    apply T.pos.injective
    apply Subtype.ext
    apply Prod.ext
    · have he : p (q i) = i := Equiv.congr_fun h i
      exact (hr (q i)).symm.trans (congrArg (fun k => (T.pos k).val.1) he)
    · exact hc i
  have idr : (1 : G r) ∈ rows T := by simp [rows]
  have idc : (1 : G r) ∈ cols T := by simp [cols]
  simp only [young, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_apply]
  rw [Finset.sum_eq_single (1 : G r)]
  · rw [Finset.sum_eq_single (1 : G r)]
    · simp [sgn]
    · intro b hb hne
      simp [hne]
    · simp [idc]
  · intro p hp hne
    apply Finset.sum_eq_zero
    intro q hq
    split_ifs with h
    · have := onlyId p q hp hq h
      subst q
      simp_all
    · rfl
  · simp [idr]
theorem OMA.solution : type_of% @OMA.S_mo_204613.main := by
  classical
  intro r hr T n lemmaC square x
  obtain ⟨a, ha⟩ := lemmaC x
  rw [ha]
  congr 1
  calc
    a = (young T * x * young T).coeff 1 := by rw [ha]; simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, ident, smul_eq_mul, mul_one]
    _ = (young T * young T * x).coeff 1 := by rw [traceComm (young T * x), ← mul_assoc]
    _ = n * (young T * x).coeff 1 := by rw [square, smul_mul_assoc]; rfl
    _ = _ := by simp only [young, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_mul_apply, mul_one]
