import OMAStatements.S_mo_332671
import Mathlib
open Matrix Finset OMA.S_mo_332671
private theorem entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin (n+1)) (j : Fin n) : (D n * A) k j = (if h : k.val < n then A ⟨k.val,h⟩ j else 0) - (if h : 0 < k.val then A ⟨k.val-1,by omega⟩ j else 0) := by
  simp only [Matrix.mul_apply,D,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  congr 1
  · split <;> rename_i h
    · exact Finset.sum_eq_single_of_mem ⟨k.val,h⟩ (mem_univ _) (by intro b _ hb; simp [show k.val ≠ b.val by intro e; apply hb; exact Fin.ext e.symm]) |>.trans (by simp)
    · apply sum_eq_zero; intro i _; simp [show k.val ≠ i.val by omega]
  · split <;> rename_i h
    · let a : Fin n := ⟨k.val-1,by omega⟩
      rw [sum_eq_single a]
      · exact if_pos (show k.val = a.val + 1 by dsimp [a]; omega)
      · intro b _ hb
        apply if_neg; intro e; apply hb; apply Fin.ext; dsimp [a]; omega
      · simp
    · apply sum_eq_zero; intro i _; simp [show k.val ≠ i.val+1 by omega]
private theorem diagM {n : ℕ} (x : Fin n → ℕ) (j : Fin n) : M x j j = x j := by
  simp only [M,Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.mul_apply,Matrix.transpose_apply,D]
  have h (k : Fin (n+1)) : ((if k.val = j.val then (1:ℤ) else 0) - (if k.val = j.val+1 then 1 else 0)) * ((if k.val = j.val then 1 else 0) - (if k.val = j.val+1 then 1 else 0)) = (if k = j.castSucc then 1 else 0) + (if k = j.succ then 1 else 0) := by
    simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]; split_ifs <;> omega
  simp_rw [h]; simp [Finset.sum_add_distrib]
theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  intro n x hx _ A
  simp only [groupList,Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  intro ha
  refine ⟨?_,ha⟩
  let S := ∑ i, (x i : ℤ)
  have hs : 0 ≤ S := Finset.sum_nonneg (by intros; positivity)
  have bound (k : Fin (n+1)) (j : Fin n) : |(D n * A) k j| ≤ S := by
    have eq := congrFun (congrFun ha j) j
    rw [diagM] at eq
    simp only [M,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply] at eq
    have rearr : Aᵀ * ((D n)ᵀ * D n) * A = (D n * A)ᵀ * (D n * A) := by simp [Matrix.transpose_mul,Matrix.mul_assoc]
    rw [rearr,Matrix.mul_apply,Matrix.mul_apply (M := Aᵀ * Matrix.diagonal _) (N := A)] at eq
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply] at eq
    have pos : 0 ≤ ∑ i, A i j * ((x i : ℤ)-2) * A i j := by
      apply Finset.sum_nonneg
      intro i _
      have hh : 0 ≤ (x i : ℤ)-2 := by have := hx i; omega
      have hp : 0 ≤ A i j * A i j * ((x i : ℤ)-2) := mul_nonneg (mul_self_nonneg _) hh
      nlinarith
    have hk := Finset.single_le_sum (f := fun i : Fin (n+1) => (D n * A) i j * (D n * A) i j) (fun i _ => mul_self_nonneg _) (mem_univ k)
    have hj : (x j : ℤ) ≤ S := Finset.single_le_sum (fun i _ => Int.natCast_nonneg (x i)) (mem_univ j)
    rw [abs_le]; constructor <;> nlinarith only [Int.le_self_sq ((D n * A) k j),Int.le_self_sq (-((D n * A) k j)),hk,hj,pos,eq]
  have coord (t : ℕ) (ht : t < n) (j : Fin n) : |A ⟨t,ht⟩ j| ≤ (t+1 : ℕ)*S := by
    induction t with
    | zero => simpa [entry,ht] using bound (⟨0,by omega⟩) j
    | succ t ih =>
      have b := bound (⟨t+1,by omega⟩) j
      simp [entry,ht] at b
      have c := ih (by omega)
      rw [abs_le] at b c ⊢
      push_cast at *
      constructor <;> nlinarith [b.1,b.2,c.1,c.2]
  let B := n * ∑ i, x i
  have eB : (B:ℤ) = n*S := by simp [B,S]
  have last (i j : Fin n) : - (B:ℤ) ≤ A i j ∧ A i j ≤ B := by
    have c := coord i i.isLt j
    have hh : ((i.val+1:ℕ):ℤ) ≤ n := by exact_mod_cast i.isLt
    rw [← abs_le,eB]; exact c.trans (mul_le_mul_of_nonneg_right hh hs)
  let f (i j : Fin n) : Fin (2*B+1) := ⟨(A i j+B).toNat,by have h := last i j; omega⟩
  apply Finset.mem_image.mpr
  refine ⟨f,mem_univ _,?_⟩
  ext i j
  change (((A i j+B).toNat:ℤ)-B) = A i j
  have := last i j
  omega
