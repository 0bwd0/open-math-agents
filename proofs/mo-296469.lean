import OMAStatements.S_mo_296469
import Mathlib
open Matrix Polynomial OMA.S_mo_296469
noncomputable section
private abbrev R := ℤ_[2]
private def A : Matrix (Fin 2) (Fin 2) R := !![2,1;0,4]
private def B : Matrix (Fin 2) (Fin 2) R := !![2,0;0,4]
private def P : Matrix (Fin 2) (Fin 2) R := !![2,-1;0,1]
private def c : Fin 2 → R := ![2,4]
private def f (i : Fin 2) : R[X] := X - C (c i)
private theorem deg (i : Fin 2) : (f i ^ 1).natDegree = 1 := by simp [f]
private theorem elemB : Elementary B := by
  refine ⟨2,f,fun _ => 1, ?_, ?_⟩
  · intro i
    refine ⟨monic_X_sub_C _, irreducible_X_sub_C _, by simp [f], Nat.zero_lt_one, ?_⟩
    intro j hj
    simp [f] at hj
    have : j = 0 := by omega
    subst j
    fin_cases i <;> simp [f,c]
    exact ⟨2, by ring⟩
  · let s : Fin 2 ≃ Σ i : Fin 2, Fin ((f i ^ 1).natDegree) :=
      { toFun := fun i => ⟨i, ⟨0, by rw [deg]; decide⟩⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨i,j⟩
          have hj : j.val = 0 := by have := j.isLt; have := deg i; omega
          exact congrArg (Sigma.mk i) (Fin.ext hj.symm) }
    refine ⟨s, ?_⟩
    intro a b
    change B a b = if a = b then (if 0 + 1 = (f b ^ 1).natDegree then -(f b ^ 1).coeff 0 else if (0:ℕ) = 0 + 1 then 1 else 0) else 0
    rw [deg]
    fin_cases a <;> fin_cases b <;> simp [B,f,c]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296469.main) := by
  intro h
  have ha : A.det ≠ 0 := by norm_num [A,det_fin_two]
  have hp : P.det ≠ 0 := by norm_num [P,det_fin_two]
  have hpa : P*A = B*P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,A,B,Matrix.mul_apply,Fin.sum_univ_two]
  have hA : A.map PadicInt.toZMod = !![0,1;0,0] := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.map_apply,map_ofNat] <;> decide
  have hB : B.map PadicInt.toZMod = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.map_apply,map_ofNat] <;> decide
  have hn : IsNilpotent (A.map PadicInt.toZMod) := by
    refine ⟨2, ?_⟩
    rw [hA,pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨U, hu, he⟩ := h 2 2 (by decide) A B ha hn elemB ⟨P,hp,hpa⟩
  rw [hA,hB,zero_mul] at he
  have h0 := congrFun (congrFun he 0) 1
  have h1 := congrFun (congrFun he 1) 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h0 h1
  exact hu (by simp [det_fin_two,h0,h1])
