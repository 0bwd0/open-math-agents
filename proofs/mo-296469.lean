import OMAStatements.S_mo_296469

open Matrix

namespace OMA.X_mo_296469

private abbrev R := ℤ_[2]

private noncomputable def M : Matrix (Fin 2) (Fin 2) R := !![2,-1;0,4]
private noncomputable def D : Matrix (Fin 2) (Fin 2) R := diagonal ![2,4]
private noncomputable def P : Matrix (Fin 2) (Fin 2) R := !![2,1;0,1]

private lemma lift_residue (x : R) : ∃ b : Fin 2, ∃ y : R, x = (b.val : R) + 2*y := by
  let z : ZMod 2 := PadicInt.toZMod x
  let b : Fin 2 := ⟨z.val, ZMod.val_lt z⟩
  have hb : PadicInt.toZMod ((b.val : ℕ) : R) = PadicInt.toZMod x := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val z
  have hker : x - (b.val : R) ∈ RingHom.ker (PadicInt.toZMod : R →+* ZMod 2) := by
    rw [RingHom.mem_ker, map_sub, hb, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  obtain ⟨y,hy⟩ := hker
  exact ⟨b,y,by linear_combination hy⟩

private lemma Mmod :
    M.map PadicInt.toZMod = (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, map_apply]
  all_goals
    first
    | rw [show (2 : R) = (2 : ℕ) by rfl, map_natCast]; decide +kernel
    | rw [show (4 : R) = (4 : ℕ) by rfl, map_natCast]; decide +kernel

private lemma Dmod : D.map PadicInt.toZMod = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, map_apply, diagonal_apply]
  all_goals
    first
    | rw [show (2 : R) = (2 : ℕ) by rfl, map_natCast]; decide +kernel
    | rw [show (4 : R) = (4 : ℕ) by rfl, map_natCast]; decide +kernel

end OMA.X_mo_296469

open OMA.X_mo_296469

theorem OMA.solution : type_of% @OMA.S_mo_296469.main := by
  refine ⟨M,D,P,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [M, det_fin_two]
  · norm_num [D, det_fin_two, diagonal_apply]
  · rw [Mmod]
    decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M,D,P,mul_apply,Fin.sum_univ_two,diagonal_apply]
  · intro x y h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [P,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h₀ h₁
    rw [h₁] at h₀
    have hc : x 0 = y 0 := mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) (add_right_cancel h₀)
    funext i
    fin_cases i
    · exact hc
    · exact h₁
  · intro x
    obtain ⟨b,y,hy⟩ := lift_residue (x 0 - x 1)
    refine ⟨b,![y,x 1],?_⟩
    funext i
    fin_cases i
    · simp [P,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      linear_combination hy
    · simp [P,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rintro ⟨e,he⟩
    have h := he ![0,1]
    rw [Dmod, zero_mulVec, ← e.map_zero] at h
    have h' := congrFun (e.injective h) 0
    rw [Mmod] at h'
    have hfalse : (1 : ZMod 2) = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h'
    exact one_ne_zero hfalse
