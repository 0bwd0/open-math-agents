import OMAStatements.S_mo_306747
namespace OMA.S_mo_306747
open Finset
noncomputable section

private theorem discrete_cover {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (r : ℝ)
    (h : ∀ i j, d i j ≤ r ↔ i=j) : cover d r=Fintype.card ι := by
  classical
  let K : Set ℕ := {k | ∃ C : Finset ι,C.card=k ∧ ∀ i,∃ j∈C,d i j≤r}
  have hu : Fintype.card ι ∈ K := ⟨univ,card_univ,fun i => ⟨i,mem_univ _,(h i i).mpr rfl⟩⟩
  change sInf K=_
  apply le_antisymm (Nat.sInf_le hu)
  apply le_csInf ⟨_,hu⟩
  rintro k ⟨C,rfl,hC⟩
  have hc : C=univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,hj,hij⟩ := hC i
    rwa [(h i j).mp hij]
  simp [hc]

private theorem all_true {n} (hn : 0<n) :
    cover (empirical (fun _ : Fin n => true)) (1/2)=2 := by
  rw [discrete_cover]
  · simp
  · intro i j
    cases i <;> cases j <;> simp [empirical,val,hn.ne',nsmul_eq_mul] <;> norm_num

private theorem entropy_lower {n : ℕ} (hn : 0<n) :
    (Real.sqrt (Real.log 2/n))/(2^n) ≤
      mean (fun x : Fin n → Bool => Real.sqrt (Real.log (cover (empirical x) (1/2))/n)) := by
  classical
  let f := fun x : Fin n → Bool => Real.sqrt (Real.log (cover (empirical x) (1/2))/n)
  have h := Finset.single_le_sum (f:=f) (fun x _ => Real.sqrt_nonneg _) (mem_univ (fun _ => true))
  have hx : f (fun _ => true) = Real.sqrt (Real.log 2/n) := by
    unfold f; rw [all_true hn]; norm_num
  rw [hx] at h
  unfold mean
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem coordinates {n} (hn : 0<n) :
    coordinateRad hn=1/n ∧ cover (supDist hn) (1/2)=n := by
  classical
  have abs_sign (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
  have all (e : Fin n → Bool) (j : Fin n) :
      |(∑ i, sign (e i)*indicator j i)/n|=1/n := by
    simp [indicator,mul_ite,abs_div,abs_sign]
  constructor
  · simp [coordinateRad,all,mean,nsmul_eq_mul]
  · rw [discrete_cover]
    · simp
    · intro j k
      constructor
      · intro h
        by_contra hn'
        have h' : |indicator j j-indicator k j| ≤ supDist hn j k :=
          Finset.le_sup' (fun i => |indicator j i-indicator k i|) (mem_univ j)
        have he : |indicator j j-indicator k j|=1 := by simp [indicator,hn']
        linarith only [h,h',he]
      · rintro rfl
        simp [supDist]

end
end OMA.S_mo_306747

open OMA.S_mo_306747 in
theorem OMA.solution : type_of% @OMA.S_mo_306747.main := by
  intro n hn
  have hn' : 0<n := by omega
  have h := entropy_lower hn'
  obtain ⟨h₁,h₂⟩ := coordinates hn'
  refine ⟨?_,h,lt_of_lt_of_le ?_ h,h₁,h₂⟩
  · simp [complexity,mean,val]
  · have : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    positivity
