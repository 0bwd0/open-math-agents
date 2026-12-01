import OMAStatements.S_mo_410630
import Mathlib

open OMA.S_mo_410630

private noncomputable def pr (r : ℕ) (x : G) : G :=
  if r = 0 then (x.1, 0) else if r < 4 then (0, x.2) else 0

private theorem compat (s : G) : Compatible pr s := by
  intro r x
  constructor
  · by_cases h : r = 0 <;> by_cases k : r < 4 <;> ext <;> simp [pr,h,k]
  · exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_410630.main := by
  classical
  refine ⟨pr, ?_, ?_, ?_, ?_, ?_, fun s _ => compat s, fun s _ => compat s, ?_, ?_, ?_, ?_⟩
  · intro r x y
    by_cases h : r = 0 <;> by_cases k : r < 4 <;> ext <;> simp [pr,h,k]
  · intro r x
    by_cases h : r = 0 <;> by_cases k : r < 4 <;> simp [pr,h,k]
  · intro r hr x
    simp [pr, show r ≠ 0 by omega, not_lt.mpr hr]
  · rintro ⟨u,v⟩
    have hv : v + v = 0 := by revert v; decide
    ext <;> simp [Finset.sum_range_succ,pr,hv]
  · rintro ⟨u,v⟩
    simp [pr,eq_comm]
  · refine ⟨(0,1), ?_, ?_, ?_⟩ <;> norm_num [pr, Prod.ext_iff]
  · norm_num [pr, Prod.ext_iff]
  · let b : Fin 4 → G := ![0,(0,1),(0,1),0]
    refine ⟨0,b,?_,?_,?_⟩
    · intro h
      have := congrArg (fun f : Fin 4 → G => (f 1).2) h
      change (0 : ZMod 2) = 1 at this
      exact zero_ne_one this
    · intro i
      fin_cases i <;> constructor <;> rfl
    · simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
      apply Prod.ext
      · change (0:ℝ)+ (0 + (0 + 0)) = 0 + (0 + (0 + 0)); rfl
      · decide
  · intro K _ ⟨M⟩
    letI := M
    let t : G := (0,1)
    have ht : t ≠ 0 := by norm_num [t,Prod.ext_iff]
    have h : (2:K) • t = 0 := by rw [two_smul]; norm_num [t,Prod.ext_iff]; decide
    have hk : (2:K) = 0 := (smul_eq_zero.mp h).resolve_right ht
    have h' : (2:K) • (1:G) = 0 := by rw [hk,zero_smul]
    rw [two_smul] at h'
    norm_num [Prod.ext_iff] at h'
