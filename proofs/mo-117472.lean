import OMAStatements.S_mo_117472
import Mathlib

open OMA.S_mo_117472

private def A (n : ℕ) : EndQ := if n % 2 = 0 then LinearMap.id else 0
private def B (n : ℕ) : EndQ := if n % 2 = 0 then 0 else LinearMap.id

private theorem casesA (n : ℕ) :
    (out A n = 0 ∧ A n = LinearMap.id) ∨ (out A n = LinearMap.id ∧ A n = 0) := by
  cases n with
  | zero => simp [out, A]
  | succ n =>
    by_cases h : n % 2 = 0
    · have h' : (n+1)%2 ≠ 0 := by omega
      simp [out,A,h,h']
    · have h' : (n+1)%2 = 0 := by omega
      simp [out,A,h,h']

private theorem casesB (n : ℕ) :
    (out B (n+1) = 0 ∧ B (n+1) = LinearMap.id) ∨
    (out B (n+1) = LinearMap.id ∧ B (n+1) = 0) := by
  by_cases h : n % 2 = 0
  · have h' : (n+1)%2 ≠ 0 := by omega
    simp [out,B,h,h']
  · have h' : (n+1)%2 = 0 := by omega
    simp [out,B,h,h']

private theorem rank0 {d : ℕ → EndQ} {n : ℕ}
    (h : (out d n = 0 ∧ d n = LinearMap.id) ∨ (out d n = LinearMap.id ∧ d n = 0)) :
    Module.finrank ℚ (Homology d n) = 0 := by
  have hr := (boundaries d n).finrank_quotient_add_finrank
  change Module.finrank ℚ (Homology d n) + _ = _ at hr
  rcases h with ⟨_, hi⟩ | ⟨hi, _⟩
  · have hb : boundaries d n = ⊤ := by simp [boundaries,hi]
    have e : Module.finrank ℚ (boundaries d n) = Module.finrank ℚ (cycles d n) := by rw [hb, finrank_top]
    omega
  · have hc : cycles d n = ⊥ := by simp [cycles,hi]
    have hz := Submodule.finrank_eq_zero.mpr hc
    omega

theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  rintro ⟨rule, hr⟩
  have ca : ComplexLaw A := by
    intro n
    rcases casesA n with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k]
  have cb : ComplexLaw B := by
    intro n
    cases n with
    | zero => simp [out,B]
    | succ n => rcases casesB n with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k]
  have ha := hr A 2 ca (by norm_num) 1 (fun n _ => rank0 (casesA n))
  have hb := hr B 2 cb (by norm_num) 1 (by
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact rank0 (casesB n))
  have h0 : Module.finrank ℚ (Homology B 0) = 1 := by
    have h := (boundaries B 0).finrank_quotient_add_finrank
    change Module.finrank ℚ (Homology B 0) + _ = _ at h
    have hz : boundaries B 0 = ⊥ := by simp [boundaries,B,Submodule.comap_bot,Submodule.ker_subtype]
    have z := Submodule.finrank_eq_zero.mpr hz
    have hc : cycles B 0 = ⊤ := by simp [cycles,out]
    have t : Module.finrank ℚ (cycles B 0) = 1 := by rw [hc, finrank_top]; exact Module.finrank_self ℚ
    omega
  have he := ha.symm.trans hb
  norm_num [hdet,LinearMap.det_smul,rank0 (casesA 0),h0] at he
