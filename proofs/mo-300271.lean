import OMAStatements.S_mo_300271
import Mathlib
open OMA.S_mo_300271
private def T (a : ℤ) : M := !![1,a;0,1]
private lemma calcT (a : ℤ) (A : M) (j : Fin 2) : (T a * A) 0 j = A 0 j + a * A 1 j ∧ (T a * A) 1 j = A 1 j := by simp [T, Matrix.mul_apply, Fin.sum_univ_two]
private lemma tm (a b : ℤ) : T a * T b = T (a+b) := by ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
private def u (a : ℤ) : G := ⟨T a, by simp [T, Matrix.det_fin_two]⟩
private def H (d : ℤ) : Subgroup G where
 carrier := {g | ∃ k : ℤ, (g : M) = T (d*k)}
 one_mem' := by use 0; ext i j; fin_cases i <;> fin_cases j <;> simp [T]
 mul_mem' := by rintro g h ⟨k,hk⟩ ⟨l,hl⟩; use k+l; change (g : M)*(h : M)=_; rw [hk,hl,tm,mul_add]
 inv_mem' := by
  rintro g ⟨k,hk⟩; use -k
  have he : g * u (d * -k) = 1 := by
   apply Subtype.ext; change (g : M)*T _ = 1; rw [hk,tm]; simp; ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  exact congrArg (fun z : G => (z : M)) (inv_eq_of_mul_eq_one_right he)
private lemma stable (n a : ℤ) {A : M} (h : A ∈ ambient n) : T a * A ∈ ambient n := by
 obtain ⟨hd,hp⟩ := h
 refine ⟨?_, ?_⟩
 · rw [Matrix.det_mul, hd, show (T a).det = 1 from (u a).property, one_mul]
 · intro k hk; apply hp k; intro i j
   have h0 := hk 0 j; have h1 := hk 1 j
   rw [(calcT ..).1] at h0; rw [(calcT ..).2] at h1
   fin_cases i
   · simpa using dvd_sub h0 (dvd_mul_of_dvd_right h1 a)
   · exact h1
theorem OMA.solution : type_of% @OMA.S_mo_300271.main := by
 constructor
 · intro n d hn hd
   let X : Set M := {A | A ∈ ambient n ∧ A 1 0 = 0 ∧ 0 < A 0 0 ∧ d ∣ A 0 1}
   refine ⟨H d,X,fun A h => h.1,fun A h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,?_,?_⟩
   · rintro g ⟨k,hk⟩ A ⟨ha,hz,hr,hs⟩; rw [hk]; refine ⟨stable _ _ ha, (calcT ..).2.trans hz, ?_, ?_⟩
     · rw [(calcT ..).1,hz]; simpa using hr
     · rw [(calcT ..).1]; exact dvd_add hs (dvd_mul_of_dvd_left (dvd_mul_right d k) _)
   · rintro A ⟨ha,hz,hr,hs⟩
     have hdet := ha.1; rw [Matrix.det_fin_two,hz] at hdet
     have ht : 0 < A 1 1 := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le h]
     let p := d * A 1 1
     have hp : 0 < p := mul_pos hd ht
     let k := -(A 0 1 / p)
     let B := T (d*k)*A
     have hb : B 0 1 = A 0 1 % p := by rw [show B 0 1 = _ from (calcT ..).1,Int.emod_def]; dsimp [p,k]; ring
     refine ⟨B, ⟨⟨stable _ _ ha,(calcT ..).2.trans hz,?_,?_,?_,?_⟩,u (d*k),⟨k,rfl⟩,rfl⟩,?_⟩
     · dsimp [B]; rw [(calcT ..).1,hz]; simpa using hr
     · dsimp [B]; rw [(calcT ..).1]; exact dvd_add hs (dvd_mul_of_dvd_left (dvd_mul_right d k) _)
     · rw [hb]; exact Int.emod_nonneg _ hp.ne'
     · rw [hb,show B 1 1 = A 1 1 from (calcT ..).2]; exact Int.emod_lt_of_pos _ hp
     · rintro C ⟨hc,g,⟨l,hl⟩,rfl⟩; rw [hl] at hc ⊢
       have ht' := (calcT (d*l) A 1).2
       have lo := hc.2.2.2.2.1; have hi := hc.2.2.2.2.2
       rw [ht'] at hi
       ext i j; fin_cases i <;> fin_cases j
       · simp [B,(calcT ..).1,hz]
       · change (T (d*l)*A) 0 1 = B 0 1; rw [hb, ← Int.emod_eq_of_lt lo hi, (calcT ..).1, show d*l*A 1 1 = l*p by dsimp [p]; ring]
         exact Int.add_mul_emod_self_right _ _ _
       · exact (calcT ..).2.trans (calcT ..).2.symm
       · exact (calcT ..).2.trans (calcT ..).2.symm
 · intro all
   obtain ⟨J,-,-,cov⟩ := all 2 2 (by decide) (by decide)
   let A : M := !![1,1;0,2]
   have ha : A ∈ ambient 2 := ⟨by decide, fun k h => h 0 0⟩
   obtain ⟨B,⟨hb,g,hg,rfl⟩,-⟩ := cov A ha
   have hz := hb.2.1; have hs := hb.2.2.2.1
   have detg : (g : M).det = 1 := g.property
   simp [A,Matrix.mul_apply,Fin.sum_univ_two] at hz hs
   rw [Matrix.det_fin_two, hz] at detg
   obtain ⟨v,hv⟩ := hs
   rw [hv] at detg
   have hdiv : (2:ℤ) ∣ 1 := by
     use v * (g : M) 1 1
     linarith only [detg]
   norm_num at hdiv
