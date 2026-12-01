import OMAStatements.S_mo_321209
import Mathlib
open OMA.S_mo_321209
private def c : C 4 := fun a b i => if i = 1 then (if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0) else 0
private def good (p : Fin 4 × Fin 4 × Fin 4) : Prop := 2 ≤ p.1.val ∧ 2 ≤ p.2.1.val ∧ 2 ≤ p.2.2.val
private instance (p) : Decidable (good p) := by unfold good; infer_instance
set_option maxHeartbeats 2000000 in
private lemma support (v : T 4) : killed c v ↔ ∀ p, ¬good p → v p = 0 := by
 constructor
 · intro h
   have one (i j k : Fin 4) (H : i = 1 ∨ j = 1 ∨ k = 1) : v (i,j,k) = 0 := by
     have E := h 0 i j k
     by_cases I : i = 1 <;> by_cases J : j = 1 <;> by_cases K : k = 1 <;> simp [I,J,K] at H <;> simp [Fin.sum_univ_four,c,I,J,K] at E ⊢ <;> first | linear_combination E | linear_combination E / 2 | linear_combination E / 3
   rintro ⟨i,j,k⟩ H
   by_cases A : i = 1 ∨ j = 1 ∨ k = 1
   · exact one _ _ _ A
   push Not at A
   obtain ⟨I,J,K⟩ := A
   have Z : i = 0 ∨ j = 0 ∨ k = 0 := by
     unfold good at H; simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero] at *; omega
   rcases Z with rfl | rfl | rfl
   · have E := h 1 1 j k; simpa [Fin.sum_univ_four,c,J,K] using E
   · have E := h 1 i 1 k; simpa [Fin.sum_univ_four,c,I,K] using E
   · have E := h 1 i j 1; simpa [Fin.sum_univ_four,c,I,J] using E
 · intro H a i j k
   apply Finset.sum_eq_zero
   intro b _
   by_cases B : b = 0 ∨ b = 1
   · have hb : ¬2 ≤ b.val := by rcases B with rfl | rfl <;> decide
     rw [H (b,j,k) (by simp [good,hb]), H (i,b,k) (by simp [good,hb]), H (i,j,b) (by simp [good,hb])]; simp
   · push Not at B; simp [c,B.1,B.2]
private abbrev G := {p // good p}
private def extend (f : G → ℂ) : T 4 := fun p => if h : good p then f ⟨p,h⟩ else 0
private lemma ext_mem (f : G → ℂ) : extend f ∈ inv3 c := by
 change killed c (extend f)
 apply (support (extend f)).2
 intro p h; simp [extend,h]
private noncomputable def eqv : inv3 c ≃ₗ[ℂ] (G → ℂ) where
 toFun v p := v.val p.val
 invFun f := ⟨extend f, ext_mem f⟩
 left_inv v := by
  apply Subtype.ext; funext p
  change (if h : good p then v.val p else 0) = v.val p
  split
  · rfl
  · rename_i h; exact ((support v.val).1 v.property _ h).symm
 right_inv f := by funext p; change extend f p.val = _; simp [extend,p.property]
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
 refine ⟨4,c,?_,?_,⟨0,1,1,by norm_num [c]⟩,?_,?_⟩
 · intro a b i; unfold c; split_ifs <;> simp_all
 · intro a b d i; simp [Fin.sum_univ_four,c]; split_ifs <;> simp_all
 · intro a b d e i; simp [Fin.sum_univ_four,c]
 · rw [eqv.finrank_eq, Module.finrank_pi]; decide
