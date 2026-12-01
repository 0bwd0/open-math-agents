import OMAStatements.S_mo_134127
import Mathlib

open OMA.S_mo_134127
private abbrev V := Fin 3 → ℂ
private abbrev M := Matrix (Fin 3) (Fin 3) ℂ
private def J : M := !![0,1,0;0,0,1;0,0,0]
private def B : M := !![0,0,1;0,0,0;0,0,0]
private def A : Fin 2 → M := ![J,B]
private def v : V := ![1,0,0]
private def W : Submodule ℂ V where
  carrier := {x | x 2 = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x 2 + y 2 = 0; rw [show x 2 = 0 from hx, show y 2 = 0 from hy, add_zero]
  smul_mem' := by intro c x hx; change c * x 2 = 0; rw [show x 2 = 0 from hx, mul_zero]

private theorem comm_scalar (T : M) (h : T * J = J * T) (g : T * J.conjTranspose = J.conjTranspose * T) : ∃ c : ℂ, T = c • 1 := by
  have p (i j : Fin 3) := congrArg (fun X : M => X i j) h
  have q (i j : Fin 3) := congrArg (fun X : M => X i j) g
  refine ⟨T 1 1, Matrix.ext fun i j => ?_⟩
  have h1 := p 0 0
  have h2 := p 1 0
  have h3 := p 0 1
  have h4 := p 1 1
  have h5 := p 1 2
  have h6 := q 0 0
  have h7 := q 0 1
  have h8 := q 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, J, Matrix.conjTranspose_apply] at h1 h2 h3 h4 h5 h6 h7 h8
  clear p q h g
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply] <;> simp [← h2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134127.main) := by
  intro h
  have hv : v ≠ 0 := by intro e; simpa [v] using congrFun e 0
  have hc : Common A v := by
    intro i; refine ⟨0, ?_⟩; funext j; fin_cases i <;> fin_cases j <;> simp [A,J,B,v,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have hu : ∀ w ≠ 0, Common A w → w ∈ Submodule.span ℂ {v} := by
    intro w hw he
    obtain ⟨c,eq⟩ := he 0
    have p := congrFun eq 0
    have q := congrFun eq 1
    have r := congrFun eq 2
    simp [A,J,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at p q r
    have hz : c = 0 := by
      by_contra hn
      have h2 : w 2 = 0 := r.resolve_left hn
      have h1 : w 1 = 0 := (mul_eq_zero.mp (q.symm.trans h2)).resolve_left hn
      have h0 : w 0 = 0 := (mul_eq_zero.mp (p.symm.trans h1)).resolve_left hn
      apply hw; funext i; fin_cases i <;> assumption
    subst c
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w 0, ?_⟩; funext i; fin_cases i <;> simp_all [v]
  have ht : W ≠ ⊤ := by
    intro e
    have hm : (![0,0,1] : V) ∈ W := e ▸ Submodule.mem_top
    change (1 : ℂ) = 0 at hm
    exact one_ne_zero hm
  have hb : W ≠ ⊥ := by
    apply (Submodule.ne_bot_iff W).mpr
    exact ⟨v, by rfl, hv⟩
  have he := h 3 2 (by decide) (by decide) A v hv hc hu (fun T p q => comm_scalar T (p 0) (q 0)) W hb ht (by
    intro i x hx; change (A i).mulVec x 2 = 0; fin_cases i <;> simp [A,J,B,Matrix.mulVec,dotProduct,Fin.sum_univ_three])
  have hm : (![0,1,0] : V) ∈ W := by rfl
  rw [he] at hm
  obtain ⟨c,hh⟩ := Submodule.mem_span_singleton.mp hm
  simpa [v] using congrFun hh 1
