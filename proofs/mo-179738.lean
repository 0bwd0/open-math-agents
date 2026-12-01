import OMAStatements.S_mo_179738
import Mathlib

open OMA.S_mo_179738

private noncomputable def stair (p : P) (x : ℝ) : ℝ :=
  if x < 1/5 then 0 else if x < 2/5 then p.val.1 else if x ≤ 3/5 then p.val.2.1 else if x ≤ 4/5 then p.val.2.2 else 1

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨stair, ?_, ?_, ?_, ?_⟩
  · intro p q h
    have ha := congrFun h (1/5 : ℝ)
    have hb := congrFun h (1/2 : ℝ)
    have hc := congrFun h (4/5 : ℝ)
    norm_num [stair] at ha hb hc
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  · intro p
    refine ⟨by norm_num [stair], by norm_num [stair], ?_⟩
    intro x y hxy
    obtain ⟨ha,hb,hc,hd⟩ := p.property
    unfold stair
    split_ifs <;> linarith
  · intro p q
    obtain ⟨a,b,c,d⟩ := p.property
    obtain ⟨e,f,g,h⟩ := q.property
    let r : P := ⟨(p.val.1*q.val.1, p.val.2.1*q.val.2.1, p.val.2.2*q.val.2.2), mul_nonneg a e, mul_le_mul b f e (a.trans b), mul_le_mul c g (e.trans f) ((a.trans b).trans c), mul_le_one₀ d ((e.trans f).trans g) h⟩
    refine ⟨r, rfl, ?_⟩
    intro x
    dsimp [stair,r]
    split_ifs <;> simp
  · intro p
    obtain ⟨a,b,c,d⟩ := p.property
    let q : P := ⟨(1-p.val.2.2, 1-p.val.2.1, 1-p.val.1), by dsimp; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    refine ⟨q, rfl, ?_⟩
    intro x
    dsimp [stair,q]
    split_ifs <;> linarith
