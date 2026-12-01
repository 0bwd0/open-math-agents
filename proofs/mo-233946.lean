import OMAStatements.S_mo_233946
import Mathlib

open OMA.S_mo_233946

private theorem recover {n : ℕ} [NeZero n] (x : Idx n → ℂ) (i j : Idx n) :
    chord (ZMod.dft x) i j = x j - x i := by
  have h (a : Idx n) : (n : ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (k*a) * ZMod.dft x k = x a := by
    have hh := ZMod.invDFT_apply (ZMod.dft x) a
    change (ZMod.dft.symm (ZMod.dft x)) a = _ at hh
    simpa [smul_eq_mul] using hh.symm
  simp only [chord, sub_mul, Finset.sum_sub_distrib, mul_sub, h]

theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n _ hn x
  dsimp only
  have hs : SimpleLoop x ↔ spectralSimple (ZMod.dft x) := by
    constructor
    · intro h i j t u ht hu he
      simp only [recover] at he
      let p : Idx n × Set.Ico (0 : ℝ) 1 := (i, ⟨t,ht⟩)
      let q : Idx n × Set.Ico (0 : ℝ) 1 := (j, ⟨u,hu⟩)
      have hp : tracePoint x p = tracePoint x q := by
        simp only [tracePoint,p,q]
        linear_combination he
      have eqp := h hp
      exact ⟨congrArg Prod.fst eqp, congrArg (fun r : Idx n × Set.Ico (0 : ℝ) 1 => r.2.val) eqp⟩
    · intro h ⟨i,t,ht⟩ ⟨j,u,hu⟩ he
      simp only [tracePoint] at he
      obtain ⟨hij, htu⟩ := h i j t u ht hu (by simp only [recover]; linear_combination he)
      subst j
      subst u
      rfl
  exact ⟨hs, by simp only [ConvexLoop, recover, hs]⟩
