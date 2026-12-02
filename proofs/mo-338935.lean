import OMAStatements.S_mo_338935
import Mathlib

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_338935.main := by
  intro p hp f
  classical
  let F := ZMod p
  let d := Nat.sqrt (2*p-1)
  let I := Σ i : Fin (d+1), Fin (d+1-i.val)
  have hd₁ : d^2 < 2*p := by
    have h : d^2 ≤ 2*p-1 := Nat.sqrt_le' _
    have hpos := hp.out.pos
    omega
  have hd₂ : 2*p ≤ (d+1)^2 := by
    have h : 2*p-1 < (d+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have hsum (r : ℕ) : 2*(∑ i : Fin (r+1), (r+1-i.val)) = (r+1)*(r+2) := by
    induction r with
    | zero => simp [Fin.sum_univ_succ]
    | succ r ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      have he : (∑ i : Fin (r+1), (r+1+1-(i.val+1))) =
          ∑ i : Fin (r+1), (r+1-i.val) := by
        apply sum_congr rfl
        intro i _
        omega
      rw [he]
      nlinarith
  have hI : p < Fintype.card I := by
    have he : 2 * Fintype.card I = (d+1)*(d+2) := by
      simpa [I, Fintype.card_sigma] using hsum d
    nlinarith
  let m (i : I) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 i.1.val + Finsupp.single 1 i.2.val
  have hm : Function.Injective m := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have e₀ := congrArg (fun v : Fin 2 →₀ ℕ => v 0) h
    have e₁ := congrArg (fun v : Fin 2 →₀ ℕ => v 1) h
    have ei : i = i' := Fin.ext (by simpa [m] using e₀)
    subst i'
    have ej : j = j' := Fin.ext (by simpa [m] using e₁)
    subst j'
    rfl
  let M (i : I) : MvPolynomial (Fin 2) F := monomial (m i) 1
  let L := Finsupp.linearCombination F M
  have hL : Function.Injective L := by
    have h := (basisMonomials (Fin 2) F).linearIndependent.comp m hm
    apply LinearMap.ker_eq_bot.mp
    simpa only [linearIndependent_iff_ker, Function.comp_def, coe_basisMonomials, M, L] using h
  let E : MvPolynomial (Fin 2) F →ₗ[F] (F → F) := LinearMap.pi fun x =>
    (aeval ![x,f x]).toLinearMap
  let T := E.comp L
  have hT : ¬ Function.Injective T := by
    intro h
    have hb := T.finrank_le_finrank_of_injective h
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, ZMod.card] at hb
    exact hI.not_ge hb
  obtain ⟨v,hv,hTv⟩ : ∃ v, v ≠ 0 ∧ T v = 0 := by
    by_contra! h
    apply hT
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker_eq_bot').mpr
    intro v hv
    by_contra hne
    exact h v hne hv
  let P := L v
  have hP : P ≠ 0 := fun h => hv (hL (h.trans (map_zero L).symm))
  have hdeg (i : I) : (M i).totalDegree ≤ d := by
    apply (totalDegree_monomial_le _ _).trans
    change (m i).degree ≤ d
    have hm' : (m i).degree = i.1.val + i.2.val := by
      dsimp only [m]
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    rw [hm']
    have hh := i.2.isLt
    omega
  have hdegree : P.totalDegree ≤ d := by
    apply (mem_restrictTotalDegree (Fin 2) d P).mp
    change L v ∈ restrictTotalDegree (Fin 2) F d
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      ((mem_restrictTotalDegree (Fin 2) d (M i)).mpr (hdeg i))
  refine ⟨d, Real.lt_sqrt_of_sq_lt (by exact_mod_cast hd₁), P, hP, hdegree, ?_⟩
  intro x
  have hx := congrFun hTv x
  change MvPolynomial.aeval ![x,f x] P = 0 at hx
  simpa only [MvPolynomial.aeval_eq_eval] using hx
