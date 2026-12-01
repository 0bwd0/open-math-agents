import OMAStatements.S_mo_330131
import Mathlib
open IntermediateField Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_330131.main := by
  let x : RatFunc ℂ := RatFunc.X
  let i := algebraMap (ℂ[X]) (RatFunc ℂ)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hc (c : ℂ) : i (C c) = algebraMap ℂ (RatFunc ℂ) c := rfl
  have hx : i X = x := rfl
  have hn : x ≠ 0 := RatFunc.X_ne_zero
  have he (p : ℂ[X]) : i (p.comp (X^2)) = aeval (x^2) p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_comp,hp,hq]
    | monomial n a => rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]; simp [hc,hx]
  refine ⟨x^2, ?_, ?_⟩
  · rintro ⟨c,h⟩
    have hh : (C c : ℂ[X]) = X^2 := hi (by simpa only [hc,map_pow,hx] using h)
    simpa using congrArg natDegree hh
  · intro h
    have hm : x ∈ adjoin ℂ {x^2} := h (subset_adjoin ℂ _ (Set.mem_singleton x))
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff ℂ x).mp hm
    have hq : aeval (x^2) q ≠ 0 := by intro hz; rw [hz,div_zero] at hpq; exact hn hpq
    have hq' : q.comp (X^2) ≠ 0 := by intro hz; exact hq (by rw [← he,hz,map_zero])
    have hh : X * q.comp (X^2) = p.comp (X^2) := hi (by rw [map_mul,hx,he,he]; exact (eq_div_iff hq).mp hpq)
    have hd := congrArg natDegree hh
    rw [natDegree_mul X_ne_zero hq',natDegree_X,natDegree_comp,natDegree_comp] at hd
    simp only [natDegree_pow,natDegree_X, mul_one] at hd
    omega
