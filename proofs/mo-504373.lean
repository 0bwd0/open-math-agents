import OMAStatements.S_mo_504373
import Mathlib
open Complex
private theorem zeta_merom (w : ℂ) : MeromorphicAt riemannZeta w := by
  by_cases h : w = 1
  · subst w
    have ha : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) 1 := analyticAt_id.sub analyticAt_const
    apply (ha.meromorphicAt.inv.mul ((differentiable_riemannZeta₁.analyticAt 1).meromorphicAt)).congr
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (riemannZeta_eq_inv_sub_mul hx).symm
  · exact (analyticOn_riemannZeta w h).meromorphicAt

theorem OMA.solution : type_of% @OMA.S_mo_504373.main := by
  intro k hk
  refine ⟨fun s ↦ riemannZeta (k*s), ?_, ?_, ?_⟩
  · intro s hs
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h : 1 < ((k:ℂ)*s).re := by simp; nlinarith
    have ht : HasSum (LSeries.term 1 (k*s)) (LSeries 1 (k*s)) := (LSeriesSummable_one_iff.mpr h : Summable _).hasSum
    rw [LSeries_one_eq_riemannZeta h] at ht
    have hu := (hasSum_nat_add_iff' 1).mpr ht
    simpa only [Finset.sum_range_one, LSeries.term, if_pos rfl, if_true, sub_zero, Nat.add_one_ne_zero, if_false, Pi.one_apply, Complex.natCast_cpow_natCast_mul, Nat.cast_pow] using hu
  · intro z
    exact (zeta_merom _).comp_analyticAt (analyticAt_const.mul analyticAt_id)
  · intro n hn
    refine ⟨(-1)^(n*k+1)*2^(2*(n*k)-1)*bernoulli (2*(n*k)) / (2*(n*k)).factorial, ?_⟩
    change riemannZeta _ = _
    rw [show (k:ℂ)*(2*n) = 2*((n*k:ℕ):ℂ) by push_cast; ring, riemannZeta_two_mul_nat (Nat.mul_ne_zero (by omega) (by omega))]
    push_cast
    rw [Nat.mul_assoc]
    ring
