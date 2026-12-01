import OMAStatements.S_mo_272682
import Mathlib
open OMA.S_mo_272682 MeasureTheory ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  classical
  intro Ω _ μ _ n hn B w hw hG hm hc hi
  constructor
  · intro t
    unfold weighted
    rw [integral_finset_sum]
    · simp [integral_const_mul, hm]
    · intro j _
      exact ((hG j).hasGaussianLaw_eval t).integrable.const_mul _
  · intro s t
    let F (u : Time) (j : Fin n) := fun ω => w j u * B j u ω
    have hLP j u : MemLp (B j u) 2 μ := ((hG j).hasGaussianLaw_eval u).memLp (by norm_num)
    have hF u j : MemLp (F u j) 2 μ := (hLP j u).const_mul _
    have he u : weighted B w u = ∑ j, F u j := by ext ω; simp [weighted, F, Finset.sum_apply]
    have htotal : MemLp (∑ j, F t j) 2 μ := by
      simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun j _ => hF t j)
    rw [he s, he t, covariance_sum_left (hF s) htotal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [covariance_sum_right (hF t) (hF s j), Finset.sum_eq_single j]
    · simp only [F, covariance_const_mul_left, covariance_const_mul_right, hc]; ring
    · intro k _ hkj
      have hind : IndepFun (B j s) (B k t) μ := (hi.indepFun hkj.symm).comp (measurable_pi_apply s) (measurable_pi_apply t)
      simp [F, covariance_const_mul_left, covariance_const_mul_right, hind.covariance_eq_zero (hLP j s) (hLP k t)]
    · simp
