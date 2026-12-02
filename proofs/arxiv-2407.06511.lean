import OMAStatements.S_arxiv_2407_06511
import Mathlib

theorem OMA.W299.evalSeries_add {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} (z w : Fin n → K) :
    OMA.S_arxiv_2407_06511.evaluationSeries (z + w) =
      OMA.S_arxiv_2407_06511.evaluationSeries z * OMA.S_arxiv_2407_06511.evaluationSeries w := by
  unfold OMA.S_arxiv_2407_06511.evaluationSeries
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_mul, PowerSeries.exp_mul_exp_eq_exp_add, Pi.add_apply]

open scoped Pointwise in
theorem OMA.W299.mem_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (Z W : Set (Fin n → K)) (F G : MvPowerSeries (Fin n) K)
    (hF : F ∈ OMA.S_arxiv_2407_06511.inverseSystem Z)
    (hG : G ∈ OMA.S_arxiv_2407_06511.inverseSystem W) :
    F * G ∈ OMA.S_arxiv_2407_06511.inverseSystem (Z + W) := by
  have h := Submodule.mul_mem_mul hF hG
  unfold OMA.S_arxiv_2407_06511.inverseSystem at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨z, hz, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨z + w, Set.add_mem_add hz hw, OMA.W299.evalSeries_add z w⟩

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06511.main := by
  intro K _ _ n Z W _ _ d e f g hf hg
  obtain ⟨F, hF, hFd, rfl⟩ := hf
  obtain ⟨G, hG, hGe, rfl⟩ := hg
  refine ⟨F * G, OMA.W299.mem_mul Z W F G hF hG, ?_, ?_⟩
  · calc ((d + e : ℕ) : ℕ∞) = (d : ℕ∞) + (e : ℕ∞) := by push_cast; rfl
      _ ≤ F.order + G.order := add_le_add hFd hGe
      _ ≤ (F * G).order := MvPowerSeries.le_order_mul
  · exact MvPowerSeries.homogeneousComponent_mul_of_le_order hFd hGe
