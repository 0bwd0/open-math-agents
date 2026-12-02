import OMAStatements.S_mo_472282
import Mathlib

open scoped ContDiff Manifold

namespace W224M472282

open OMA.S_mo_472282

noncomputable def cc (n : ℕ) (y : Fin n ⊕ Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : (i : ℕ) < n then y (Sum.inl ⟨i, h⟩) else 1 - ∑ j, y (Sum.inl j)

noncomputable def ψ (n : ℕ) (y : Fin n ⊕ Fin (n + 1) → ℝ) : ℕ → Fin (n + 1) → ℝ :=
  fun k i => cc n y i * y (Sum.inr i) ^ k

noncomputable def φ (n : ℕ) (M : ↥(momentMatrices (n + 1))) : Fin n ⊕ Fin (n + 1) → ℝ :=
  fun j => match j with
  | Sum.inl i => M.1 0 i.castSucc
  | Sum.inr i => M.1 1 i / M.1 0 i

theorem cc_castSucc (n : ℕ) (y : Fin n ⊕ Fin (n + 1) → ℝ) (i : Fin n) :
    cc n y i.castSucc = y (Sum.inl i) := by
  simp [cc]

theorem cc_last (n : ℕ) (y : Fin n ⊕ Fin (n + 1) → ℝ) :
    cc n y (Fin.last n) = 1 - ∑ j, y (Sum.inl j) := by
  simp [cc]

theorem sum_cc (n : ℕ) (y : Fin n ⊕ Fin (n + 1) → ℝ) : ∑ i, cc n y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cc_castSucc, cc_last]
  ring

theorem continuous_ψ (n : ℕ) : Continuous (ψ n) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  unfold ψ cc
  split_ifs <;> fun_prop

theorem mem_data {n : ℕ} (M : ↥(momentMatrices (n + 1))) :
    ∃ c x : Fin (n + 1) → ℝ, (∑ i, c i) = 1 ∧ (∀ i, 0 < c i) ∧ ∀ k i, M.1 k i = c i * x i ^ k :=
  M.2

theorem continuous_φ (n : ℕ) : Continuous (φ n) := by
  apply continuous_pi
  intro j
  rcases j with i | i
  · exact (continuous_apply i.castSucc).comp ((continuous_apply 0).comp continuous_subtype_val)
  · refine Continuous.div ((continuous_apply i).comp ((continuous_apply 1).comp
      continuous_subtype_val)) ((continuous_apply i).comp ((continuous_apply 0).comp
      continuous_subtype_val)) ?_
    intro M
    obtain ⟨c, x, -, hc, hM⟩ := mem_data M
    show M.1 0 i ≠ 0
    rw [hM]
    simpa using (hc i).ne'

theorem ψφ (n : ℕ) : ψ n ∘ φ n = Subtype.val := by
  funext M
  obtain ⟨c, x, hs, hc, hM⟩ := mem_data M
  funext k i
  simp only [Function.comp_apply, ψ, φ]
  have hcc : cc n (φ n M) i = c i := by
    induction i using Fin.lastCases with
    | last =>
      rw [cc_last]
      simp only [φ, hM, pow_zero, mul_one]
      rw [Fin.sum_univ_castSucc] at hs
      linarith
    | cast i =>
      rw [cc_castSucc]
      show M.1 0 i.castSucc = _
      rw [hM]
      simp
  rw [hcc, hM]
  simp only [hM, pow_one, pow_zero, mul_one]
  rw [mul_div_cancel_left₀ _ (hc i).ne']

theorem range_φ (n : ℕ) : Set.range (φ n) =
    {y | (∀ i, 0 < y (Sum.inl i)) ∧ ∑ i, y (Sum.inl i) < 1} := by
  ext y
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨c, x, hs, hc, hM⟩ := mem_data M
    refine ⟨fun i => ?_, ?_⟩
    · simp only [φ, hM, pow_zero, mul_one]
      exact hc _
    · simp only [φ, hM, pow_zero, mul_one]
      rw [Fin.sum_univ_castSucc] at hs
      linarith [hc (Fin.last n)]
  · rintro ⟨hpos, hsum⟩
    have hccpos : ∀ i, 0 < cc n y i := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [cc_last]; linarith
      | cast i => rw [cc_castSucc]; exact hpos i
    refine ⟨⟨ψ n y, cc n y, fun i => y (Sum.inr i), sum_cc n y, hccpos, fun k i => rfl⟩, ?_⟩
    funext j
    rcases j with i | i
    · simp [φ, ψ, cc_castSucc]
    · simp only [φ, ψ, pow_one, pow_zero, mul_one]
      rw [mul_div_cancel_left₀ _ (hccpos i).ne']

theorem isOpenEmbedding_φ (n : ℕ) : Topology.IsOpenEmbedding (φ n) := by
  have hind : Topology.IsInducing (φ n) :=
    Topology.IsInducing.of_comp (continuous_φ n) (continuous_ψ n)
      (by rw [ψφ]; exact Topology.IsInducing.subtypeVal)
  have hinj : Function.Injective (φ n) := by
    intro a b h
    have := congrArg (ψ n) h
    apply Subtype.ext
    have h1 := congrFun (ψφ n) a
    have h2 := congrFun (ψφ n) b
    simp only [Function.comp_apply] at h1 h2
    rw [← h1, ← h2, this]
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [range_φ]
  have e : {y : Fin n ⊕ Fin (n + 1) → ℝ | (∀ i, 0 < y (Sum.inl i)) ∧ ∑ i, y (Sum.inl i) < 1} =
      (⋂ i, {y : Fin n ⊕ Fin (n + 1) → ℝ | 0 < y (Sum.inl i)}) ∩
        {y | ∑ i, y (Sum.inl i) < 1} := by
    ext y
    simp [Set.mem_iInter]
  rw [e]
  exact IsOpen.inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _))
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const)

noncomputable def eqv (n : ℕ) : (Fin n ⊕ Fin (n + 1) → ℝ) ≃ₗ[ℝ] Model n :=
  (LinearEquiv.funCongrLeft ℝ ℝ
    ((finCongr (by omega : 2 * n + 1 = n + (n + 1))).trans finSumFinEquiv.symm)).trans
    (WithLp.linearEquiv 2 ℝ (Fin (2 * n + 1) → ℝ)).symm

theorem nonempty_mm (n : ℕ) : Nonempty ↥(momentMatrices (n + 1)) := by
  refine ⟨⟨fun k i => (1 / ((n : ℝ) + 1)) * (0 : ℝ) ^ k, fun _ => 1 / ((n : ℝ) + 1),
    fun _ => 0, ?_, fun _ => by positivity, fun k i => rfl⟩⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end W224M472282

open W224M472282 in
theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  have h : Topology.IsOpenEmbedding ((eqv n).toContinuousLinearEquiv.toHomeomorph ∘ φ n) :=
    (eqv n).toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_φ n)
  haveI := nonempty_mm n
  refine ⟨h.singletonChartedSpace, ?_⟩
  letI := h.singletonChartedSpace
  haveI := h.singleton_hasGroupoid (contDiffGroupoid ∞ 𝓘(ℝ, OMA.S_mo_472282.Model n))
  exact IsManifold.mk' _ _ _
