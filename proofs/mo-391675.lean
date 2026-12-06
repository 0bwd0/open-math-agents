import OMAStatements.S_mo_391675
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Characterization of weak-* density of subspaces and dual unit ball density

Proves `OMA.S_mo_391675.main` for any real normed space `E` and subspace
`M : Submodule ℝ (WeakDual ℝ E)`:
1. `M` is weak-* dense in `WeakDual ℝ E` iff `M` separates points of `E`
   (`∀ x, (∀ f ∈ M, f x = 0) → x = 0`).
2. `M ∩ dualBall E` is weak-* dense in `dualBall E` iff `M ∩ dualBall E`
   norms `E` (`∀ x r, r < ‖x‖ → ∃ f ∈ M ∩ dualBall E, r < f x`).

Both backward implications reduce weak-* closed convex separation to
`geometric_hahn_banach_closed_point` on a finite-dimensional restriction
`S → ℝ` determined by a weak-* neighborhood of `φ`, reconstructing the
separating continuous linear functional as evaluation at `x : E`.
-/

namespace OMA.P_mo_391675

open Set OMA.S_mo_391675

private lemma weakDual_eval_injective (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Injective (topDualPairing ℝ E) := by
  intro f g h
  ext x
  exact congrArg (fun l : E →ₗ[ℝ] ℝ => l x) h

private lemma weakDual_hahn_banach_closed_point (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (WeakDual ℝ E)} (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {φ : WeakDual ℝ E} (hφ : φ ∉ K) :
    ∃ (x : E) (u : ℝ), (∀ f ∈ K, f x < u) ∧ u < φ x := by
  classical
  have hKc : Kᶜ ∈ nhds φ := hK_closed.isOpen_compl.mem_nhds hφ
  have hind : Topology.IsInducing (fun (x : WeakDual ℝ E) (y : E) => x y) :=
    (WeakBilin.isEmbedding (B := topDualPairing ℝ E) (weakDual_eval_injective E)).isInducing
  rw [hind.nhds_eq_comap, nhds_pi, Filter.mem_comap] at hKc
  rcases hKc with ⟨t, ht, hsub⟩
  rw [Filter.mem_pi'] at ht
  rcases ht with ⟨S, U, hU, hpi⟩
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    rcases hK_ne with ⟨f, hf⟩
    have hf_mem : (fun y : E => f y) ∈ Set.pi (∅ : Finset E) U := by
      simp
    exact hsub (hpi hf_mem) hf
  have hδ : ∀ y : S, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (φ y.1) ε ⊆ U y.1 := fun y =>
    Metric.mem_nhds_iff.mp (hU y.1)
  choose δ hδ_pos hδ_sub using hδ
  have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun y _ => hδ_pos y
  have hε_le : ∀ y : S, ε ≤ δ y := fun y => Finset.inf'_le δ (Finset.mem_univ y)
  let T : WeakDual ℝ E →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun ψ i => ψ i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnot_mem : T φ ∉ closure (T '' K) := by
    intro hcl
    rcases Metric.mem_closure_iff.mp hcl ε hε_pos with ⟨v, ⟨f, hfK, rfl⟩, hv⟩
    have hf_pi : (fun y : E => f y) ∈ Set.pi (S : Set E) U := by
      intro y hy
      have hdist : dist (T φ ⟨y, hy⟩) (T f ⟨y, hy⟩) < ε :=
        lt_of_le_of_lt (dist_le_pi_dist (T φ) (T f) ⟨y, hy⟩) hv
      have hball : f y ∈ Metric.ball (φ y) (δ ⟨y, hy⟩) := by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hdist (hε_le ⟨y, hy⟩)
      exact hδ_sub ⟨y, hy⟩ hball
    exact hsub (hpi hf_pi) hfK
  have hTK_conv : Convex ℝ (closure (T '' K)) := (hK_conv.linear_image T).closure
  rcases geometric_hahn_banach_closed_point hTK_conv isClosed_closure hnot_mem with
    ⟨g, u, hgK, hgφ⟩
  let x : E := ∑ i : S, g (Pi.single i 1) • i.1
  have hgx : ∀ ψ : WeakDual ℝ E, g (T ψ) = ψ x := by
    intro ψ
    have hT_eq : T ψ = ∑ i : S, ψ i.1 • Pi.single i (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    calc
      g (T ψ) = g (∑ i : S, ψ i.1 • Pi.single i (1 : ℝ)) := by rw [hT_eq]
      _ = ∑ i : S, ψ i.1 * g (Pi.single i (1 : ℝ)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ i : S, g (Pi.single i (1 : ℝ)) * ψ i.1 := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ψ x := by
            dsimp only [x]
            simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨x, u, fun f hfK => ?_, ?_⟩
  · rw [← hgx f]
    exact hgK (T f) (subset_closure ⟨f, hfK, rfl⟩)
  · rw [← hgx φ]
    exact hgφ

private lemma isClosed_dualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (dualBall E) := by
  have heq : dualBall E = ⋂ x : E, {φ : WeakDual ℝ E | |φ x| ≤ ‖x‖} := by
    ext φ
    simp only [dualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      Set.mem_iInter, Set.mem_ofPred_eq]
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    simp only [one_mul]
    constructor
    · intro h x
      simpa [Real.norm_eq_abs, WeakDual.toStrongDual_apply] using h x
    · intro h x
      simpa [Real.norm_eq_abs, WeakDual.toStrongDual_apply] using h x
  rw [heq]
  refine isClosed_iInter fun x => ?_
  exact isClosed_le (WeakDual.eval_continuous x).abs continuous_const

private lemma convex_dualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ (dualBall E) := by
  let L : WeakDual ℝ E →ₗ[ℝ] StrongDual ℝ E := WeakDual.toStrongDual.toLinearMap
  change Convex ℝ (L ⁻¹' Metric.closedBall 0 1)
  exact (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage L

private lemma weak_dense_iff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ (WeakDual ℝ E)) :
    Dense (M : Set (WeakDual ℝ E)) ↔ ∀ x : E, (∀ f ∈ M, f x = 0) → x = 0 := by
  constructor
  · intro hdense x hx
    by_contra hx0
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    rcases exists_dual_vector ℝ x hnorm with ⟨g, _, hgx⟩
    let φ : WeakDual ℝ E := WeakDual.toStrongDual.symm g
    have hker : {ψ : WeakDual ℝ E | ψ x = 0} = Set.univ := by
      have hcl : IsClosed {ψ : WeakDual ℝ E | ψ x = 0} :=
        isClosed_singleton.preimage (WeakDual.eval_continuous x)
      have hsub : (M : Set (WeakDual ℝ E)) ⊆ {ψ : WeakDual ℝ E | ψ x = 0} := hx
      have hclo := closure_minimal hsub hcl
      rw [hdense.closure_eq] at hclo
      exact Set.univ_subset_iff.mp hclo
    have hφ0 : φ x = 0 := by
      have hmem : φ ∈ ({ψ : WeakDual ℝ E | ψ x = 0} : Set (WeakDual ℝ E)) := by
        rw [hker]; trivial
      exact hmem
    have hφ_eq : φ x = g x := by
      rw [← WeakDual.toStrongDual_apply φ x]
      simp [φ]
    rw [hφ_eq, hgx] at hφ0
    exact hnorm hφ0
  · intro hsep
    rw [dense_iff_closure_eq]
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro φ _
    by_contra hφ
    have hne : (closure (M : Set (WeakDual ℝ E))).Nonempty := ⟨0, subset_closure M.zero_mem⟩
    have hconv : Convex ℝ (closure (M : Set (WeakDual ℝ E))) := M.convex.closure
    rcases weakDual_hahn_banach_closed_point E hne hconv isClosed_closure hφ with
      ⟨x, u, hxK, hxφ⟩
    have h0 : (0 : WeakDual ℝ E) x < u := hxK 0 (subset_closure M.zero_mem)
    have h0_eq : (0 : WeakDual ℝ E) x = 0 := rfl
    have hu_pos : 0 < u := by rwa [h0_eq] at h0
    have hfx0 : ∀ f ∈ M, f x = 0 := by
      intro f hf
      by_contra hne0
      let t : ℝ := u / f x
      have htf : (t • f) ∈ M := M.smul_mem t hf
      have hlt : (t • f) x < u := hxK (t • f) (subset_closure htf)
      have heq : (t • f) x = u := by
        change t * f x = u
        dsimp only [t]
        exact div_mul_cancel₀ u hne0
      linarith
    have hx_zero : x = 0 := hsep x hfx0
    subst hx_zero
    simp only [map_zero] at hxφ
    linarith

private lemma dualBall_dense_iff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ (WeakDual ℝ E)) :
    closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) = dualBall E ↔
      ∀ (x : E) (r : ℝ), r < ‖x‖ →
        ∃ f ∈ (M : Set (WeakDual ℝ E)) ∩ dualBall E, r < f x := by
  have h0ball : (0 : WeakDual ℝ E) ∈ dualBall E := by
    simp [dualBall]
  constructor
  · intro hclos x r hr
    by_cases hx0 : x = 0
    · subst hx0
      rw [norm_zero] at hr
      refine ⟨0, ⟨M.zero_mem, h0ball⟩, ?_⟩
      simpa using hr
    · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      rcases exists_dual_vector ℝ x hnorm with ⟨g, hg1, hgx⟩
      let φ : WeakDual ℝ E := WeakDual.toStrongDual.symm g
      have hφ_ball : φ ∈ dualBall E := by
        simp [dualBall, φ, hg1]
      have hφ_cl : φ ∈ closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) := by
        rw [hclos]; exact hφ_ball
      have hφ_val : φ x = ‖x‖ := by
        rw [← WeakDual.toStrongDual_apply φ x]
        simp [φ, hgx]
      have hopen : IsOpen {ψ : WeakDual ℝ E | r < ψ x} :=
        isOpen_lt continuous_const (WeakDual.eval_continuous x)
      have hmem_open : φ ∈ {ψ : WeakDual ℝ E | r < ψ x} := by
        change r < φ x
        rw [hφ_val]
        exact hr
      rcases mem_closure_iff.mp hφ_cl {ψ : WeakDual ℝ E | r < ψ x} hopen hmem_open with
        ⟨f, hf_open, hf_inter⟩
      exact ⟨f, hf_inter, hf_open⟩
  · intro hnorm
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_right (isClosed_dualBall E)
    · intro φ hφ_ball
      by_contra hφ_not
      let K : Set (WeakDual ℝ E) := closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E)
      have hK_ne : K.Nonempty := ⟨0, subset_closure ⟨M.zero_mem, h0ball⟩⟩
      have hK_conv : Convex ℝ K := (M.convex.inter (convex_dualBall E)).closure
      rcases weakDual_hahn_banach_closed_point E hK_ne hK_conv isClosed_closure hφ_not with
        ⟨x, u, hxK, hxφ⟩
      have hφ_norm : ‖WeakDual.toStrongDual φ‖ ≤ 1 := by
        simpa [dualBall] using hφ_ball
      have hφ_le : φ x ≤ ‖x‖ := by
        have h1 : ‖(WeakDual.toStrongDual φ) x‖ ≤ ‖WeakDual.toStrongDual φ‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
        have h2 : ‖WeakDual.toStrongDual φ‖ * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg x)
        have h3 : φ x ≤ ‖(WeakDual.toStrongDual φ) x‖ := by
          rw [Real.norm_eq_abs, WeakDual.toStrongDual_apply]
          exact le_abs_self (φ x)
        linarith
      have hu_lt : u < ‖x‖ := lt_of_lt_of_le hxφ hφ_le
      rcases hnorm x u hu_lt with ⟨f, hf_inter, huf⟩
      have hfu : f x < u := hxK f (subset_closure hf_inter)
      linarith

end OMA.P_mo_391675

/-- Proves `OMA.S_mo_391675.main` via finite-dimensional weak-* separation
(`weakDual_hahn_banach_closed_point`) and `exists_dual_vector`. -/
theorem OMA.solution : type_of% @OMA.S_mo_391675.main :=
  fun E _ _ M => ⟨OMA.P_mo_391675.weak_dense_iff E M, OMA.P_mo_391675.dualBall_dense_iff E M⟩
