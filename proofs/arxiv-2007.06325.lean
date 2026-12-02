import OMAStatements.S_arxiv_2007_06325
import Mathlib

theorem OMA.W299.covers_le {n : ℕ} (U : Finset (EuclideanSpace ℝ (Fin n)))
    (hU : ∀ u ∈ U, u ∉ convexHull ℝ ((U : Set (EuclideanSpace ℝ (Fin n))) \ {u}))
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (u v : EuclideanSpace ℝ (Fin n))
    (hu : u ∈ U) (hmax : ∀ t ∈ U, f t ≤ f u) (hv : f v < f u)
    (hc : OMA.S_arxiv_2007_06325.Covers U u v) : False := by
  unfold OMA.S_arxiv_2007_06325.Covers at hc
  set T : Set (EuclideanSpace ℝ (Fin n)) := (U : Set (EuclideanSpace ℝ (Fin n))) \ {u}
  have hT : convexHull ℝ T ⊆ {y | f y ≤ f u} := by
    apply convexHull_min
    · intro t ht
      exact hmax t ht.1
    · exact convex_halfSpace_le f.toLinearMap.isLinear _
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he] at hc
    simp only [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hc
    rw [hc] at hv
    exact lt_irrefl _ hv
  · rw [convexHull_insert hne, mem_convexJoin] at hc
    obtain ⟨a, ha, w, hw, hseg⟩ := hc
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨p, q, hp, hq, hpq, hx⟩ := hseg
    have hfw : f w ≤ f u := hT hw
    rcases hp.eq_or_lt with hp0 | hp0
    · subst hp0
      have hq1 : q = 1 := by linarith
      subst hq1
      simp only [zero_smul, one_smul, zero_add] at hx
      rw [hx] at hw
      exact hU u hu hw
    · have hfx : f u = p * f a + q * f w := by
        rw [← hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have : p * f a < p * f u := mul_lt_mul_of_pos_left hv hp0
      have : q * f w ≤ q * f u := mul_le_mul_of_nonneg_left hfw hq
      have h1 : (p + q) * f u = f u := by rw [hpq, one_mul]
      linarith

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06325.main := by
  intro n U V ε hε hU P Q
  constructor
  · rintro ⟨hPQ, hQ⟩
    refine ⟨(subset_convexHull ℝ _).trans hQ, fun u hu => ⟨u, hPQ (subset_convexHull ℝ _ hu), ?_⟩⟩
    exact subset_convexHull ℝ _ (Set.mem_insert u _)
  · rintro ⟨hV, hcov⟩
    refine ⟨?_, convexHull_min hV ((convex_convexHull ℝ _).smul _)⟩
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro u hu
    by_contra huQ
    have hQk : IsCompact Q := V.finite_toSet.isCompact_convexHull ℝ
    have hQc : IsClosed Q := hQk.isClosed
    obtain ⟨f, s, hfs, hsu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQc huQ
    obtain ⟨u', hu', hmax⟩ := U.exists_max_image (fun t => f t) ⟨u, hu⟩
    obtain ⟨v, hvQ, hc⟩ := hcov u' hu'
    have hfu : f u ≤ f u' := hmax u hu
    have hfv : f v < f u' := by
      have := hfs v hvQ
      linarith
    exact OMA.W299.covers_le U hU f u' v hu' hmax hfv hc
