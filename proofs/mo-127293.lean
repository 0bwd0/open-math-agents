import OMAStatements.S_mo_127293
import Mathlib

open OMA.S_mo_127293

private lemma sr_algHom_ext {K : Type*} [Field K] {n : ℕ}
    {Δ : FinSimplicialComplex n} {R : Type*} [CommSemiring R] [Algebra K R]
    {φ ψ : StanleyReisnerRing K Δ →ₐ[K] R}
    (h : ∀ j : Fin n,
      φ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X j)) =
      ψ (Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ) (MvPolynomial.X j))) :
    φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  exact h j

theorem OMA.solution : type_of% @OMA.S_mo_127293.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro n m Δ Δ' f hf
    let gpoly : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval (fun j : Fin m =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
          (MvPolynomial.X i : MvPolynomial (Fin n) K))
    let q : MvPolynomial (Fin n) K →ₐ[K] StanleyReisnerRing K Δ :=
      Ideal.Quotient.mkₐ K (stanleyReisnerIdeal K Δ)
    let ψ : MvPolynomial (Fin m) K →ₐ[K] StanleyReisnerRing K Δ := q.comp gpoly
    have hker : ∀ p ∈ stanleyReisnerIdeal K Δ', ψ p = 0 := by
      intro p hp
      have hmem : gpoly p ∈ stanleyReisnerIdeal K Δ := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro r hr
          rcases hr with ⟨τ, hτ, rfl⟩
          have hprod : gpoly (faceMonomial K τ) =
              ∏ j ∈ τ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
                (MvPolynomial.X i : MvPolynomial (Fin n) K) := by
            simp [faceMonomial, gpoly, map_prod]
          rw [hprod, Finset.prod_sum]
          refine Ideal.sum_mem _ fun c hc => ?_
          rw [Finset.mem_pi] at hc
          let σ : Finset (Fin n) := τ.attach.image (fun j => c j.1 j.2)
          have hinj : Set.InjOn (fun j : {x // x ∈ τ} => c j.1 j.2)
              (τ.attach : Set {x // x ∈ τ}) := by
            intro j₁ _ j₂ _ heq
            dsimp only at heq
            have h1 : f (c j₁.1 j₁.2) = j₁.1 := (Finset.mem_filter.mp (hc j₁.1 j₁.2)).2
            have h2 : f (c j₂.1 j₂.2) = j₂.1 := (Finset.mem_filter.mp (hc j₂.1 j₂.2)).2
            exact Subtype.ext (by rw [← h1, ← h2, heq])
          have hmon : (∏ j ∈ τ.attach, (MvPolynomial.X (c j.1 j.2) : MvPolynomial (Fin n) K)) =
              faceMonomial K σ := by
            unfold faceMonomial
            rw [Finset.prod_image (fun a ha b hb hab => hinj ha hb hab)]
          rw [hmon]
          have himg : σ.image f = τ := by
            ext j
            simp only [σ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨_, ⟨j', hj', rfl⟩, rfl⟩
              rw [(Finset.mem_filter.mp (hc j' hj')).2]
              exact hj'
            · intro hj
              exact ⟨c j hj, ⟨j, hj, rfl⟩, (Finset.mem_filter.mp (hc j hj)).2⟩
          have hσ : σ ∉ Δ.faces := by
            intro hmemΔ
            exact hτ (himg ▸ hf σ hmemΔ)
          exact Ideal.subset_span ⟨σ, hσ, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [map_add]
          exact Ideal.add_mem _ hx hy
        · intro a x _ hx
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ hx
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    refine ⟨Ideal.Quotient.liftₐ (stanleyReisnerIdeal K Δ') ψ hker, ?_, ?_⟩
    · intro j
      change ψ (MvPolynomial.X j) = _
      simp [ψ, gpoly, q]
    · intro φ hφ
      apply sr_algHom_ext
      intro j
      rw [hφ j]
      change _ = ψ (MvPolynomial.X j)
      simp [ψ, gpoly, q]
  · intro n Δ φ hφ
    apply sr_algHom_ext
    intro j
    rw [hφ j]
    simp [Finset.filter_eq']
  · intro n m l Δ Δ' Δ'' f g φf φg φgf hφf hφg hφgf
    apply sr_algHom_ext
    intro k
    rw [hφgf k, AlgHom.comp_apply, hφg k, map_sum]
    simp_rw [hφf]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨f i, h, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    · intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
