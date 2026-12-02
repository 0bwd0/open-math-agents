import OMAStatements.S_mo_480367
import Mathlib

open OMA.S_mo_480367 OnePoint in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480367.main) := by
  intro h
  let N : OnePoint ℕ → Subgroup PUnit := fun _ => ⊥
  obtain ⟨L, -, hL, -, -⟩ := h PUnit N (fun _ _ => rfl) antitone_const
    (fun _ => inferInstance) (by
      have hinj : Function.Injective (fun x : Bundle N => x.1) := by
        rintro ⟨k, a⟩ ⟨k', b⟩ hk
        simp only at hk
        subst hk
        congr 1
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        rfl
      have hc : Continuous (fun x : Bundle N => x.1) := by
        rw [continuous_coinduced_dom]
        exact continuous_fst
      exact T2Space.of_injective_continuous hinj hc)
  set f := L (MonoidAlgebra.of ℂ PUnit 1)
  have hf : Continuous f := f.continuous
  have hp : Continuous (fun k : OnePoint ℕ => point N k 1) :=
    (continuous_coinduced_rng (f := fun p : OnePoint ℕ × PUnit => point N p.1 p.2)).comp (Continuous.prodMk_left 1)
  have ht : Filter.Tendsto (fun n : ℕ => ((n : OnePoint ℕ))) Filter.atTop (nhds ∞) := by
    have := OnePoint.tendsto_coe_infty (X := ℕ)
    rwa [Filter.coclosedCompact_eq_cocompact, cocompact_eq_atTop] at this
  have h2 := ((hf.comp hp).tendsto ∞).comp ht
  have h1 : ∀ n : ℕ, (f ∘ (fun k : OnePoint ℕ => point N k 1)) n = 1 := by
    intro n
    simp only [Function.comp, f, hL]
    exact Set.indicator_of_mem (show point N (n : OnePoint ℕ) 1 ∈ sectionSet N 1 from ⟨n, rfl⟩) _
  have h0 : f (point N ∞ 1) = 0 := by
    simp only [f, hL]
    apply Set.indicator_of_notMem
    rintro ⟨n, hn⟩
    have := congrArg Sigma.fst hn
    exact OnePoint.coe_ne_infty n this
  have h3 : Filter.Tendsto (fun n : ℕ => (f ∘ (fun k : OnePoint ℕ => point N k 1)) n)
      Filter.atTop (nhds 1) := by
    simp only [h1]; exact tendsto_const_nhds
  have := tendsto_nhds_unique h3 h2
  simp only [Function.comp] at this
  rw [h0] at this
  exact one_ne_zero this
