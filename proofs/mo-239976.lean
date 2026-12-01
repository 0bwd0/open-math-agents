import OMAStatements.S_mo_239976
import Mathlib
open Polynomial OMA.S_mo_239976 IntermediateField
open scoped IntermediateField
theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  classical
  intro n hn f l u a hf ha
  have hi (i) : IsIntegral ℚ (a i) := IsAlgebraic.isIntegral ⟨f i, (hf i).ne_zero, ((ha i _).2 rfl).1⟩
  let K := IntermediateField.adjoin ℚ (Set.range a)
  letI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by rintro x ⟨i,rfl⟩; exact hi i)
  constructor
  · obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
    have hti := Algebra.IsIntegral.isIntegral (R := ℚ) t
    let b (i : Fin n) : K := ⟨a i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
    have hq (i) : ∃ q : ℚ[X], aeval t q = b i := by
      change b i ∈ (aeval t).range
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hti.isAlgebraic, ht]
      trivial
    choose q hq using hq
    have ev (g : ℚ[X]) : aeval (t : ℝ) g = ((aeval t g : K) : ℝ) := by
      exact (Polynomial.aeval_algHom_apply K.val t g)
    refine ⟨⟨minpoly ℚ t,q⟩, minpoly.monic hti, minpoly.irreducible hti, ?_, (t : ℝ), ?_, ?_⟩
    · intro i
      apply minpoly.dvd_iff.mpr
      rw [Polynomial.aeval_comp, hq]
      apply K.val.injective
      change K.val (aeval (b i) (f i)) = (0 : ℝ)
      rw [← Polynomial.aeval_algHom_apply K.val (b i) (f i)]
      exact ((ha i _).2 rfl).1
    · rw [ev, minpoly.aeval]; rfl
    · intro i
      rw [ev, hq]; exact ((ha i _).2 rfl).2
  · rintro ⟨p,q⟩ ⟨hm, hir, hd, t, ht, hI⟩
    have hmin : p = minpoly ℚ t := minpoly.eq_of_irreducible_of_monic hir ht hm
    have hq (i) : aeval t (q i) = a i := by
      apply (ha i _).1
      refine ⟨?_, hI i⟩
      rw [← Polynomial.aeval_comp]
      exact minpoly.dvd_iff.mp (hmin ▸ hd i)
    let g (i : Fin n) := q i %ₘ p
    have hg (i) : aeval t (g i) = a i := by
      rw [← hq, show g i = q i - p * (q i /ₘ p) from Polynomial.modByMonic_eq_sub_mul_div ..]; simp [ht]
    change LinearIndependent ℚ a ↔ LinearIndependent ℚ g
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro H c hc
      apply H c
      simpa [hg] using congrArg (aeval t) hc
    · intro H c hc
      apply H c
      have hz : aeval t (∑ i, c i • g i) = 0 := by simpa [hg] using hc
      have hdvd : p ∣ ∑ i, c i • g i := hmin ▸ minpoly.dvd_iff.mpr hz
      by_contra hne
      have hle := Polynomial.degree_le_of_dvd hdvd hne
      have hlt : (∑ i, c i • g i).degree < p.degree := by
        apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        apply (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (fun h => hm.ne_zero (Polynomial.degree_eq_bot.mp h)))).2
        intro i _
        exact lt_of_le_of_lt (Polynomial.degree_smul_le ..) (Polynomial.degree_modByMonic_lt _ hm)
      exact (not_lt_of_ge hle) hlt
