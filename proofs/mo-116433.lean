import OMAStatements.S_mo_116433
import Mathlib
open OMA.S_mo_116433
private theorem polyMem {k K ι : Type*} [Field k] [Field K] [Algebra k K] (x : ι → K) (a : K) : a ∈ Algebra.adjoin k (Set.range x) ↔ PolyExpr k x a := by
  rw [← MvPolynomial.aeval_range]
  rfl
private theorem ratMem {k K ι : Type*} [Field k] [Field K] [Algebra k K] (x : ι → K) (a : K) : a ∈ IntermediateField.adjoin k (Set.range x) ↔ RatExpr k x a := by
  rw [IntermediateField.mem_adjoin_iff_div]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    by_cases hz : c = 0
    · subst c
      exact ⟨0, 1, (polyMem x 0).mp (zero_mem _), (polyMem x 1).mp (one_mem _), one_ne_zero, by simp⟩
    · exact ⟨b, c, (polyMem x b).mp hb, (polyMem x c).mp hc, hz, rfl⟩
  · rintro ⟨b,c,hb,hc,_,rfl⟩
    exact ⟨b,(polyMem x b).mpr hb,c,(polyMem x c).mpr hc,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_116433.main := by
  intro k K _ _ _
  constructor
  · intro x t y ht v w he
    have crit (F : IntermediateField k K) (hT : ∀ i, t i ∈ F) :
        (∀ i, x i ∈ F) ↔ (∀ i, y i ∈ F) ∧ (∀ i : Fin 16, 3 ≤ i.val → x i ∈ F) := by
      have hv (i) : v i ∈ F := prod_mem fun j _ => hT j
      have hn (i) : v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ht j
      have hw (i) : w i ∈ F ↔ x i ∈ F := by
        constructor
        · intro h
          simpa [w, hn i] using F.div_mem h (hv i)
        · exact fun h => F.mul_mem (hv i) h
      constructor
      · intro hx
        have h : Algebra.adjoin k (Set.range w) ≤ F.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact (hw i).mpr (hx i))
        rw [he] at h
        exact ⟨fun i => h (Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)), fun i _ => hx i⟩
      · rintro ⟨hy,hx⟩
        have h : Algebra.adjoin k (Set.range y ∪ tailSet w) ≤ F.toSubalgebra := Algebra.adjoin_le (by rintro _ (⟨i,rfl⟩|⟨i,hi,rfl⟩); exact hy i; exact (hw i).mpr (hx i hi))
        rw [← he] at h
        exact fun i => (hw i).mp (h (Algebra.subset_adjoin ⟨i,rfl⟩))
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
    · let F := IntermediateField.adjoin k ((Set.range y ∪ tailSet x) ∪ Set.range t)
      have hT (i) : t i ∈ F := IntermediateField.subset_adjoin k _ (Or.inr ⟨i,rfl⟩)
      have hx := (crit F hT).mpr ⟨fun i => IntermediateField.subset_adjoin k _ (Or.inl (Or.inl ⟨i,rfl⟩)), fun i hi => IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨i,hi,rfl⟩))⟩
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩); exact hx i; exact hT i
    · let F := IntermediateField.adjoin k (Set.range x ∪ Set.range t)
      have hT (i) : t i ∈ F := IntermediateField.subset_adjoin k _ (Or.inr ⟨i,rfl⟩)
      have h := (crit F hT).mp fun i => IntermediateField.subset_adjoin k _ (Or.inl ⟨i,rfl⟩)
      rintro _ ((⟨i,rfl⟩|⟨i,hi,rfl⟩)|⟨i,rfl⟩); exact h.1 i; exact h.2 i hi; exact hT i
  · intro r s f g
    simp only [← polyMem, ← ratMem, le_antisymm_iff, Algebra.adjoin_le_iff, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
