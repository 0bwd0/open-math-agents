import OMAReductions.R_Green21_green_21_R2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

-- Step Green21.green_21.R2.H3: compactness transfer from finite windows to all of ℕ.

open Green21

namespace OMA.Green21R2H3

/-- The colourings that are good on the window `[1, N]`. -/
def goodSet (k K : ℕ) (a : Fin k → ℤ) (N : ℕ) : Set (ℕ → Fin K) :=
  {col | ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
    (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0}

lemma goodSet_closed (k K : ℕ) (a : Fin k → ℤ) (N : ℕ) :
    @IsClosed (ℕ → Fin K) (@Pi.topologicalSpace ℕ (fun _ => Fin K) (fun _ => ⊥))
      (goodSet k K a N) := by
  letI : TopologicalSpace (Fin K) := ⊥
  haveI : DiscreteTopology (Fin K) := ⟨rfl⟩
  have : goodSet k K a N = ⋂ x : Fin k → ℕ,
      {col : ℕ → Fin K | ((∀ i, 0 < x i) ∧ (∀ i, x i ≤ N) ∧ ∑ i, a i * x i = 0) →
        ∃ i j, col (x i) ≠ col (x j)} := by
    ext col
    simp only [goodSet, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h x ⟨h1, h2, h3⟩
      by_contra hc
      push_neg at hc
      exact h x h1 h2 hc h3
    · intro h x h1 h2 hm h3
      obtain ⟨i, j, hij⟩ := h x ⟨h1, h2, h3⟩
      exact hij (hm i j)
  rw [this]
  refine isClosed_iInter fun x => ?_
  by_cases hp : (∀ i, 0 < x i) ∧ (∀ i, x i ≤ N) ∧ ∑ i, a i * x i = 0
  · have e : {col : ℕ → Fin K | ((∀ i, 0 < x i) ∧ (∀ i, x i ≤ N) ∧ ∑ i, a i * x i = 0) →
        ∃ i j, col (x i) ≠ col (x j)} =
        ⋃ i, ⋃ j, (fun col : ℕ → Fin K => (col (x i), col (x j))) ⁻¹'
          {q : Fin K × Fin K | q.1 ≠ q.2} := by
      ext col
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun h => h hp, fun h _ => h⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    exact IsClosed.preimage ((continuous_apply _).prodMk (continuous_apply _))
      (isClosed_discrete _)
  · have e : {col : ℕ → Fin K | ((∀ i, 0 < x i) ∧ (∀ i, x i ≤ N) ∧ ∑ i, a i * x i = 0) →
        ∃ i j, col (x i) ≠ col (x j)} = Set.univ := by
      ext col
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun h => absurd h hp
    rw [e]
    exact isClosed_univ

end OMA.Green21R2H3

open OMA.Green21R2H3
theorem OMA.solution : OMA.R_Green21_green_21_R2.H3 := by
  intro k K hwin a ha
  letI : TopologicalSpace (Fin K) := ⊥
  haveI : DiscreteTopology (Fin K) := ⟨rfl⟩
  have hne : (⋂ N, goodSet k K a N).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (goodSet k K a) ?_ ?_ ?_ ?_
    · intro N col hcol x h1 h2 hm
      exact hcol x h1 (fun i => Nat.le_succ_of_le (h2 i)) hm
    · intro N
      obtain ⟨col, hcol⟩ := hwin a ha N
      exact ⟨col, hcol⟩
    · exact isCompact_univ.of_isClosed_subset (goodSet_closed k K a 0) (Set.subset_univ _)
    · intro N
      exact goodSet_closed k K a N
  obtain ⟨col, hcol⟩ := hne
  rw [Set.mem_iInter] at hcol
  unfold minColours
  apply Nat.sInf_le
  refine ⟨col, fun x h1 hm => ?_⟩
  exact hcol (∑ i, x i) x h1 (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (x j))
    (Finset.mem_univ i)) hm
