import OMAStatements.S_mo_509747
import Mathlib

namespace OMA_Proof_509747

noncomputable def M (t : unitInterval) : Type := Fin (if t = 0 then 1 else 2)

noncomputable instance (t : unitInterval) : Fintype (M t) := by unfold M; infer_instance
instance (t : unitInterval) : TopologicalSpace (M t) := ⊥
instance (t : unitInterval) : DiscreteTopology (M t) := ⟨rfl⟩
instance (t : unitInterval) : T2Space (M t) := inferInstance
instance (t : unitInterval) : SecondCountableTopology (M t) := inferInstance
instance (t : unitInterval) : CompactSpace (M t) := inferInstance

def ptChart (t : unitInterval) (a : M t) : OpenPartialHomeomorph (M t) (Fin 0 → ℝ) where
  toFun _ := Fin.elim0
  invFun _ := a
  source := {a}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_singleton a
  left_inv' _ hx := by simpa [Set.mem_singleton_iff] using hx.symm
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_of_discreteTopology.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

def emptyChart (t : unitInterval) (a : M t) : OpenPartialHomeomorph (M t) (Fin 0 → ℝ) where
  toFun _ := Fin.elim0
  invFun _ := a
  source := ∅
  target := ∅
  map_source' _ hx := hx.elim
  map_target' _ hy := hy.elim
  left_inv' _ hx := hx.elim
  right_inv' _ hy := hy.elim
  open_source := isOpen_empty
  open_target := isOpen_empty
  continuousOn_toFun := continuousOn_empty _
  continuousOn_invFun := continuousOn_empty _

noncomputable def chart (t : unitInterval) (j : Fin 2) :
    OpenPartialHomeomorph (M t) (Fin 0 → ℝ) :=
  if ht : t = 0 then
    if j = 0 then
      ptChart t (⟨0, by simp [ht]⟩ : Fin (if t = 0 then 1 else 2))
    else
      emptyChart t (⟨0, by simp [ht]⟩ : Fin (if t = 0 then 1 else 2))
  else
    ptChart t (⟨j.1, by have := j.2; split_ifs; omega⟩ : Fin (if t = 0 then 1 else 2))

lemma chart_cover (t : unitInterval) (x : M t) : ∃ j : Fin 2, x ∈ (chart t j).source := by
  by_cases ht : t = 0
  · refine ⟨0, ?_⟩
    simp only [chart, ht, ↓reduceDIte, ↓reduceIte]
    exact Fin.ext (by have hx := x.2; simp only [ht, ↓reduceIte] at hx; dsimp; omega)
  · refine ⟨⟨x.1, by have hx := x.2; simp only [ht, ↓reduceIte] at hx; exact hx⟩, ?_⟩
    simp only [chart, ht, ↓reduceDIte]
    exact Fin.ext rfl

lemma chart_trans (i j : Fin 2) :
    let S : Set ((Fin 0 → ℝ) × unitInterval) :=
      {q | q.1 ∈ (chart q.2 j).target ∧ (chart q.2 j).symm q.1 ∈ (chart q.2 i).source}
    IsOpen S ∧ ContinuousOn
      (fun q : (Fin 0 → ℝ) × unitInterval => ((chart q.2 i) ((chart q.2 j).symm q.1), q.2)) S := by
  intro S
  refine ⟨?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · have hS : S = Set.univ := by
        ext ⟨y, t⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases ht : t = 0
        · simp only [chart, ht, ↓reduceDIte]
          exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
        · simp only [chart, ht, ↓reduceDIte]
          exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
      rw [hS]
      exact isOpen_univ
    · have hS : S = ∅ := by
        ext ⟨y, t⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        by_cases ht : t = 0
        · simp only [chart, ht, ↓reduceDIte]
          rintro ⟨h, -⟩
          exact h
        · simp only [chart, ht, ↓reduceDIte]
          rintro ⟨-, h⟩
          have hv := congrArg Fin.val h
          change (1 : ℕ) = 0 at hv
          omega
      rw [hS]
      exact isOpen_empty
    · have hS : S = ∅ := by
        ext ⟨y, t⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        by_cases ht : t = 0
        · simp only [chart, ht, ↓reduceDIte]
          rintro ⟨-, h⟩
          exact h
        · simp only [chart, ht, ↓reduceDIte]
          rintro ⟨-, h⟩
          have hv := congrArg Fin.val h
          change (0 : ℕ) = 1 at hv
          omega
      rw [hS]
      exact isOpen_empty
    · have hS : S = {q : (Fin 0 → ℝ) × unitInterval | q.2 ≠ 0} := by
        ext ⟨y, t⟩
        simp only [S, Set.mem_ofPred_eq]
        by_cases ht : t = 0
        · simp only [chart, ht, ↓reduceDIte, ne_eq, not_true_eq_false, iff_false]
          rintro ⟨h, -⟩
          exact h
        · simp only [chart, ht, ↓reduceDIte, ne_eq, not_false_eq_true, iff_true]
          exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
      rw [hS]
      exact isOpen_ne.preimage continuous_snd
  · have hid : (fun q : (Fin 0 → ℝ) × unitInterval =>
        ((chart q.2 i) ((chart q.2 j).symm q.1), q.2)) = id := by
      funext q
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [hid]
    exact continuous_id.continuousOn

end OMA_Proof_509747

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  intro H
  obtain ⟨e⟩ := H 0 OMA_Proof_509747.M (Fin 2) OMA_Proof_509747.chart
    OMA_Proof_509747.chart_cover OMA_Proof_509747.chart_trans
  have hc := Fintype.card_congr e.toEquiv
  have h0 : Fintype.card (OMA_Proof_509747.M 0) = 1 := by
    change Fintype.card (Fin (if (0 : unitInterval) = 0 then 1 else 2)) = 1
    simp
  have h1 : Fintype.card (OMA_Proof_509747.M 1) = 2 := by
    have h10 : (1 : unitInterval) ≠ 0 := by
      intro h
      have := congrArg Subtype.val h
      norm_num at this
    change Fintype.card (Fin (if (1 : unitInterval) = 0 then 1 else 2)) = 2
    simp [h10]
  omega
