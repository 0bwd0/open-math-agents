import OMAStatements.S_mo_473264
import Mathlib

namespace OMA.W231d
open OMA.S_mo_473264

lemma mem_column {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (k : ℕ) (x : Fin n) :
    x ∈ column t k ↔ (t.symm x).1.2 = k := by
  unfold column
  rw [Finset.mem_filter]
  simp [colOf, cellOf]

lemma symm_mem_column {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ colStab t) (k : ℕ) (x : Fin n) (hx : x ∈ column t k) :
    σ.symm x ∈ column t k := by
  have := hσ k
  rw [← this] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simpa using hy

lemma row_mem {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (j : ℕ) (y : Fin n)
    (hy : y ∈ column t j ∨ y ∈ column t (j + 1)) :
    (t.symm y).1.1 ∈ (column t j).image (rowOf t) := by
  have hc : ((t.symm y).1.1, j) ∈ μ := by
    have hmem := (t.symm y).2
    rcases hy with hy | hy
    · rw [mem_column] at hy
      have : (t.symm y).1 = ((t.symm y).1.1, j) := Prod.ext rfl hy
      rw [this] at hmem; exact hmem
    · rw [mem_column] at hy
      have : (t.symm y).1 = ((t.symm y).1.1, j + 1) := Prod.ext rfl hy
      rw [this] at hmem
      exact μ.up_left_mem (le_refl _) (Nat.le_succ j) hmem
  refine Finset.mem_image.mpr ⟨t ⟨_, hc⟩, ?_, ?_⟩
  · rw [mem_column]; simp
  · simp [rowOf, cellOf]

end OMA.W231d

open OMA.W231d in
theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  by_contra hne
  simp only [not_exists, not_and] at hne
  set f := OMA.S_mo_473264.rowOf (OMA.S_mo_473264.actOn σ t) with hf
  have hinj : Set.InjOn f (A ∪ B : Finset (Fin n)) := by
    intro a ha b hb hab
    by_contra h
    exact hne a ha b hb h hab
  have hsub : (A ∪ B).image f ⊆
      (OMA.S_mo_473264.column t j).image (OMA.S_mo_473264.rowOf t) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hy : σ.symm x ∈ OMA.S_mo_473264.column t j ∨
        σ.symm x ∈ OMA.S_mo_473264.column t (j + 1) := by
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl (symm_mem_column t σ hσ j x (hA h))
      · exact Or.inr (symm_mem_column t σ hσ (j + 1) x (hB h))
    have := row_mem t j (σ.symm x) hy
    simpa [hf, OMA.S_mo_473264.rowOf, OMA.S_mo_473264.cellOf, OMA.S_mo_473264.actOn] using this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h1
  have h2 := Finset.card_image_le (s := OMA.S_mo_473264.column t j)
    (f := OMA.S_mo_473264.rowOf t)
  omega
