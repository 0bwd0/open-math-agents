import OMAStatements.S_mo_429002
import Mathlib
open Finset OMA.S_mo_429002

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  classical
  intro n k E hn hk hE
  constructor
  · rintro ⟨K, hK, hKE⟩
    let D := (univ : Finset (Fin n)) \ K
    let F := E \ K.powersetCard 2
    refine ⟨K, subset_univ _, D.disjSum F, ?_, ?_, ?_, ?_⟩
    · exact disjSum_mono (subset_univ _) sdiff_subset
    · intro x hx y hy hxy
      cases y with
      | inl j =>
        change x = j at hxy
        subst j
        by_cases h : x ∈ K <;> simp [D,h]
      | inr e =>
        change x ∈ e at hxy
        have he : e ∈ E := by simpa using hy
        by_cases h : x ∈ K
        · exact Or.inl h
        · have hp : e ∉ K.powersetCard 2 := fun p => h ((mem_powersetCard.mp p).1 hxy)
          simp [F, he, hp]
    · simp [hK]
    · have h₁ := card_sdiff_add_card_eq_card (subset_univ K)
      have h₂ := card_sdiff_add_card_eq_card hKE
      simp [card_powersetCard, hK] at h₁ h₂
      simp [D, F, hK, card_disjSum]
      omega
  · rintro ⟨X, hX, Y, hY, hcov, hc, hs⟩
    have hXk : X.card ≤ k := by simpa using hc
    obtain ⟨K,hXK,hK⟩ := exists_superset_card_eq hXk (by simpa using hk)
    refine ⟨K,hK,?_⟩
    let A := Y.toLeft
    let B := Y.toRight
    have hA : (univ \ X) ⊆ A := by
      intro x hx
      have h := hcov x (mem_univ _) (.inl x) (by simp) (by rfl)
      simpa [A] using h.resolve_left (mem_sdiff.mp hx).2
    have hB : B ⊆ E := by
      intro e he
      have : Sum.inr e ∈ Y := by simpa [B] using he
      simpa using hY this
    have hF : E \ B ⊆ K.powersetCard 2 := by
      intro e he
      obtain ⟨heE,heB⟩ := mem_sdiff.mp he
      apply mem_powersetCard.mpr
      refine ⟨?_, hE e heE⟩
      intro x hx
      have h := hcov x (mem_univ _) (.inr e) (by simp [heE]) hx
      exact hXK (h.resolve_right (by simpa [B] using heB))
    have ha := card_le_card hA
    have hb := card_sdiff_add_card_eq_card hB
    have hx := card_sdiff_add_card_eq_card hX
    simp only [card_univ,Fintype.card_fin] at hx
    have hy : A.card + B.card = Y.card := card_toLeft_add_card_toRight
    have heq : E \ B = K.powersetCard 2 := by
      apply eq_of_subset_of_card_le hF
      rw [card_powersetCard,hK]
      omega
    rw [← heq]
    exact sdiff_subset
