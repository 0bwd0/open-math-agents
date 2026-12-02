import OMAStatements.S_arxiv_2608_18519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18519.main := by
  intro L _ _ _ rank beta hb hrank hatom
  classical
  refine ⟨?_, ?_⟩
  · funext x
    unfold OMA.S_arxiv_2608_18519.radialDerivative
    rw [Finset.sum_eq_zero]
    · simp
    intro a _
    unfold OMA.S_arxiv_2608_18519.radial
    split_ifs with h
    · simp [h]
    · simp
  · intro k hk
    funext x
    unfold OMA.S_arxiv_2608_18519.radialDerivative
    have hsum : ∀ a ∈ OMA.S_arxiv_2608_18519.outsideAtoms x,
        (rank (x ⊔ a) : ℝ) * (beta x / beta (x ⊔ a)) *
          OMA.S_arxiv_2608_18519.radial rank beta (k + 1) (x ⊔ a) =
        ((k + 1 : ℕ) : ℝ) * OMA.S_arxiv_2608_18519.radial rank beta k x := by
      intro a ha
      unfold OMA.S_arxiv_2608_18519.outsideAtoms at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hr := hrank x a ha.1 ha.2
      unfold OMA.S_arxiv_2608_18519.radial
      by_cases hx : rank x = k
      · have h1 : rank (x ⊔ a) = k + 1 := by omega
        rw [if_pos h1, if_pos hx, h1]
        have := hb (x ⊔ a)
        field_simp
      · have h1 : ¬ rank (x ⊔ a) = k + 1 := by omega
        rw [if_neg h1, if_neg hx]
        simp
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
    by_cases hc : (OMA.S_arxiv_2608_18519.outsideAtoms x).card = 0
    · have hxt : x = ⊤ := by
        by_contra hne
        obtain ⟨a, ha1, ha2⟩ := hatom x hne
        have : a ∈ OMA.S_arxiv_2608_18519.outsideAtoms x := by
          unfold OMA.S_arxiv_2608_18519.outsideAtoms
          simp [ha1, ha2]
        rw [Finset.card_eq_zero] at hc
        simp [hc] at this
      subst hxt
      have : ¬ rank (⊤ : L) = k := by omega
      unfold OMA.S_arxiv_2608_18519.radial
      rw [if_neg this]
      simp
    · have : ((OMA.S_arxiv_2608_18519.outsideAtoms x).card : ℝ) ≠ 0 := by exact_mod_cast hc
      field_simp
