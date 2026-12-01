import OMAStatements.S_mo_473058
import Mathlib

open Set OMA.S_mo_473058

private lemma tmem {x : ℝ} (h : x ∈ Icc 0 1) : tent x ∈ Icc 0 1 := by
  rcases h with ⟨h₀,h₁⟩
  unfold tent
  constructor
  · exact le_min (by linarith) (by linarith)
  · by_cases hx : x ≤ 1 / 2
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

private lemma tleft {x : ℝ} (h : x ≤ 1) : tent (x/2) = x := by
  unfold tent
  rw [min_eq_left (by linarith : 2*(x/2) ≤ 2*(1-x/2))]; ring

private lemma tright {x : ℝ} (h : x ≤ 1) : tent (1-x/2) = x := by
  unfold tent
  rw [min_eq_right (by linarith : 2*(1-(1-x/2)) ≤ 2*(1-x/2))]; ring

theorem OMA.solution : type_of% @OMA.S_mo_473058.main := by
  refine ⟨?_, ?_, isCompact_Icc.prod isCompact_Icc, isCompact_Icc.prod isCompact_Icc, ?_, ?_, ?_, ?_, ?_⟩
  · unfold swapTent tent; fun_prop
  · intro p hp; exact ⟨tmem hp.2, tmem hp.1⟩
  · simp only [J₁, interior_prod_eq, interior_Icc]; exact ⟨(1/4,1/4), by norm_num [mem_prod, mem_Ioo]⟩
  · simp only [J₂, interior_prod_eq, interior_Icc]; exact ⟨(3/4,3/4), by norm_num [mem_prod, mem_Ioo]⟩
  · simp only [J₁,J₂,interior_prod_eq,interior_Icc, disjoint_left]; intro p h k; exact (lt_asymm h.1.2 k.1.1)
  · rintro ⟨x,y⟩ hp
    have hs : (x,y) ∈ square := by
      rcases hp with h|h <;> rcases h with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rcases hs with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    constructor
    · refine ⟨(y/2,x/2), ⟨⟨by dsimp at *; linarith, by dsimp at *; linarith⟩,⟨by dsimp at *; linarith, by dsimp at *; linarith⟩⟩, ?_⟩
      exact Prod.ext (tleft hx') (tleft hy')
    · refine ⟨(1-y/2,1-x/2), ⟨⟨by dsimp at *; linarith, by dsimp at *; linarith⟩,⟨by dsimp at *; linarith, by dsimp at *; linarith⟩⟩, ?_⟩
      exact Prod.ext (tright hx') (tright hy')
  · rintro a b c d hab hcd ⟨f,h⟩
    obtain ⟨x,hax,hxb⟩ := exists_between hab
    have H (y : ℝ) (hcy : c < y) (hyd : y < d) : min (2*y) (2*(1-y)) = f x := h (x,y) ⟨⟨hax,hxb⟩,⟨hcy,hyd⟩⟩
    obtain ⟨v, hcv, hvd⟩ := exists_between hcd
    obtain ⟨u, hcu, huv⟩ := exists_between hcv
    obtain ⟨w, hvw, hwd⟩ := exists_between hvd
    have h₁ := H u hcu (huv.trans hvd)
    have h₂ := H v hcv hvd
    have h₃ := H w (hcv.trans hvw) hwd
    simp only [min_def] at h₁ h₂ h₃
    split at h₁ <;> split at h₂ <;> split at h₃ <;> linarith
