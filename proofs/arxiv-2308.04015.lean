import OMAStatements.S_arxiv_2308_04015
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  intro h
  have hμ : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 => 1) i := fun _ => le_rfl
  have hd : OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1) = 1 := by
    simp [OMA.S_arxiv_2308_04015.edgeCount]
  have hσ : OMA.S_arxiv_2308_04015.allCycleLengths
      (1 : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1)))) =
      OMA.S_arxiv_2308_04015.faceLengths (fun _ : Fin 1 => 1) := by
    simp [OMA.S_arxiv_2308_04015.allCycleLengths, OMA.S_arxiv_2308_04015.faceLengths, hd]
  have hR := (h 1 1 (fun _ => 1) le_rfl hμ 1 hσ).2.1
  have hz : OMA.S_arxiv_2308_04015.dessin 1 (fun _ : Fin 1 => 1) 1 = 0 := by
    classical
    have hb1 : ∀ c : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1))),
        1 ≤ (OMA.S_arxiv_2308_04015.allCycleLengths c).card := by
      intro c
      have hc : c = 1 := by
        ext x
        have : Subsingleton (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1))) := by
          rw [hd]; infer_instance
        exact congrArg Fin.val (Subsingleton.elim _ _)
      subst hc
      simp [OMA.S_arxiv_2308_04015.allCycleLengths, hd]
    have key : ∀ b : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1))),
        ¬ ((OMA.S_arxiv_2308_04015.allCycleLengths b).card +
          (OMA.S_arxiv_2308_04015.allCycleLengths (b⁻¹ * 1)).card + 1 + 2 * 1 =
          OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1) + 2) := by
      intro b hb
      have h1 := hb1 b
      have h2 := hb1 (b⁻¹ * 1)
      omega
    unfold OMA.S_arxiv_2308_04015.dessin
    have key2 : ∀ b : Equiv.Perm (Fin (OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1))),
        ¬ ((OMA.S_arxiv_2308_04015.allCycleLengths b).card +
          (OMA.S_arxiv_2308_04015.allCycleLengths b⁻¹).card + 1 =
          OMA.S_arxiv_2308_04015.edgeCount (fun _ : Fin 1 => 1)) := by
      intro b hb
      have h1 := hb1 b
      have h2 := hb1 b⁻¹
      omega
    simp [key2]
  rw [hz] at hR
  have := hR Complex.I (by simp)
  simp at this
