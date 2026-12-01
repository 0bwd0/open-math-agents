import OMAStatements.S_arxiv_2109_13501

private lemma conj_ne_in_freeGroup {n : ℕ} (hn : 1 < n) :
    FreeGroup.of (⟨0, by omega⟩ : Fin n) ≠
      FreeGroup.of ⟨1, hn⟩ * FreeGroup.of (⟨0, by omega⟩ : Fin n) * (FreeGroup.of ⟨1, hn⟩)⁻¹ := by
  intro h
  let φ : FreeGroup (Fin n) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun k =>
      if k.val = 0 then Equiv.swap (0 : Fin 3) 1
      else if k.val = 1 then Equiv.swap (1 : Fin 3) 2
      else 1
  have hφ := congr_arg φ h
  simp [φ] at hφ
  have h0_eval := congr_arg (fun p : Equiv.Perm (Fin 3) => p 0) hφ
  revert h0_eval
  decide

private lemma not_faithful_3 : ¬ OMA.S_arxiv_2109_13501.faithful 3 := by
  intro hf
  let u : List (OMA.S_arxiv_2109_13501.Move 3) := [.conj 1 0 true, .conj 2 0 true]
  let v : List (OMA.S_arxiv_2109_13501.Move 3) := [.conj 0 1 true, .conj 2 1 true]
  have heq := hf u v (fun x i j => by
    dsimp only [u, v, List.foldr, OMA.S_arxiv_2109_13501.onCoordinates]
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  have h0 := congr_fun heq 0
  dsimp only [u, v, List.foldr, OMA.S_arxiv_2109_13501.onBasis] at h0
  simp only [↓reduceIte, Fin.isValue] at h0
  exact conj_ne_in_freeGroup (by norm_num : 1 < 3) h0

private lemma not_faithful_4 : ¬ OMA.S_arxiv_2109_13501.faithful 4 := by
  intro hf
  let u : List (OMA.S_arxiv_2109_13501.Move 4) := [.conj 1 0 true, .conj 2 0 true, .conj 3 0 true]
  let v : List (OMA.S_arxiv_2109_13501.Move 4) := [.conj 0 1 true, .conj 2 1 true, .conj 3 1 true]
  have heq := hf u v (fun x i j => by
    dsimp only [u, v, List.foldr, OMA.S_arxiv_2109_13501.onCoordinates]
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  have h0 := congr_fun heq 0
  dsimp only [u, v, List.foldr, OMA.S_arxiv_2109_13501.onBasis] at h0
  simp only [↓reduceIte, Fin.isValue] at h0
  exact conj_ne_in_freeGroup (by norm_num : 1 < 4) h0

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main :=
  ⟨not_faithful_3, not_faithful_4⟩
