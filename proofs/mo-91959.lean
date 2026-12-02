import OMAStatements.S_mo_91959
import Mathlib

theorem OMA.S_mo_91959.key3 (s : Equiv.Perm (Fin 5)) (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
    OMA.S_mo_91959.MonoAt s ![i, j, k] ↔
      (s i < s j ∧ s j < s k) ∨ (s j < s i ∧ s k < s j) := by
  unfold OMA.S_mo_91959.MonoAt
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl ⟨h 0 1 (by decide), h 1 2 (by decide)⟩
    · exact Or.inr ⟨h 0 1 (by decide), h 1 2 (by decide)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all <;> first | omega | exact absurd hab (by decide) | exact lt_trans hij hjk
    · rcases h with h | h
      · left
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all <;> first | exact absurd hab (by decide) | exact lt_trans h.1 h.2
      · right
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all <;> first | exact absurd hab (by decide) | exact lt_trans h.2 h.1


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_91959.main := by
  intro s f hf hu hi
  obtain ⟨i, hi⟩ := hi
  by_contra hne
  push Not at hne
  have h01 := hf.1 0 1 (by decide)
  have h12 := hf.1 1 2 (by decide)
  have hn0 := hne 0
  have hn1 := hne 1
  have hn2 := hne 2
  have hfi : f 0 = 0 := by
    fin_cases i
    · exact hi
    · simp only [Fin.mk_one] at hi
      rw [hi] at h01
      exact absurd h01 (Fin.not_lt_zero _)
    · simp only [Fin.reduceFinMk] at hi
      rw [hi] at h12
      exact absurd (lt_trans h01 h12) (by simp)
  have hcase : (f 1 = 2 ∧ f 2 = 3) ∨ (f 1 = 2 ∧ f 2 = 4) ∨ (f 1 = 3 ∧ f 2 = 4) := by
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  have hfe : f = ![f 0, f 1, f 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hfi] at hfe
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hfe
    subst hfe
    have hf' := (OMA.S_mo_91959.key3 s 0 2 3 (by decide) (by decide)).1 hf
    have g1 : ¬ _ := fun m => (show (![0, 1, 2] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 2 (by decide) (by decide)).2 m))
    have g2 : ¬ _ := fun m => (show (![0, 1, 3] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 3 (by decide) (by decide)).2 m))
    have g3 : ¬ _ := fun m => (show (![0, 1, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 4 (by decide) (by decide)).2 m))
    have g4 : ¬ _ := fun m => (show (![0, 2, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 2 4 (by decide) (by decide)).2 m))
    have g5 : ¬ _ := fun m => (show (![0, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 3 4 (by decide) (by decide)).2 m))
    have g6 : ¬ _ := fun m => (show (![1, 2, 3] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 3 (by decide) (by decide)).2 m))
    have g7 : ¬ _ := fun m => (show (![1, 2, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 4 (by decide) (by decide)).2 m))
    have g8 : ¬ _ := fun m => (show (![1, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 3 4 (by decide) (by decide)).2 m))
    have g9 : ¬ _ := fun m => (show (![2, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 3] by decide) (hu _ ((OMA.S_mo_91959.key3 s 2 3 4 (by decide) (by decide)).2 m))
    have L : ∀ v0 v1 v2 v3 v4 : Fin 5, ¬ (v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧ ((v0 < v2 ∧ v2 < v3) ∨ (v2 < v0 ∧ v3 < v2)) ∧ ¬ ((v0 < v1 ∧ v1 < v2) ∨ (v1 < v0 ∧ v2 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v3) ∨ (v1 < v0 ∧ v3 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v4) ∨ (v1 < v0 ∧ v4 < v1)) ∧ ¬ ((v0 < v2 ∧ v2 < v4) ∨ (v2 < v0 ∧ v4 < v2)) ∧ ¬ ((v0 < v3 ∧ v3 < v4) ∨ (v3 < v0 ∧ v4 < v3)) ∧ ¬ ((v1 < v2 ∧ v2 < v3) ∨ (v2 < v1 ∧ v3 < v2)) ∧ ¬ ((v1 < v2 ∧ v2 < v4) ∨ (v2 < v1 ∧ v4 < v2)) ∧ ¬ ((v1 < v3 ∧ v3 < v4) ∨ (v3 < v1 ∧ v4 < v3)) ∧ ¬ ((v2 < v3 ∧ v3 < v4) ∨ (v3 < v2 ∧ v4 < v3))) := by decide +kernel
    exact L (s 0) (s 1) (s 2) (s 3) (s 4) ⟨(s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), hf', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · rw [h1, h2] at hfe
    subst hfe
    have hf' := (OMA.S_mo_91959.key3 s 0 2 4 (by decide) (by decide)).1 hf
    have g1 : ¬ _ := fun m => (show (![0, 1, 2] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 2 (by decide) (by decide)).2 m))
    have g2 : ¬ _ := fun m => (show (![0, 1, 3] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 3 (by decide) (by decide)).2 m))
    have g3 : ¬ _ := fun m => (show (![0, 1, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 4 (by decide) (by decide)).2 m))
    have g4 : ¬ _ := fun m => (show (![0, 2, 3] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 2 3 (by decide) (by decide)).2 m))
    have g5 : ¬ _ := fun m => (show (![0, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 3 4 (by decide) (by decide)).2 m))
    have g6 : ¬ _ := fun m => (show (![1, 2, 3] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 3 (by decide) (by decide)).2 m))
    have g7 : ¬ _ := fun m => (show (![1, 2, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 4 (by decide) (by decide)).2 m))
    have g8 : ¬ _ := fun m => (show (![1, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 3 4 (by decide) (by decide)).2 m))
    have g9 : ¬ _ := fun m => (show (![2, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 2, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 2 3 4 (by decide) (by decide)).2 m))
    have L : ∀ v0 v1 v2 v3 v4 : Fin 5, ¬ (v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧ ((v0 < v2 ∧ v2 < v4) ∨ (v2 < v0 ∧ v4 < v2)) ∧ ¬ ((v0 < v1 ∧ v1 < v2) ∨ (v1 < v0 ∧ v2 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v3) ∨ (v1 < v0 ∧ v3 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v4) ∨ (v1 < v0 ∧ v4 < v1)) ∧ ¬ ((v0 < v2 ∧ v2 < v3) ∨ (v2 < v0 ∧ v3 < v2)) ∧ ¬ ((v0 < v3 ∧ v3 < v4) ∨ (v3 < v0 ∧ v4 < v3)) ∧ ¬ ((v1 < v2 ∧ v2 < v3) ∨ (v2 < v1 ∧ v3 < v2)) ∧ ¬ ((v1 < v2 ∧ v2 < v4) ∨ (v2 < v1 ∧ v4 < v2)) ∧ ¬ ((v1 < v3 ∧ v3 < v4) ∨ (v3 < v1 ∧ v4 < v3)) ∧ ¬ ((v2 < v3 ∧ v3 < v4) ∨ (v3 < v2 ∧ v4 < v3))) := by decide +kernel
    exact L (s 0) (s 1) (s 2) (s 3) (s 4) ⟨(s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), hf', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · rw [h1, h2] at hfe
    subst hfe
    have hf' := (OMA.S_mo_91959.key3 s 0 3 4 (by decide) (by decide)).1 hf
    have g1 : ¬ _ := fun m => (show (![0, 1, 2] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 2 (by decide) (by decide)).2 m))
    have g2 : ¬ _ := fun m => (show (![0, 1, 3] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 3 (by decide) (by decide)).2 m))
    have g3 : ¬ _ := fun m => (show (![0, 1, 4] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 1 4 (by decide) (by decide)).2 m))
    have g4 : ¬ _ := fun m => (show (![0, 2, 3] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 2 3 (by decide) (by decide)).2 m))
    have g5 : ¬ _ := fun m => (show (![0, 2, 4] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 0 2 4 (by decide) (by decide)).2 m))
    have g6 : ¬ _ := fun m => (show (![1, 2, 3] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 3 (by decide) (by decide)).2 m))
    have g7 : ¬ _ := fun m => (show (![1, 2, 4] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 2 4 (by decide) (by decide)).2 m))
    have g8 : ¬ _ := fun m => (show (![1, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 1 3 4 (by decide) (by decide)).2 m))
    have g9 : ¬ _ := fun m => (show (![2, 3, 4] : Fin 3 → Fin 5) ≠ ![0, 3, 4] by decide) (hu _ ((OMA.S_mo_91959.key3 s 2 3 4 (by decide) (by decide)).2 m))
    have L : ∀ v0 v1 v2 v3 v4 : Fin 5, ¬ (v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧ ((v0 < v3 ∧ v3 < v4) ∨ (v3 < v0 ∧ v4 < v3)) ∧ ¬ ((v0 < v1 ∧ v1 < v2) ∨ (v1 < v0 ∧ v2 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v3) ∨ (v1 < v0 ∧ v3 < v1)) ∧ ¬ ((v0 < v1 ∧ v1 < v4) ∨ (v1 < v0 ∧ v4 < v1)) ∧ ¬ ((v0 < v2 ∧ v2 < v3) ∨ (v2 < v0 ∧ v3 < v2)) ∧ ¬ ((v0 < v2 ∧ v2 < v4) ∨ (v2 < v0 ∧ v4 < v2)) ∧ ¬ ((v1 < v2 ∧ v2 < v3) ∨ (v2 < v1 ∧ v3 < v2)) ∧ ¬ ((v1 < v2 ∧ v2 < v4) ∨ (v2 < v1 ∧ v4 < v2)) ∧ ¬ ((v1 < v3 ∧ v3 < v4) ∨ (v3 < v1 ∧ v4 < v3)) ∧ ¬ ((v2 < v3 ∧ v3 < v4) ∨ (v3 < v2 ∧ v4 < v3))) := by decide +kernel
    exact L (s 0) (s 1) (s 2) (s 3) (s 4) ⟨(s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), (s.injective.ne (by decide)), hf', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩

