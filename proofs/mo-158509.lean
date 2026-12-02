import OMAStatements.S_mo_158509

open OMA.S_mo_158509 Finset

namespace OMA.X_mo_158509

lemma sum_pairs (X : Fin 5 → Fin 3) (P : Finset (Fin 5 × Fin 5))
    (hP : ∀ i j, (i < j ∧ X i = X j) ↔ (i, j) ∈ P) :
    totalDistance X = ∑ p ∈ P, R p.1 p.2 := by
  classical
  unfold totalDistance
  rw [← Fintype.sum_prod_type']
  simp only [hP, ← sum_filter]
  congr 1
  ext ⟨i, j⟩
  simp

end OMA.X_mo_158509

open OMA.X_mo_158509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  rintro ⟨_, h⟩
  let X : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
  have hx : Function.Surjective X := by
    intro j
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  have hle := h X hx
  rw [sum_pairs S₂ {(0,1), (0,3), (1,3)} (by decide +kernel),
    sum_pairs X {(0,1), (2,3)} (by dsimp only [X]; decide +kernel)] at hle
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_singleton] at hle
  have h01 : R 0 1 = (0.56570 : ℝ) := rfl
  have h03 : R 0 3 = (0.98990 : ℝ) := rfl
  have h13 : R 1 3 = (0.64850 : ℝ) := rfl
  have h23 : R 2 3 = (0.78990 : ℝ) := rfl
  simp only [Prod.fst, Prod.snd, h01, h03, h13, h23] at hle
  norm_num at hle
