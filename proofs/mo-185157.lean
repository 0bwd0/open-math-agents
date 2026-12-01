import OMAStatements.S_mo_185157
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185157.main) := by
  intro h
  have hmod : ∀ i : Fin 2, OMA.S_mo_185157.IsModal (fun _ : Fin 2 => (1 / 2 : ℝ))
      (fun ω : Fin 2 => ((ω.val : ℕ) : ℤ)) (1 / 2) := by
    intro i
    refine ⟨fun z => ?_, ⟨0, ?_⟩⟩
    · unfold OMA.S_mo_185157.atomMass
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      split_ifs with h0 h1 <;> first | (exfalso; omega) | norm_num
    · unfold OMA.S_mo_185157.atomMass
      rw [Fin.sum_univ_two]
      simp
  have key := h 2 (Fin 2) (fun _ _ => 1 / 2) (fun _ ω => ((ω.val : ℕ) : ℤ)) (fun _ => 1 / 2)
    (fun i => ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩) hmod 1
  have hs : OMA.S_mo_185157.sumMass (fun _ _ => (1 / 2 : ℝ))
      (fun (_ : Fin 2) (ω : Fin 2) => ((ω.val : ℕ) : ℤ)) 1 = 1 / 2 := by
    unfold OMA.S_mo_185157.sumMass
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, piFinTwoEquiv]
    norm_num
  rw [hs, Fin.prod_univ_two] at key
  norm_num at key
