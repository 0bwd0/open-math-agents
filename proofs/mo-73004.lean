import OMAStatements.S_mo_73004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  refine ⟨fun n hn perms => ?_, fun n => ?_⟩
  · refine ⟨fun _ => 0, fun s => ∑ i, if s i then (1 : ℝ) else 0, fun _ _ _ => rfl, fun p _ s => ?_,
      fun _ => false, fun _ => true, rfl, ?_⟩
    · exact Equiv.sum_comp p (fun i => if s i then (1 : ℝ) else 0)
    · simp only [Bool.false_eq_true, if_false, if_true, Finset.sum_const_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact this.ne
  · refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), fun p hp s => ?_, fun reps h => ?_⟩
    · simp only [Set.mem_singleton_iff] at hp; subst hp; rfl
    · have hall : ∀ s, s ∈ reps := by
        intro s
        obtain ⟨t, ht, hts⟩ := h s
        have : t = s := by
          have h1 : (Fintype.equivFin (Fin n → Bool) t : ℕ) = Fintype.equivFin (Fin n → Bool) s := by
            have hts' : ((Fintype.equivFin (Fin n → Bool) t : ℕ) : ℝ) = ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ) := hts
            exact_mod_cast hts'
          exact (Fintype.equivFin _).injective (Fin.ext h1)
        rwa [← this]
      have : reps = Finset.univ := Finset.eq_univ_of_forall hall
      rw [this, Finset.card_univ]
      simp
