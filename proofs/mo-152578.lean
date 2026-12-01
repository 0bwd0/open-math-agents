import OMAStatements.S_mo_152578

open OMA.S_mo_152578

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hchi i j
  constructor
  · rintro ⟨u, v, hadj, hcu, hcv⟩ heq
    have hne : c u ≠ c v := c.valid hadj
    rw [hcu] at hne
    apply hne
    apply e.injective
    rw [heq, hcv]
  · intro hij
    by_contra hno
    push Not at hno
    let k : Fin n := e.symm j
    have hik : i ≠ k := fun h => hij (by simp [k, h])
    let T := {m : Fin n // m ≠ i}
    have hcard : Fintype.card T = n - 1 := by
      simp [T, Fintype.card_subtype_compl]
    let f : V → T := fun v => if hv : c v = i then ⟨k, hik.symm⟩ else ⟨c v, hv⟩
    let c' : G.Coloring (Fin (Fintype.card T)) :=
      SimpleGraph.Coloring.mk
        (fun v => Fintype.equivFin T (f v))
        (by
          intro u v hadj hEq
          have hf : f u = f v := (Fintype.equivFin T).injective hEq
          have hval : (f u).1 = (f v).1 := congrArg Subtype.val hf
          have hne : c u ≠ c v := c.valid hadj
          by_cases hu : c u = i <;> by_cases hv : c v = i
          · exact hne (hu.trans hv.symm)
          · simp only [f, hu, ↓reduceDIte, hv] at hval
            exact hno u v hadj hu (by simp [k, hval.symm])
          · simp only [f, hu, ↓reduceDIte, hv] at hval
            exact hno v u hadj.symm hv (by simp [k, hval])
          · simp only [f, hu, ↓reduceDIte, hv] at hval
            exact hne hval)
    have hcol : G.Colorable (n - 1) := by
      rw [← hcard]
      exact ⟨c'⟩
    have hle : G.chromaticNumber ≤ (n - 1 : ℕ) := hcol.chromaticNumber_le
    have hlt : (n - 1 : ℕ∞) < n := by
      exact_mod_cast Nat.sub_lt (Fin.pos i) zero_lt_one
    exact not_lt_of_ge (le_trans hchi hle) hlt
