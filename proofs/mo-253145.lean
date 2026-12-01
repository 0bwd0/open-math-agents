import OMAStatements.S_mo_253145
-- Credit: @Oceanswave

/-!
A binary relation `r : Fin 3 → Fin 3 → Bool` satisfies `valid r` if and only if it is the
strict total order `fun x y => decide (σ x < σ y)` induced by a permutation
`σ : Equiv.Perm (Fin 3)`. This map is injective (since any strictly monotone permutation
of `Fin 3` is the identity), so the cardinality of `Finset.univ.filter valid` equals
`Fintype.card (Equiv.Perm (Fin 3)) = 3! = 6`.
-/

private def toRel (σ : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3 → Bool :=
  fun x y => decide (σ x < σ y)

theorem OMA.solution : type_of% @OMA.S_mo_253145.main := by
  have hinj : Function.Injective toRel := by
    intro σ τ h
    have hlt : ∀ x y : Fin 3, σ x < σ y ↔ τ x < τ y := fun x y => by
      have hxy := congr_fun (congr_fun h x) y
      simpa only [toRel, decide_eq_decide] using hxy
    let ρ : Equiv.Perm (Fin 3) := σ.symm.trans τ
    have hρlt : ∀ u v : Fin 3, u < v → ρ u < ρ v := fun u v huv => by
      have h1 : σ (σ.symm u) < σ (σ.symm v) := by
        simpa only [Equiv.apply_symm_apply] using huv
      exact (hlt (σ.symm u) (σ.symm v)).mp h1
    have h01 : (ρ 0).val < (ρ 1).val := hρlt 0 1 (by decide)
    have h12 : (ρ 1).val < (ρ 2).val := hρlt 1 2 (by decide)
    have hρid : ∀ u : Fin 3, ρ u = u := fun u => by
      have h2 : (ρ 2).val < 3 := (ρ 2).isLt
      fin_cases u
      · exact Fin.ext (by show (ρ 0).val = 0; omega)
      · exact Fin.ext (by show (ρ 1).val = 1; omega)
      · exact Fin.ext (by show (ρ 2).val = 2; omega)
    exact Equiv.ext fun x => by
      have hx := hρid (σ x)
      simpa only [ρ, Equiv.trans_apply, Equiv.symm_apply_apply] using hx.symm
  have h_eq : Finset.univ.filter OMA.S_mo_253145.valid = Finset.univ.image toRel := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hirr, htrans, hcov, _⟩
      obtain ⟨a, b, c, hab, hbc, _⟩ := hcov 0
      have hac : r a c = true := htrans a b c hab hbc
      have hba : r b a = false := by
        cases h : r b a
        · rfl
        · have h' := htrans a b a hab h
          rw [hirr a] at h'
          exact absurd h' (by decide)
      have hcb : r c b = false := by
        cases h : r c b
        · rfl
        · have h' := htrans b c b hbc h
          rw [hirr b] at h'
          exact absurd h' (by decide)
      have hca : r c a = false := by
        cases h : r c a
        · rfl
        · have h' := htrans a c a hac h
          rw [hirr a] at h'
          exact absurd h' (by decide)
      have hne_ab : a ≠ b := fun h => by
        subst h; rw [hirr a] at hab; exact absurd hab (by decide)
      have hne_bc : b ≠ c := fun h => by
        subst h; rw [hirr b] at hbc; exact absurd hbc (by decide)
      have hne_ac : a ≠ c := fun h => by
        subst h; rw [hirr a] at hac; exact absurd hac (by decide)
      have h3 : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x => by
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · refine Or.inr (Or.inr (Fin.ext ?_))
            have ha := a.isLt
            have hb := b.isLt
            have hc := c.isLt
            have hx := x.isLt
            have hab' : a.val ≠ b.val := mt Fin.ext hne_ab
            have hbc' : b.val ≠ c.val := mt Fin.ext hne_bc
            have hac' : a.val ≠ c.val := mt Fin.ext hne_ac
            have hxa' : x.val ≠ a.val := mt Fin.ext hxa
            have hxb' : x.val ≠ b.val := mt Fin.ext hxb
            omega
      let f : Fin 3 → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
      let g : Fin 3 → Fin 3 := fun k => if k = 0 then a else if k = 1 then b else c
      have hfa : f a = 0 := if_pos rfl
      have hfb : f b = 1 := by dsimp only [f]; rw [if_neg hne_ab.symm, if_pos rfl]
      have hfc : f c = 2 := by dsimp only [f]; rw [if_neg hne_ac.symm, if_neg hne_bc.symm]
      have hleft : Function.LeftInverse g f := fun x => by
        rcases h3 x with rfl | rfl | rfl
        · rw [hfa]; rfl
        · rw [hfb]; rfl
        · rw [hfc]; rfl
      have hright : Function.RightInverse g f := fun k => by
        fin_cases k
        · exact hfa
        · exact hfb
        · exact hfc
      let σ : Equiv.Perm (Fin 3) := ⟨f, g, hleft, hright⟩
      have hσa : σ a = 0 := hfa
      have hσb : σ b = 1 := hfb
      have hσc : σ c = 2 := hfc
      refine ⟨σ, funext fun x => funext fun y => ?_⟩
      rcases h3 x with rfl | rfl | rfl <;> rcases h3 y with rfl | rfl | rfl
      · simp only [toRel, hσa, hirr]; rfl
      · simp only [toRel, hσa, hσb, hab]; rfl
      · simp only [toRel, hσa, hσc, hac]; rfl
      · simp only [toRel, hσb, hσa, hba]; rfl
      · simp only [toRel, hσb, hirr]; rfl
      · simp only [toRel, hσb, hσc, hbc]; rfl
      · simp only [toRel, hσc, hσa, hca]; rfl
      · simp only [toRel, hσc, hσb, hcb]; rfl
      · simp only [toRel, hσc, hirr]; rfl
    · rintro ⟨σ, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        simp [toRel]
      · intro x y z hxy hyz
        simp only [toRel, decide_eq_true_eq] at hxy hyz ⊢
        exact lt_trans hxy hyz
      · intro x
        refine ⟨σ.symm 0, σ.symm 1, σ.symm 2, ?_, ?_, ?_⟩
        · simp only [toRel, Equiv.apply_symm_apply]; decide
        · simp only [toRel, Equiv.apply_symm_apply]; decide
        · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) (σ x) with h | h | h
          · exact Or.inl (σ.eq_symm_apply.mpr h)
          · exact Or.inr (Or.inl (σ.eq_symm_apply.mpr h))
          · exact Or.inr (Or.inr (σ.eq_symm_apply.mpr h))
      · rintro ⟨a, b, c, d, hab, hbc, hcd⟩
        simp only [toRel, decide_eq_true_eq] at hab hbc hcd
        have h1 : (σ a).val < (σ b).val := hab
        have h2 : (σ b).val < (σ c).val := hbc
        have h3 : (σ c).val < (σ d).val := hcd
        have h4 : (σ d).val < 3 := (σ d).isLt
        omega
  rw [h_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rfl
