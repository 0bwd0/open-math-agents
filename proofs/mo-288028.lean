import OMAStatements.S_mo_288028
import Mathlib

/-!
A line restricting to a double divisor `D + D` gives a class `cl D` with `cl D + cl D = k` and
`h0 (cl D) = 1` (degree 2, no pencil), hence an odd theta characteristic. Conversely an odd theta
characteristic has a section `D`, and `D + D` lies in the line series. Doubling is injective on
`P →₀ ℕ`, and `uniqueSections` plus injectivity of `restriction` make the two maps inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288028.main := by
  intro P L G S _ cl k restriction h0 arf spinTheta parity lineSeries lineDegree sections
    uniqueSections noPencil
  have F1 : ∀ D E : P →₀ ℕ, OMA.S_mo_288028.degree (D + E) =
      OMA.S_mo_288028.degree D + OMA.S_mo_288028.degree E := by
    intro D E
    unfold OMA.S_mo_288028.degree
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have F2 : ∀ D E : P →₀ ℕ, D + D = E + E → D = E := by
    intro D E h
    ext p
    have := DFunLike.congr_fun h p
    simp only [Finsupp.add_apply] at this
    omega
  have F4 : ∀ l D, restriction l = D + D → cl D + cl D = k ∧ h0 (cl D) = 1 := by
    intro l D hl
    have hdeg : OMA.S_mo_288028.degree D = 2 := by
      have := lineDegree l
      rw [hl, F1] at this
      omega
    have hk : cl D + cl D = k := by
      rw [← map_add]
      exact (lineSeries.2 _).mpr ⟨l, hl⟩
    refine ⟨hk, ?_⟩
    have h1 := (sections (cl D)).mpr ⟨D, rfl⟩
    have h2 := noPencil D hdeg
    omega
  have A : ∀ l : {l // ∃ D, restriction l = D + D}, ∃ s : {s : S // arf s = 1},
      ∀ D, restriction l.val = D + D → (spinTheta s.val).val = cl D := by
    rintro ⟨l, D₀, hD₀⟩
    obtain ⟨hk, h1⟩ := F4 l D₀ hD₀
    refine ⟨⟨spinTheta.symm ⟨cl D₀, hk⟩, ?_⟩, ?_⟩
    · rw [parity, Equiv.apply_symm_apply]
      show ((h0 (cl D₀) : ℕ) : ZMod 2) = 1
      rw [h1, Nat.cast_one]
    · intro D hD
      rw [Equiv.apply_symm_apply]
      exact congrArg cl (F2 _ _ (hD₀.symm.trans hD))
  have B : ∀ s : {s : S // arf s = 1}, ∃ l : {l // ∃ D, restriction l = D + D},
      ∀ D, restriction l.val = D + D → (spinTheta s.val).val = cl D := by
    rintro ⟨s, hs⟩
    rw [parity] at hs
    have hodd := Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp hs)
    have hpos : 0 < h0 (spinTheta s).val := by omega
    obtain ⟨D, hD⟩ := (sections _).mp hpos
    have hk : cl (D + D) = k := by
      rw [map_add, hD]
      exact (spinTheta s).property
    obtain ⟨l, hl⟩ := (lineSeries.2 _).mp hk
    refine ⟨⟨l, D, hl⟩, fun D' hD' => ?_⟩
    rw [← F2 _ _ (hl.symm.trans hD')]
    exact hD.symm
  choose f hf using A
  choose g hg using B
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · intro l
    obtain ⟨D, hD⟩ := l.property
    obtain ⟨D', hD'⟩ := (g (f l)).property
    have e1 := hf l D hD
    have e2 := hg (f l) D' hD'
    have h1 := (F4 _ D hD).2
    have hDD : D = D' := uniqueSections D D' h1 (e1.symm.trans e2)
    apply Subtype.ext
    apply lineSeries.1
    rw [hD', hD, hDD]
  · intro s
    obtain ⟨D, hD⟩ := (g s).property
    have e1 := hg s D hD
    have e2 := hf (g s) D hD
    apply Subtype.ext
    apply spinTheta.injective
    exact Subtype.ext (e2.trans e1.symm)
