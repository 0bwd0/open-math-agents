import OMAStatements.S_mo_375597

private inductive Butterfly : Type
  | x0 | x1 | y0 | y1
  deriving DecidableEq

private def Butterfly.le (a b : Butterfly) : Prop :=
  a = b ∨ ((a = .x0 ∨ a = .x1) ∧ (b = .y0 ∨ b = .y1))

private instance : DecidableRel Butterfly.le := fun a b => by
  unfold Butterfly.le
  infer_instance

private instance : PartialOrder Butterfly where
  le := Butterfly.le
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [Butterfly.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [Butterfly.le]

private instance : DecidableLE Butterfly := inferInstanceAs (DecidableRel Butterfly.le)

private instance : DecidableLT Butterfly := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

private instance : Fintype Butterfly where
  elems := {.x0, .x1, .y0, .y1}
  complete a := by cases a <;> simp

private instance : LocallyFiniteOrder Butterfly where
  finsetIcc a b := Finset.univ.filter (fun z => a ≤ z ∧ z ≤ b)
  finsetIco a b := Finset.univ.filter (fun z => a ≤ z ∧ z < b)
  finsetIoc a b := Finset.univ.filter (fun z => a < z ∧ z ≤ b)
  finsetIoo a b := Finset.univ.filter (fun z => a < z ∧ z < b)
  finset_mem_Icc a b x := by simp
  finset_mem_Ico a b x := by simp
  finset_mem_Ioc a b x := by simp
  finset_mem_Ioo a b x := by simp

private lemma butterfly_connected : OMA.S_mo_375597.PosetConnected Butterfly := by
  intro a b
  have h_to_y0 : ∀ z : Butterfly,
      Relation.ReflTransGen (fun s t : Butterfly => s ≤ t ∨ t ≤ s) z .y0 := by
    intro z
    cases z
    · exact Relation.ReflTransGen.single (Or.inl (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    · exact Relation.ReflTransGen.single (Or.inl (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.head (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)) ?_
      exact Relation.ReflTransGen.single (Or.inl (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
  have h_from_y0 : ∀ z : Butterfly,
      Relation.ReflTransGen (fun s t : Butterfly => s ≤ t ∨ t ≤ s) .y0 z := by
    intro z
    cases z
    · exact Relation.ReflTransGen.single (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    · exact Relation.ReflTransGen.single (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.head (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) ?_
      exact Relation.ReflTransGen.single (Or.inl (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
  exact (h_to_y0 a).trans (h_from_y0 b)

private noncomputable def scaleHom (c : ℚ) :
    IncidenceAlgebra ℚ Butterfly →ₐ[ℚ] IncidenceAlgebra ℚ Butterfly where
  toFun f :=
    { toFun := fun a b => if a = .x0 ∧ b = .y0 then c * f a b else f a b
      eq_zero_of_not_le' := fun {_ _} h => by
        split_ifs with hxy
        · obtain ⟨rfl, rfl⟩ := hxy
          exact absurd (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩) h
        · exact f.eq_zero_of_not_le' h }
  map_one' := by
    ext a b
    by_cases h : a = .x0 ∧ b = .y0
    · obtain ⟨rfl, rfl⟩ := h
      simp [IncidenceAlgebra.one_apply]
    · simp [h]
  map_mul' f g := by
    ext a b
    simp only [IncidenceAlgebra.coe_mk, IncidenceAlgebra.mul_apply]
    by_cases h : a = .x0 ∧ b = .y0
    · obtain ⟨rfl, rfl⟩ := h
      have hIcc : Finset.Icc Butterfly.x0 .y0 = {.x0, .y0} := by
        ext z
        cases z <;> simp [Finset.mem_Icc, LE.le, Butterfly.le]
      simp only [ite_true, and_self]
      rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      simp [show Butterfly.x0 ≠ Butterfly.y0 by decide, show Butterfly.y0 ≠ Butterfly.x0 by decide]
      ring
    · simp only [h, ite_false]
      refine Finset.sum_congr rfl fun z hz => ?_
      have h1 : ¬(a = .x0 ∧ z = .y0) := fun ⟨ha, hz'⟩ => by
        subst ha; subst hz'
        have hle : Butterfly.y0 ≤ b := (Finset.mem_Icc.mp hz).2
        cases b <;> simp [LE.le, Butterfly.le] at hle h
      have h2 : ¬(z = .x0 ∧ b = .y0) := fun ⟨hz', hb⟩ => by
        subst hz'; subst hb
        have hle : a ≤ Butterfly.x0 := (Finset.mem_Icc.mp hz).1
        cases a <;> simp [LE.le, Butterfly.le] at hle h
      simp [h1, h2]
  map_zero' := by
    ext a b
    simp
  map_add' f g := by
    ext a b
    simp only [IncidenceAlgebra.coe_mk, IncidenceAlgebra.add_apply]
    split_ifs <;> ring
  commutes' r := by
    ext a b
    by_cases h : a = .x0 ∧ b = .y0
    · obtain ⟨rfl, rfl⟩ := h
      simp [Algebra.algebraMap_eq_smul_one, IncidenceAlgebra.one_apply]
    · simp [h, Algebra.algebraMap_eq_smul_one]

private noncomputable def scaleAut (c : ℚ) (hc : c ≠ 0) :
    IncidenceAlgebra ℚ Butterfly ≃ₐ[ℚ] IncidenceAlgebra ℚ Butterfly :=
  AlgEquiv.ofAlgHom (scaleHom c) (scaleHom c⁻¹)
    (by
      ext f a b
      by_cases h : a = .x0 ∧ b = .y0
      · simp [scaleHom, h, ← mul_assoc, mul_inv_cancel₀ hc]
      · simp [scaleHom, h])
    (by
      ext f a b
      by_cases h : a = .x0 ∧ b = .y0
      · simp [scaleHom, h, ← mul_assoc, inv_mul_cancel₀ hc]
      · simp [scaleHom, h])

private noncomputable def elemMat (p q : Butterfly) (hpq : p ≤ q) :
    IncidenceAlgebra ℚ Butterfly where
  toFun a b := if a = p ∧ b = q then 1 else 0
  eq_zero_of_not_le' {_ _} h := by
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact absurd hpq h
    · rfl

private lemma scaleAut_not_inner (c : ℚ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    scaleAut c hc0 ∉ (MulSemiringAction.toAlgAut (ConjAct (IncidenceAlgebra ℚ Butterfly)ˣ) ℚ
      (IncidenceAlgebra ℚ Butterfly)).range := by
  rintro ⟨cu, hu⟩
  let u : (IncidenceAlgebra ℚ Butterfly)ˣ := ConjAct.ofConjAct cu
  have hmul : ∀ f : IncidenceAlgebra ℚ Butterfly, scaleAut c hc0 f * u.val = u.val * f := by
    intro f
    have hf1 : cu • f = scaleAut c hc0 f := by
      simpa [MulSemiringAction.toAlgAut_apply] using AlgEquiv.ext_iff.mp hu f
    have hf : scaleAut c hc0 f = u.val * f * u.inv := by
      rw [← hf1]
      rfl
    rw [hf, mul_assoc, u.inv_val, mul_one]
  have hy0_ne : u.val .y0 .y0 ≠ 0 := by
    have h1 : (u.val * u.inv) .y0 .y0 = (1 : IncidenceAlgebra ℚ Butterfly) .y0 .y0 := by
      rw [u.val_inv]
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h1
    simp only [ite_true] at h1
    have hIcc : Finset.Icc Butterfly.y0 .y0 = {.y0} := Finset.Icc_self _
    rw [hIcc, Finset.sum_singleton] at h1
    exact left_ne_zero_of_mul_eq_one h1
  have off_diag : ∀ (p q : Butterfly) (hpq : p ≤ q) (hp : p = .x0 ∨ p = .x1)
      (hq : q = .y0 ∨ q = .y1),
      (if p = .x0 ∧ q = .y0 then c else 1) * u.val q q = u.val p p := by
    intro p q hpq hp hq
    have hpne : p ≠ q := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
    have hcomm := hmul (elemMat p q hpq)
    have h_pq := congr_fun (congr_fun (congr_arg DFunLike.coe hcomm) p) q
    have hIcc : Finset.Icc p q = {p, q} := by
      ext z
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        (cases z <;> simp [Finset.mem_Icc, LE.le, Butterfly.le])
    simp only [IncidenceAlgebra.mul_apply, scaleAut, AlgEquiv.ofAlgHom_apply, scaleHom,
      IncidenceAlgebra.coe_mk, elemMat] at h_pq
    rw [hIcc, Finset.sum_pair hpne, Finset.sum_pair hpne] at h_pq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at h_pq ⊢ <;> exact h_pq
  have h1 := off_diag .x0 .y0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩) (Or.inl rfl) (Or.inl rfl)
  have h2 := off_diag .x0 .y1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) (Or.inl rfl) (Or.inr rfl)
  have h3 := off_diag .x1 .y0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩) (Or.inr rfl) (Or.inl rfl)
  have h4 := off_diag .x1 .y1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩) (Or.inr rfl) (Or.inr rfl)
  simp only [and_self, ite_true] at h1
  simp only [show Butterfly.y1 ≠ .y0 by decide, show Butterfly.x1 ≠ .x0 by decide,
    and_false, false_and, ite_false, one_mul] at h2 h3 h4
  have h_eq : c * u.val .y0 .y0 = 1 * u.val .y0 .y0 := by linarith
  exact hc1 (mul_right_cancel₀ hy0_ne h_eq)

theorem OMA.solution : type_of% @OMA.S_mo_375597.main := by
  refine ⟨Butterfly, inferInstance, inferInstance, inferInstance, inferInstance,
    butterfly_connected, ℚ, inferInstance, ?_⟩
  refine Infinite.of_injective (fun n : ℕ => QuotientGroup.mk (scaleAut (n + 1 : ℚ) (by positivity))) ?_
  intro m n hmn
  rw [QuotientGroup.eq] at hmn
  have hinv : (scaleAut (m + 1 : ℚ) (by positivity))⁻¹ * scaleAut (n + 1 : ℚ) (by positivity) =
      scaleAut ((n + 1 : ℚ) / (m + 1 : ℚ)) (by positivity) := by
    ext f a b
    by_cases h : a = .x0 ∧ b = .y0
    · simp [scaleAut, scaleHom, h, div_eq_mul_inv]
      ring
    · simp [scaleAut, scaleHom, h]
  rw [hinv] at hmn
  by_contra hne
  apply scaleAut_not_inner ((n + 1 : ℚ) / (m + 1 : ℚ)) (by positivity)
  · intro heq
    rw [div_eq_one_iff_eq (by positivity)] at heq
    exact hne (Nat.cast_injective (add_right_cancel heq).symm)
  · exact hmn
