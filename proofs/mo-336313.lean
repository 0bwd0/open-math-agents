import OMAStatements.S_mo_336313
import Mathlib

open Cardinal Matrix

private lemma card_padic_le_continuum (p : ℕ) [Fact p.Prime] :
    #(Padic p) ≤ 𝔠 := by
  have hsurj : Function.Surjective (Padic.mk (p := p)) := by
    intro x
    exact Quotient.exists_rep x
  have hinj : Function.Injective (fun f : PadicSeq p => (f : ℕ → ℚ)) :=
    fun _ _ h => CauSeq.ext (congr_fun h)
  calc
    #(Padic p) ≤ #(PadicSeq p) := Cardinal.mk_le_of_surjective hsurj
    _ ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective hinj
    _ = ℵ₀ ^ ℵ₀ := by simp
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

private lemma lift_of_ringHom {F K M : Type*} [Field F] [Field K] [Field M] [IsAlgClosed M]
    (j : F →+* K) (φ : F →+* M)
    (halg : ∀ x : K, ∃ P : Polynomial F, P ≠ 0 ∧ P.eval₂ j x = 0) :
    Nonempty (K →+* M) := by
  let _ : Algebra F K := j.toAlgebra
  let _ : Algebra F M := φ.toAlgebra
  have _ : Algebra.IsAlgebraic F K := ⟨fun x => by
    obtain ⟨P, hP0, hPx⟩ := halg x
    refine ⟨P, hP0, ?_⟩
    rw [Polynomial.aeval_def]
    exact hPx⟩
  exact ⟨(IsAlgClosed.lift (R := F) (S := K) (M := M)).toRingHom⟩

private lemma exists_ringHom_padic_complex (p : ℕ) [Fact p.Prime] :
    Nonempty (Padic p →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (Padic p)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have ht_card : #t = 𝔠 := by
    have hQ : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    have hC : ℵ₀ < #ℂ := by
      rw [Cardinal.mk_complex]
      exact Cardinal.aleph0_lt_continuum
    have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hQ hC
    rw [← h, Cardinal.mk_complex]
  have hst : #s ≤ #t := by
    rw [ht_card]
    exact (Cardinal.mk_set_le s).trans (card_padic_le_continuum p)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hst
  have h_indep : AlgebraicIndependent ℚ (((↑) : t → ℂ) ∘ f) :=
    ht.1.comp f f.injective
  let A : Subalgebra ℚ (Padic p) :=
    Algebra.adjoin ℚ (Set.range ((↑) : s → Padic p))
  let ψ : A →+* ℂ :=
    (Subalgebra.val _).toRingHom.comp
      (h_indep.aevalEquiv.toRingEquiv.toRingHom.comp
        hs.1.aevalEquiv.symm.toRingEquiv.toRingHom)
  have hψ_inj : Function.Injective ψ :=
    Subtype.val_injective.comp
      (h_indep.aevalEquiv.injective.comp hs.1.aevalEquiv.symm.injective)
  obtain ⟨j, hj⟩ : ∃ j : FractionRing A →+* Padic p,
      ∀ a : A, j (algebraMap A (FractionRing A) a) = a :=
    ⟨IsFractionRing.lift (A := A) (K := FractionRing A) (L := Padic p)
        (g := A.val.toRingHom) Subtype.val_injective,
      IsFractionRing.lift_algebraMap (g := A.val.toRingHom) Subtype.val_injective⟩
  obtain ⟨φ⟩ : Nonempty (FractionRing A →+* ℂ) :=
    ⟨IsFractionRing.lift (A := A) (K := FractionRing A) (L := ℂ) hψ_inj⟩
  have h_alg_sub : Algebra.IsAlgebraic A (Padic p) := hs.isAlgebraic
  refine lift_of_ringHom j φ (fun x => ?_)
  obtain ⟨P, hP0, hPx⟩ := h_alg_sub.isAlgebraic x
  refine ⟨P.map (algebraMap A (FractionRing A)), ?_, ?_⟩
  · intro h0
    exact hP0 (Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)) (by simpa using h0))
  · rw [Polynomial.eval₂_map]
    have hcomp : j.comp (algebraMap A (FractionRing A)) = algebraMap A (Padic p) := by
      ext a
      exact hj a
    rw [hcomp]
    exact hPx

private noncomputable def stdRep (p : ℕ) [Fact p.Prime] (ι : Padic p →+* ℂ) :
    Representation ℂ (SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' ((SpecialLinearGroup.map ι g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by
    simp [Matrix.toLin'_one]; rfl
  map_mul' g₁ g₂ := by
    simp [Matrix.toLin'_mul]; rfl

private lemma stdRep_injective (p : ℕ) [Fact p.Prime] (ι : Padic p →+* ℂ) :
    Function.Injective (stdRep p ι) := by
  intro g₁ g₂ h
  have hmat :
      ((SpecialLinearGroup.map ι g₁ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((SpecialLinearGroup.map ι g₂ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.toLin'.injective h
  ext i j
  have hij := congr_fun (congr_fun hmat i) j
  exact ι.injective hij

private lemma stdRep_isIrreducible (p : ℕ) [Fact p.Prime] (ι : Padic p →+* ℂ) :
    (stdRep p ι).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  suffices h : IsSimpleOrder (stdRep p ι).invtSubmodule by
    have _ : IsSimpleOrder (Submodule (MonoidAlgebra ℂ (SpecialLinearGroup (Fin 2) (Padic p))) (stdRep p ι).asModule) :=
      (stdRep p ι).mapSubmodule.isSimpleOrder_iff.mp h
    exact ⟨⟩
  have _ : Nontrivial (stdRep p ι).invtSubmodule := by
    refine ⟨⊥, ⊤, ?_⟩
    intro hbot
    have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : (stdRep p ι).invtSubmodule).1 := trivial
    rw [← hbot] at hmem
    have h0 : (![1, 0] : Fin 2 → ℂ) 0 = (0 : Fin 2 → ℂ) 0 := congr_fun hmem 0
    simp at h0
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hWne : W.1 ≠ ⊥ := by
      intro h
      apply hW
      exact Subtype.ext h
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    let g₁ : SpecialLinearGroup (Fin 2) (Padic p) :=
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let g₂ : SpecialLinearGroup (Fin 2) (Padic p) :=
      ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hg₁_mem : ∀ w ∈ W.1, stdRep p ι g₁ w ∈ W.1 := fun w hw =>
      ((Representation.mem_invtSubmodule (stdRep p ι)).mp W.2 g₁) hw
    have hg₂_mem : ∀ w ∈ W.1, stdRep p ι g₂ w ∈ W.1 := fun w hw =>
      ((Representation.mem_invtSubmodule (stdRep p ι)).mp W.2 g₂) hw
    have hg₁_eval : ∀ w : Fin 2 → ℂ, stdRep p ι g₁ w = ![w 0 + w 1, w 1] := by
      intro w
      ext i
      fin_cases i <;> simp [stdRep, g₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hg₂_eval : ∀ w : Fin 2 → ℂ, stdRep p ι g₂ w = ![w 0, w 0 + w 1] := by
      intro w
      ext i
      fin_cases i <;> simp [stdRep, g₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he₀ : (![1, 0] : Fin 2 → ℂ) ∈ W.1 := by
      by_cases hy : v 1 = 0
      · have hx : v 0 ≠ 0 := by
          intro hx
          apply hv0
          ext i
          fin_cases i
          · exact hx
          · exact hy
        have hsmul : (v 0)⁻¹ • v ∈ W.1 := W.1.smul_mem (v 0)⁻¹ hvW
        have heq : (v 0)⁻¹ • v = ![1, 0] := by
          ext i
          fin_cases i
          · simp [hx]
          · simp [hy]
        rwa [heq] at hsmul
      · have hdiff : stdRep p ι g₁ v - v ∈ W.1 := W.1.sub_mem (hg₁_mem v hvW) hvW
        have hsmul : (v 1)⁻¹ • (stdRep p ι g₁ v - v) ∈ W.1 := W.1.smul_mem (v 1)⁻¹ hdiff
        have heq : (v 1)⁻¹ • (stdRep p ι g₁ v - v) = ![1, 0] := by
          rw [hg₁_eval]
          ext i
          fin_cases i
          · simp [vecHead, hy]
          · simp [vecHead, vecTail]
        rwa [heq] at hsmul
    have he₁ : (![0, 1] : Fin 2 → ℂ) ∈ W.1 := by
      have hdiff : stdRep p ι g₂ ![1, 0] - ![1, 0] ∈ W.1 := W.1.sub_mem (hg₂_mem _ he₀) he₀
      have heq : stdRep p ι g₂ ![1, 0] - ![1, 0] = ![0, 1] := by
        rw [hg₂_eval]
        ext i
        fin_cases i <;> simp
      rwa [heq] at hdiff
    apply Subtype.ext
    change W.1 = ⊤
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i
      fin_cases i <;> simp
    rw [hw]
    exact W.1.add_mem (W.1.smul_mem (w 0) he₀) (W.1.smul_mem (w 1) he₁)

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p hp
  obtain ⟨ι⟩ := exists_ringHom_padic_complex p
  exact ⟨stdRep p ι, stdRep_isIrreducible p ι, stdRep_injective p ι⟩
