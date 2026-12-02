import OMAStatements.S_mo_330178
-- Credit: @Oceanswave

/-!
A three-element specialization chain `0 ⤳ 1 ⤳ 2` is a finite `T0`, sober, hence Noetherian
spectral space. If a functor `G` satisfied `G ⋙ underlying = inclusion`, this space would be
homeomorphic to `PrimeSpectrum R` for some Noetherian commutative ring `R`, forcing `R` to
have exactly three prime ideals `p₀ < p₁ < p₂`. Choosing `a ∈ p₂ \ p₁` makes `p₂` the unique
(hence minimal) prime over the principal ideal `(a)`, so Krull's principal ideal theorem gives
`p₂.height ≤ 1`, contradicting the strict prime chain `p₀ < p₁ < p₂`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open OMA.S_mo_330178 (SpectralObject AffineObject inclusion underlying)

private structure Chain3.{u} : Type u where
  val : ULift.{u} (Fin 3)

private def chain3Equiv.{u} : Chain3.{u} ≃ Fin 3 where
  toFun x := x.val.down
  invFun i := ⟨⟨i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma chain3_cases.{u} (y : Chain3.{u}) :
    y = ⟨⟨0⟩⟩ ∨ y = ⟨⟨1⟩⟩ ∨ y = ⟨⟨2⟩⟩ := by
  rcases y with ⟨⟨i⟩⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private instance chain3Finite.{u} : Finite Chain3.{u} :=
  Finite.of_equiv (Fin 3) chain3Equiv.symm

private instance chain3Top.{u} : TopologicalSpace Chain3.{u} where
  IsOpen s := ∀ a ∈ s, ∀ b : Chain3.{u}, b.val.down ≤ a.val.down → b ∈ s
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hs ht a ha b hba := ⟨hs a ha.1 b hba, ht a ha.2 b hba⟩
  isOpen_sUnion _ hS a ha b hba := by
    rcases ha with ⟨s, hsS, has⟩
    exact ⟨s, hsS, hS s hsS a has b hba⟩

private lemma chain3_specializes_iff.{u} (x y : Chain3.{u}) :
    x ⤳ y ↔ x.val.down ≤ y.val.down := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    exact h {z : Chain3.{u} | z.val.down ≤ y.val.down}
      (fun _ ha _ hba => le_trans hba ha) (le_rfl : y.val.down ≤ y.val.down)
  · intro hxy s hs hy
    exact hs y hy x hxy

private instance chain3T0.{u} : T0Space Chain3.{u} :=
  (t0Space_iff_inseparable Chain3.{u}).mpr fun x y h => by
    have hxy : x.val.down ≤ y.val.down := (chain3_specializes_iff x y).mp h.specializes
    have hyx : y.val.down ≤ x.val.down := (chain3_specializes_iff y x).mp h.specializes'
    exact chain3Equiv.injective (le_antisymm hxy hyx)

private instance chain3QuasiSober.{u} : QuasiSober Chain3.{u} where
  sober {S} hSirr hScl := by
    have hup : ∀ a ∈ S, ∀ b : Chain3.{u}, a.val.down ≤ b.val.down → b ∈ S := by
      intro a ha b hab
      by_contra hb
      exact (isOpen_compl_iff.mpr hScl) b hb a hab ha
    by_cases h0 : (⟨⟨0⟩⟩ : Chain3.{u}) ∈ S
    · refine ⟨⟨⟨0⟩⟩, isGenericPoint_iff_specializes.mpr fun y => ?_⟩
      rw [chain3_specializes_iff]
      have h0y : (0 : Fin 3) ≤ y.val.down := by
        rcases chain3_cases y with rfl | rfl | rfl <;> decide
      exact ⟨fun _ => hup ⟨⟨0⟩⟩ h0 y h0y, fun _ => h0y⟩
    · by_cases h1 : (⟨⟨1⟩⟩ : Chain3.{u}) ∈ S
      · refine ⟨⟨⟨1⟩⟩, isGenericPoint_iff_specializes.mpr fun y => ?_⟩
        rw [chain3_specializes_iff]
        refine ⟨fun h => hup ⟨⟨1⟩⟩ h1 y h, fun hy => ?_⟩
        rcases chain3_cases y with rfl | rfl | rfl
        · exact False.elim (h0 hy)
        · exact le_rfl
        · decide
      · obtain ⟨w, hw⟩ := hSirr.1
        have h2 : (⟨⟨2⟩⟩ : Chain3.{u}) ∈ S := by
          rcases chain3_cases w with rfl | rfl | rfl
          · exact False.elim (h0 hw)
          · exact False.elim (h1 hw)
          · exact hw
        refine ⟨⟨⟨2⟩⟩, isGenericPoint_iff_specializes.mpr fun y => ?_⟩
        rw [chain3_specializes_iff]
        refine ⟨fun h => hup ⟨⟨2⟩⟩ h2 y h, fun hy => ?_⟩
        rcases chain3_cases y with rfl | rfl | rfl
        · exact False.elim (h0 hy)
        · exact False.elim (h1 hy)
        · exact le_rfl

private instance chain3Spectral.{u} : SpectralSpace Chain3.{u} where

private theorem no_functor.{u} :
    ¬ ∃ G : SpectralObject.{u} ⥤ AffineObject.{u}, G ⋙ underlying = inclusion := by
  rintro ⟨G, hG⟩
  let X : SpectralObject.{u} := ⟨TopCat.of Chain3.{u}, inferInstance, inferInstance⟩
  have hobj : underlying.obj (G.obj X) = inclusion.obj X :=
    congrArg (fun F => F.obj X) hG
  obtain ⟨R, hNoeth, ⟨eSch⟩⟩ := (G.obj X).presentation
  let isoTop : TopCat.of Chain3.{u} ≅ Scheme.forgetToTop.obj (Spec R) :=
    eqToIso hobj.symm ≪≫ Scheme.forgetToTop.mapIso eSch
  let e : Chain3.{u} ≃ₜ PrimeSpectrum R := TopCat.homeoOfIso isoTop
  have he_le : ∀ x y : Chain3.{u}, e x ≤ e y ↔ x.val.down ≤ y.val.down := fun x y => by
    rw [PrimeSpectrum.le_iff_specializes, e.isInducing.specializes_iff, chain3_specializes_iff]
  let x0 : Chain3.{u} := ⟨⟨0⟩⟩
  let x1 : Chain3.{u} := ⟨⟨1⟩⟩
  let x2 : Chain3.{u} := ⟨⟨2⟩⟩
  let p₀ : PrimeSpectrum R := e x0
  let p₁ : PrimeSpectrum R := e x1
  let p₂ : PrimeSpectrum R := e x2
  have hp01 : p₀.asIdeal < p₁.asIdeal :=
    lt_of_le_of_ne ((he_le x0 x1).mpr (by decide)) fun h =>
      (by decide : (0 : Fin 3) ≠ 1)
        (congrArg (fun x : Chain3.{u} => x.val.down) (e.injective (PrimeSpectrum.ext h)))
  have hp12 : p₁.asIdeal < p₂.asIdeal :=
    lt_of_le_of_ne ((he_le x1 x2).mpr (by decide)) fun h =>
      (by decide : (1 : Fin 3) ≠ 2)
        (congrArg (fun x : Chain3.{u} => x.val.down) (e.injective (PrimeSpectrum.ext h)))
  obtain ⟨a, ha2, ha1⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hp12)
  have ha0 : a ∉ p₀.asIdeal := fun h => ha1 (hp01.le h)
  have hp2min : p₂.asIdeal ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨p₂.isPrime, (Ideal.span_singleton_le_iff_mem p₂.asIdeal).mpr ha2⟩, ?_⟩
    intro q ⟨hqprime, haq⟩ _
    have hqa : a ∈ q := (Ideal.span_singleton_le_iff_mem q).mp haq
    let q' : PrimeSpectrum R := ⟨q, hqprime⟩
    have hq_eq : q' = e (e.symm q') := (e.apply_symm_apply q').symm
    rcases chain3_cases (e.symm q') with h | h | h
    · have hq0 : q = p₀.asIdeal := congrArg PrimeSpectrum.asIdeal (hq_eq.trans (congrArg e h))
      exact False.elim (ha0 (hq0 ▸ hqa))
    · have hq1 : q = p₁.asIdeal := congrArg PrimeSpectrum.asIdeal (hq_eq.trans (congrArg e h))
      exact False.elim (ha1 (hq1 ▸ hqa))
    · have hq2 : q = p₂.asIdeal := congrArg PrimeSpectrum.asIdeal (hq_eq.trans (congrArg e h))
      exact hq2.symm.le
  have hle1 : p₂.asIdeal.height ≤ ((1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_one]
    exact @Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes R _ hNoeth
      (Ideal.span {a}) inferInstance p₂.asIdeal hp2min
  have h1lt : p₁.asIdeal.height < ((1 : ℕ) : ℕ∞) :=
    Ideal.height_le_iff.mp hle1 p₁.asIdeal p₁.isPrime hp12
  rw [Nat.cast_one] at h1lt
  have h1le0 : p₁.asIdeal.height ≤ ((0 : ℕ) : ℕ∞) :=
    le_of_eq ((Order.lt_one_iff.mp h1lt).trans Nat.cast_zero.symm)
  have h0lt : p₀.asIdeal.height < ((0 : ℕ) : ℕ∞) :=
    Ideal.height_le_iff.mp h1le0 p₀.asIdeal p₀.isPrime hp01
  rw [Nat.cast_zero] at h0lt
  simp at h0lt

theorem OMA.solution : type_of% @OMA.S_mo_330178.main :=
  no_functor
