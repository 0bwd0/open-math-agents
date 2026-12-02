import OMAStatements.S_mo_408686
import Mathlib

namespace OMA.W75

open CategoryTheory CategoryTheory.Limits HomologicalComplex

abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

noncomputable abbrev Zo : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit

noncomputable def Xf (A B C : ModuleCat.{0} ℤ) : ℤ → ModuleCat.{0} ℤ
  | 0 => A
  | 1 => B
  | 2 => C
  | _ => Zo

noncomputable def dd (A B C : ModuleCat.{0} ℤ) (f : A ⟶ B) (g : B ⟶ C) :
    ∀ n : ℤ, Xf A B C n ⟶ Xf A B C (n + 1)
  | 0 => f
  | 1 => g
  | _ => 0

lemma dd_sq (A B C : ModuleCat.{0} ℤ) (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0) :
    ∀ n : ℤ, dd A B C f g n ≫ dd A B C f g (n + 1) = 0 := by
  intro n
  rcases n with (_ | _ | _ | k) | k
  · exact h
  · exact comp_zero
  · exact zero_comp
  · exact zero_comp
  · exact zero_comp

noncomputable abbrev tri (A B C : ModuleCat.{0} ℤ) (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (Xf A B C) (dd A B C f g) (dd_sq A B C f g h)


lemma isZero_Zo : IsZero Zo := ModuleCat.isZero_of_subsingleton _

lemma tri_d (A B C : ModuleCat.{0} ℤ) (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0) (n : ℤ) :
    (tri A B C f g h).d n (n + 1) = dd A B C f g n :=
  CochainComplex.of_d _ _ n

noncomputable abbrev zZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
noncomputable abbrev qQ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℚ
noncomputable abbrev qz : ModuleCat.{0} ℤ := ModuleCat.of ℤ QZ

noncomputable def inc : zZ ⟶ qQ := ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
noncomputable def pr : qQ ⟶ qz :=
  ModuleCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

lemma inc_apply (n : ℤ) : inc n = (n : ℚ) := rfl
lemma pr_apply (x : ℚ) : pr x = (QuotientAddGroup.mk x : QZ) := rfl

lemma hip : inc ≫ pr = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  change ((n : ℚ) : QZ) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨n, by simp⟩

noncomputable abbrev cI := tri zZ qQ qz inc pr hip
noncomputable abbrev cM := tri zZ Zo Zo 0 0 (by simp)
noncomputable abbrev cE := tri qQ qz Zo pr 0 comp_zero

lemma ratToInt (φ : ℚ →ₗ[ℤ] ℤ) (x : ℚ) : φ x = 0 := by
  set a := φ x with ha
  have hm : (0 : ℤ) < |a| + 1 := by positivity
  have hx : x = (|a| + 1) • (x / ((|a| + 1 : ℤ) : ℚ)) := by
    rw [zsmul_eq_mul]
    have : ((|a| + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  have hd : (|a| + 1) ∣ a := by
    refine ⟨φ (x / ((|a| + 1 : ℤ) : ℚ)), ?_⟩
    rw [ha]
    conv_lhs => rw [hx]
    rw [map_zsmul, smul_eq_mul]
  exact Int.eq_zero_of_abs_lt_dvd hd (by linarith)


noncomputable def gc : ∀ i : ℤ, cI.X i ⟶ cM.X i
  | 0 => 𝟙 zZ
  | _ => 0

noncomputable def fc : ∀ i : ℤ, cM.X i ⟶ cE.X i
  | 0 => inc
  | _ => 0

noncomputable def g0 : cI ⟶ cM := CochainComplex.ofHom gc (by
  intro i
  rcases i with (_ | _ | _ | k) | k
  · exact isZero_Zo.eq_of_tgt _ _
  · exact isZero_Zo.eq_of_tgt _ _
  · exact isZero_Zo.eq_of_tgt _ _
  · exact isZero_Zo.eq_of_src _ _
  · exact isZero_Zo.eq_of_src _ _)

noncomputable def f0 : cM ⟶ cE := CochainComplex.ofHom fc (by
  intro i
  rcases i with (_ | _ | _ | k) | k
  · rw [tri_d, tri_d]
    change inc ≫ pr = 0 ≫ 0
    rw [hip, zero_comp]
  · exact isZero_Zo.eq_of_src _ _
  · exact isZero_Zo.eq_of_src _ _
  · exact isZero_Zo.eq_of_src _ _
  · exact isZero_Zo.eq_of_src _ _)

noncomputable def hh : ∀ i j : ℤ, cI.X i ⟶ cE.X j
  | 1, 0 => 𝟙 qQ
  | 2, 1 => -(𝟙 qz)
  | _, _ => 0

noncomputable def H0 : Homotopy (g0 ≫ f0) 0 where
  hom := hh
  zero := by
    intro i j hij
    rcases i with (_ | _ | _ | k) | k <;> rcases j with (_ | _ | _ | l) | l <;>
      first | rfl | (exfalso; exact hij rfl)
  comm := by
    intro i
    rw [dNext_eq hh (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq hh (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp)]
    rcases i with (_ | _ | _ | k) | k
    · change (𝟙 zZ ≫ inc : zZ ⟶ cE.X 0) = (inc ≫ 𝟙 qQ : zZ ⟶ cE.X 0) + (0 : zZ ⟶ cE.X (0 - 1)) ≫ cE.d (0 - 1) 0 + 0
      simp only [zero_comp, add_zero]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change ((0 : qQ ⟶ Zo) ≫ (0 : Zo ⟶ qz) : cI.X 1 ⟶ cE.X 1) =
        (pr ≫ (-(𝟙 qz)) : cI.X 1 ⟶ cE.X 1) + (𝟙 qQ ≫ pr : cI.X 1 ⟶ cE.X 1) + 0
      simp only [add_zero]
      erw [zero_comp, Preadditive.comp_neg, Category.comp_id]
      exact (neg_add_cancel _).symm
    · exact isZero_Zo.eq_of_tgt _ _
    · exact isZero_Zo.eq_of_src _ _
    · exact isZero_Zo.eq_of_src _ _


lemma g0_not (h : Homotopy g0 0) : False := by
  have hc := h.comm 0
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    show cM.d (-1) 0 = 0 from isZero_Zo.eq_of_src _ _, comp_zero, add_zero,
    HomologicalComplex.zero_f, add_zero] at hc
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) (show ↑(cI.X 0) from Int.ofNat 1)
  change (1 : ℤ) = (h.hom 1 0).hom ((cI.d 0 1).hom (show ↑(cI.X 0) from Int.ofNat 1)) at h1
  exact one_ne_zero (h1.trans (ratToInt (h.hom 1 0).hom _))

lemma pr_exact (x : ℚ) (hx : pr x = 0) : ∃ n : ℤ, inc n = x := by
  rw [pr_apply, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  exact ⟨n, by rw [inc_apply, ← hn]; simp⟩

lemma cI_exact (j : ℤ) : cI.ExactAt j := by
  rcases j with (_ | _ | _ | k) | k
  · change cI.ExactAt 0
    rw [exactAt_iff' cI (-1) 0 1 (by simp) (by simp),
      ShortComplex.exact_iff_mono _ (isZero_Zo.eq_of_src _ _)]
    change Mono inc
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact Int.cast_injective (α := ℚ) hab
  · change cI.ExactAt 1
    rw [exactAt_iff' cI 0 1 2 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨n, hn⟩ := pr_exact (show ℚ from x) hx
    exact ⟨n, hn⟩
  · change cI.ExactAt 2
    rw [exactAt_iff' cI 1 2 3 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x _
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x : QZ)
    exact ⟨q, hq⟩
  · exact ExactAt.of_isZero isZero_Zo
  · exact ExactAt.of_isZero isZero_Zo

lemma f0_qi : QuasiIso f0 := by
  rw [quasiIso_iff]
  intro i
  rcases i with (_ | _ | _ | k) | k
  · change QuasiIsoAt f0 0
    rw [quasiIsoAt_iff' f0 (-1) 0 1 (by simp) (by simp),
      ShortComplex.quasiIso_iff_of_zeros _ (isZero_Zo.eq_of_src _ _) (isZero_Zo.eq_of_tgt _ _)
        (isZero_Zo.eq_of_src _ _)]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨n, hn⟩ := pr_exact (show ℚ from x) hx
      exact ⟨n, hn⟩
    · change Mono inc
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      exact Int.cast_injective (α := ℚ) hab
  · change QuasiIsoAt f0 1
    rw [quasiIsoAt_iff_exactAt f0 _ (ExactAt.of_isZero (K := cM) (i := 1) isZero_Zo),
      exactAt_iff' cE 0 1 2 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x _
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x : QZ)
    exact ⟨q, hq⟩
  · refine (quasiIsoAt_iff_exactAt f0 _ ?_).2 ?_
    · exact ExactAt.of_isZero isZero_Zo
    · exact ExactAt.of_isZero isZero_Zo
  · refine (quasiIsoAt_iff_exactAt f0 _ ?_).2 ?_
    · exact ExactAt.of_isZero isZero_Zo
    · exact ExactAt.of_isZero isZero_Zo
  · refine (quasiIsoAt_iff_exactAt f0 _ ?_).2 ?_
    · exact ExactAt.of_isZero isZero_Zo
    · exact ExactAt.of_isZero isZero_Zo

lemma injQ : Injective qQ :=
  Module.injective_object_of_injective_module ℤ ℚ (inj := (Module.Baer.of_divisible ℚ).injective)

lemma injQZ : Injective qz :=
  Module.injective_object_of_injective_module ℤ QZ (inj := (Module.Baer.of_divisible QZ).injective)

end OMA.W75

namespace OMA.W75

open CategoryTheory CategoryTheory.Limits HomologicalComplex

lemma hIbelow : ∀ j : ℤ, j < 0 → IsZero (cI.X j) := by
  intro j hj
  rcases j with k | k
  · exact absurd hj (not_lt.mpr (Int.natCast_nonneg k))
  · exact isZero_Zo

lemma hIinj : ∀ j : ℤ, 0 < j → Injective (cI.X j) := by
  intro j hj
  rcases j with (_ | _ | _ | k) | k
  · exact absurd hj (by decide)
  · exact injQ
  · exact injQZ
  · exact isZero_Zo.injective
  · exact absurd hj (by omega)

lemma hMz : ∀ j : ℤ, j ≠ 0 → IsZero (cM.X j) := by
  intro j hj
  rcases j with (_ | _ | _ | k) | k
  · exact absurd rfl hj
  · exact isZero_Zo
  · exact isZero_Zo
  · exact isZero_Zo
  · exact isZero_Zo

lemma hEz : ∀ j : ℤ, j < 0 → IsZero (cE.X j) := by
  intro j hj
  rcases j with k | k
  · exact absurd hj (not_lt.mpr (Int.natCast_nonneg k))
  · exact isZero_Zo

lemma hEinj : ∀ j : ℤ, Injective (cE.X j) := by
  intro j
  rcases j with (_ | _ | _ | k) | k
  · exact injQ
  · exact injQZ
  · exact isZero_Zo.injective
  · exact isZero_Zo.injective
  · exact isZero_Zo.injective

end OMA.W75

open CategoryTheory CategoryTheory.Limits HomologicalComplex OMA.W75 in
theorem OMA.solution : type_of% @OMA.S_mo_408686.main := by
  intro H
  have hb := H ℤ cI cM cE f0 cI_exact ⟨0, hIbelow, hIinj⟩ hMz hEz hEinj f0_qi 0
  simp only at hb
  have key : (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map g0 ≫
      (shiftFunctorZero _ ℤ).inv.app
        ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj cM) = 0 := by
    apply hb.1
    simp only
    rw [Category.assoc, ← (shiftFunctorZero _ ℤ).inv.naturality, Functor.id_map,
      ← Category.assoc, ← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H0,
      Functor.map_zero, zero_comp, zero_comp]
  have k2 := congrArg (· ≫ (shiftFunctorZero _ ℤ).hom.app
    ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj cM)) key
  simp only [Category.assoc, Iso.inv_hom_id_app, zero_comp] at k2
  obtain ⟨h⟩ := (HomotopyCategory.quotient_map_eq_zero_iff g0).1 k2
  exact g0_not h
