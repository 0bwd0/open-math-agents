import OMAStatements.S_mo_299629
import Mathlib

namespace W202

open CategoryTheory

abbrev R : Type := ZMod 4

def c (n : ℤ) : R := if 0 ≤ n then 2 else if n % 2 = 0 then 1 else 0

theorem c_nonneg (n : ℤ) (h : 0 ≤ n) : c n = 2 := by simp [c, h]
theorem c_even (n : ℤ) (h : n < 0) (h2 : n % 2 = 0) : c n = 1 := by
  simp [c, h2, not_le.2 h]
theorem c_odd (n : ℤ) (h : n < 0) (h2 : n % 2 = 1) : c n = 0 := by
  simp [c, h2, not_le.2 h]

theorem c_sq (n : ℤ) : c (n + 1) * c n = 0 := by
  by_cases h : 0 ≤ n
  · rw [c_nonneg n h, c_nonneg (n + 1) (by omega)]; decide
  · rcases Int.emod_two_eq_zero_or_one n with h2 | h2
    · by_cases h1 : n + 1 < 0
      · rw [c_odd (n + 1) h1 (by omega)]; simp
      · exfalso; omega
    · rw [c_odd n (by omega) h2]; simp

theorem c_exact (j : ℤ) (hj : j ≠ 0) (x : R) (hx : c j * x = 0) : ∃ y : R, c (j - 1) * y = x := by
  by_cases h : 0 < j
  · rw [c_nonneg j (by omega)] at hx
    rw [c_nonneg (j - 1) (by omega)]
    revert x; decide
  · have hneg : j < 0 := by omega
    rcases Int.emod_two_eq_zero_or_one j with h2 | h2
    · rw [c_even j hneg h2] at hx
      exact ⟨0, by simpa using hx.symm⟩
    · exact ⟨x, by rw [c_even (j - 1) (by omega) (by omega)]; simp⟩

noncomputable def dmap (n : ℤ) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (c n • (LinearMap.id : R →ₗ[R] R))


noncomputable def F : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of R R) dmap (by
    intro n
    ext
    change c (n + 1) * (c n * 1) = 0
    rw [← mul_assoc, c_sq, zero_mul])

theorem F_d (i j : ℤ) (h : i + 1 = j) : F.d i j = dmap i := by
  subst h
  exact CochainComplex.of_d (fun _ => ModuleCat.of R R) dmap _

theorem F_exact (j : ℤ) (hj : j ≠ 0) : F.ExactAt j := by
  rw [HomologicalComplex.exactAt_iff' F (j - 1) j (j + 1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let x' : R := x
  have h := congrArg (fun m : ModuleCat.of R R ⟶ ModuleCat.of R R => m.hom x') (F_d j (j + 1) rfl)
  have hx' : c j * x' = 0 := h.symm.trans hx
  obtain ⟨y, hy⟩ := c_exact j hj x' hx'
  refine ⟨y, ?_⟩
  have h' := congrArg (fun m : ModuleCat.of R R ⟶ ModuleCat.of R R => m.hom y)
    (F_d (j - 1) j (by omega))
  exact h'.trans hy

def Msub : Submodule R R := LinearMap.ker ((2 : R) • (LinearMap.id : R →ₗ[R] R))

theorem mem_Msub (x : R) : x ∈ Msub ↔ 2 * x = 0 := by
  simp [Msub]

abbrev M : ModuleCat.{0} R := ModuleCat.of R Msub

noncomputable def φ0 : M ⟶ ModuleCat.of R R := ModuleCat.ofHom Msub.subtype

noncomputable def φ : M ⟶ F.X 0 := φ0

theorem φ_d (k : ℤ) (hk : (ComplexShape.up ℤ).Rel 0 k) : φ ≫ F.d 0 k = 0 := by
  have hk' : (0 : ℤ) + 1 = k := hk
  rw [F_d 0 k hk']
  ext x
  have := (mem_Msub x.1).1 x.2
  change c 0 * x.1 = 0
  rw [c_nonneg 0 le_rfl]
  exact this

noncomputable abbrev S : CochainComplex (ModuleCat.{0} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M

noncomputable def s : S ⟶ F := HomologicalComplex.mkHomFromSingle φ φ_d

theorem key (g : ModuleCat.of R R ⟶ M) : φ0 ≫ g = 0 := by
  ext x
  obtain ⟨r, hr⟩ : ∃ r : R, x.1 = 2 * r := by
    have := (mem_Msub x.1).1 x.2
    revert this
    generalize x.1 = y
    revert y; decide
  have h1 : g.hom (x.1) = (2 : R) • g.hom r := by
    rw [hr, ← smul_eq_mul, map_smul]
  have h2 : (2 : R) • g.hom r = 0 := by
    apply Subtype.ext
    have := (mem_Msub (g.hom r).1).1 (g.hom r).2
    simpa using this
  change ((g.hom x.1 : Msub) : R) = 0
  rw [h1, h2]
  rfl

theorem s_comp (f : F ⟶ S) : s ≫ f = 0 := by
  apply HomologicalComplex.from_single_hom_ext
  have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M
  have h0 : φ ≫ f.f 0 = 0 := by
    have := key (f.f 0 ≫ e.hom)
    rw [← cancel_mono e.hom, Category.assoc, Limits.zero_comp]
    exact this
  simp [s, h0]

theorem s_qis : QuasiIso s := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' s (-1) 0 1 (by simp) (by simp)]
    rw [ShortComplex.quasiIso_iff_of_zeros _ (by simp <;> rfl) (by simp <;> rfl)
      (by
        show F.d (-1) 0 = 0
        rw [F_d (-1) 0 (by omega)]
        ext
        change c (-1) * 1 = 0
        rw [c_odd (-1) (by omega) (by omega)]; simp)]
    have hmono : Mono (s.f 0) := by
      have : Mono φ := (ModuleCat.mono_iff_injective φ).2 Subtype.val_injective
      simp only [s, HomologicalComplex.mkHomFromSingle_f]
      infer_instance
    refine ⟨?_, hmono⟩
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    let x' : R := x
    have h := congrArg (fun m : ModuleCat.of R R ⟶ ModuleCat.of R R => m.hom x') (F_d 0 1 rfl)
    have hx' : c 0 * x' = 0 := h.symm.trans hx
    rw [c_nonneg 0 le_rfl] at hx'
    refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M).inv
      ⟨x', (mem_Msub x').2 hx'⟩, ?_⟩
    have e : s.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M).hom ≫ φ :=
      HomologicalComplex.mkHomFromSingle_f φ φ_d
    have h2 := congrArg (fun m => (ConcreteCategory.hom m)
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M).inv
        ⟨x', (mem_Msub x').2 hx'⟩)) e
    refine h2.trans ?_
    simp
    rfl
  · exact (quasiIsoAt_iff_exactAt s i
      (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 M i hi)).2 (F_exact i hi)

theorem F_free (n : ℤ) : Module.Free R (F.X n) := by
  show Module.Free R R
  infer_instance

theorem M_not_zero : ¬ Limits.IsZero M := by
  intro h
  have := ModuleCat.subsingleton_of_isZero h
  have h2 : (⟨2, (mem_Msub 2).2 (by decide)⟩ : Msub) = 0 := Subsingleton.elim _ _
  have h3 := congrArg Subtype.val h2
  revert h3
  simp only [ZeroMemClass.coe_zero]
  decide

theorem no_qis (f : F ⟶ S) : ¬ QuasiIso f := by
  intro hf
  have h1 : QuasiIso (s ≫ f) := by
    have := s_qis
    infer_instance
  rw [s_comp] at h1
  have h2 : QuasiIsoAt (0 : S ⟶ S) 0 := inferInstance
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_zero] at h2
  have h3 : Limits.IsZero (S.homology 0) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    have := IsIso.hom_inv_id (0 : S.homology 0 ⟶ S.homology 0)
    rw [Limits.zero_comp] at this
    exact this.symm
  exact M_not_zero (h3.of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ) M).symm)

end W202

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_299629.main := by
  intro h
  let _ := HasDerivedCategory.standard (ModuleCat.{0} W202.R)
  have : IsIso (DerivedCategory.Q.map W202.s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ W202.s).2 W202.s_qis
  obtain ⟨f, hf⟩ := h W202.R W202.M W202.F W202.F_free
    ⟨(asIso (DerivedCategory.Q.map W202.s)).symm⟩
  exact W202.no_qis f hf

