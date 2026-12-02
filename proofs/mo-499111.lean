import OMAStatements.S_mo_499111
import Mathlib

open scoped commutatorElement

namespace W281D

abbrev K : Type := RatFunc (ZMod 2)

noncomputable def t : K := RatFunc.X

noncomputable def w : K := (t - 1)⁻¹

lemma t_ne : t ≠ 0 := RatFunc.X_ne_zero

lemma t_pow_ne (n : ℕ) (hn : 0 < n) : t ^ n ≠ 1 := by
  intro h
  have h2 : algebraMap (Polynomial (ZMod 2)) K (Polynomial.X ^ n) =
      algebraMap (Polynomial (ZMod 2)) K 1 := by
    rw [map_pow, RatFunc.algebraMap_X, map_one]; exact h
  have h3 := RatFunc.algebraMap_injective (ZMod 2) h2
  have h4 := congrArg Polynomial.natDegree h3
  simp at h4
  omega

lemma t1_ne : t - 1 ≠ 0 := by
  intro h
  have : t ^ 1 = 1 := by rw [pow_one]; linear_combination h
  exact t_pow_ne 1 one_pos this

noncomputable def R : Subring K := Subring.closure {t, t⁻¹, w}

lemma t_mem : t ∈ R := Subring.subset_closure (by simp)
lemma ti_mem : t⁻¹ ∈ R := Subring.subset_closure (by simp)
lemma w_mem : w ∈ R := Subring.subset_closure (by simp)

lemma tz_mem (j : ℤ) : t ^ j ∈ R := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem t_mem n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem ti_mem _

lemma t1_mem : t - 1 ∈ R := sub_mem t_mem (one_mem _)

abbrev A : Type := ℤ →₀ R

noncomputable def D (c : ℤ → R) (d : ℤ) : A →ₗ[ℤ] A :=
  Finsupp.lsum ℤ (fun j => (Finsupp.lsingle (j + d)).comp (LinearMap.mulLeft ℤ (c j)))

@[simp] lemma D_single (c : ℤ → R) (d j : ℤ) (r : R) :
    D c d (Finsupp.single j r) = Finsupp.single (j + d) (c j * r) := by
  simp [D]

noncomputable def cx (j : ℤ) : R := ⟨w * t ^ j, mul_mem w_mem (tz_mem j)⟩
noncomputable def cxi (j : ℤ) : R := ⟨(t - 1) * t ^ (-j), mul_mem t1_mem (tz_mem (-j))⟩

lemma cx_cxi (j : ℤ) : cx j * cxi j = 1 := by
  apply Subtype.ext
  simp only [cx, cxi, Subring.coe_mul, Subring.coe_one, w]
  have := t1_ne
  have := t_ne
  rw [zpow_neg]
  field_simp

lemma cxi_cx (j : ℤ) : cxi j * cx j = 1 := by rw [mul_comm]; exact cx_cxi j

lemma ext_single {f g : A →ₗ[ℤ] A} (h : ∀ j r, f (Finsupp.single j r) = g (Finsupp.single j r)) :
    f = g := by
  apply Finsupp.lhom_ext
  exact h

noncomputable def X : A ≃ₗ[ℤ] A :=
  LinearEquiv.ofLinear (D cx 0) (D cxi 0)
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, add_zero, add_zero, ← mul_assoc, cx_cxi,
        one_mul, LinearMap.id_apply]))
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, add_zero, add_zero, ← mul_assoc, cxi_cx,
        one_mul, LinearMap.id_apply]))

noncomputable def Y : A ≃ₗ[ℤ] A :=
  LinearEquiv.ofLinear (D 1 1) (D 1 (-1))
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, Pi.one_apply, Pi.one_apply, one_mul, one_mul,
        LinearMap.id_apply, add_assoc, neg_add_cancel, add_zero]))
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, Pi.one_apply, Pi.one_apply, one_mul, one_mul,
        LinearMap.id_apply, add_assoc, add_neg_cancel, add_zero]))

noncomputable def tR : R := ⟨t, t_mem⟩
noncomputable def tiR : R := ⟨t⁻¹, ti_mem⟩
noncomputable def wR : R := ⟨w, w_mem⟩
noncomputable def t1R : R := ⟨t - 1, t1_mem⟩

noncomputable def Tm : A ≃ₗ[ℤ] A :=
  LinearEquiv.ofLinear (D (fun _ => tR) 0) (D (fun _ => tiR) 0)
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, add_zero, add_zero, ← mul_assoc,
        LinearMap.id_apply]
      have e : tR * tiR = 1 := by apply Subtype.ext; simp [tR, tiR, t_ne]
      rw [e, one_mul]))
    (ext_single (fun j r => by
      rw [LinearMap.comp_apply, D_single, D_single, add_zero, add_zero, ← mul_assoc,
        LinearMap.id_apply]
      have e : tiR * tR = 1 := by apply Subtype.ext; simp [tR, tiR, t_ne]
      rw [e, one_mul]))

lemma ext_equiv {f g : A ≃ₗ[ℤ] A} (h : ∀ j r, f (Finsupp.single j r) = g (Finsupp.single j r)) :
    f = g := by
  apply LinearEquiv.toLinearMap_injective
  exact ext_single h

lemma X_single (j : ℤ) (r : R) : X (Finsupp.single j r) = Finsupp.single j (cx j * r) := by
  rw [X, LinearEquiv.ofLinear_apply, D_single, add_zero]
lemma Xinv_single (j : ℤ) (r : R) :
    X⁻¹ (Finsupp.single j r) = Finsupp.single j (cxi j * r) := by
  rw [LinearEquiv.coe_inv, X, LinearEquiv.ofLinear_symm_apply, D_single, add_zero]
lemma Y_single (j : ℤ) (r : R) : Y (Finsupp.single j r) = Finsupp.single (j + 1) r := by
  rw [Y, LinearEquiv.ofLinear_apply, D_single, Pi.one_apply, one_mul]
lemma Yinv_single (j : ℤ) (r : R) :
    Y⁻¹ (Finsupp.single j r) = Finsupp.single (j - 1) r := by
  rw [LinearEquiv.coe_inv, Y, LinearEquiv.ofLinear_symm_apply, D_single, Pi.one_apply, one_mul,
    sub_eq_add_neg]
lemma Tm_single (j : ℤ) (r : R) : Tm (Finsupp.single j r) = Finsupp.single j (tR * r) := by
  rw [Tm, LinearEquiv.ofLinear_apply, D_single, add_zero]
lemma Tminv_single (j : ℤ) (r : R) : Tm⁻¹ (Finsupp.single j r) = Finsupp.single j (tiR * r) := by
  rw [LinearEquiv.coe_inv, Tm, LinearEquiv.ofLinear_symm_apply, D_single, add_zero]

lemma comm_XY : ⁅X, Y⁆ = Tm := by
  apply ext_equiv
  intro j r
  simp only [commutatorElement_def, LinearEquiv.mul_apply, Yinv_single, Xinv_single, Y_single,
    X_single, Tm_single, sub_add_cancel, ← mul_assoc]
  congr 2
  apply Subtype.ext
  simp only [cx, cxi, tR, Subring.coe_mul, w]
  have := t1_ne
  have := t_ne
  rw [zpow_neg, zpow_sub_one₀ t_ne]
  field_simp

lemma Tm_comm_X : ⁅Tm, X⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply ext_equiv
  intro j r
  simp only [LinearEquiv.mul_apply, X_single, Tm_single, ← mul_assoc]
  rw [mul_comm tR (cx j)]

lemma Tm_comm_Y : ⁅Tm, Y⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  apply ext_equiv
  intro j r
  simp only [LinearEquiv.mul_apply, Y_single, Tm_single]

noncomputable def gens : Fin 2 → (A ≃ₗ[ℤ] A) := ![X, Y]

lemma rels_ok : ∀ r ∈ OMA.S_mo_499111.rels, FreeGroup.lift gens r = 1 := by
  intro r hr
  simp only [OMA.S_mo_499111.rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_commutatorElement, OMA.S_mo_499111.gx, OMA.S_mo_499111.gy, FreeGroup.lift_apply_of]
    simp only [gens, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [comm_XY, Tm_comm_X]
  · simp only [map_commutatorElement, OMA.S_mo_499111.gx, OMA.S_mo_499111.gy, FreeGroup.lift_apply_of]
    simp only [gens, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [comm_XY, Tm_comm_Y]

noncomputable def ρ : OMA.S_mo_499111.H →* (A ≃ₗ[ℤ] A) := PresentedGroup.toGroup rels_ok

lemma ρx : ρ (PresentedGroup.of 0) = X := by
  simp [ρ, PresentedGroup.toGroup.of, gens]
lemma ρy : ρ (PresentedGroup.of 1) = Y := by
  simp [ρ, PresentedGroup.toGroup.of, gens]
lemma ρz : ρ OMA.S_mo_499111.z = Tm := by
  rw [OMA.S_mo_499111.z, map_commutatorElement, ρx, ρy, comm_XY]

lemma Tm_pow (n : ℕ) (j : ℤ) (r : R) :
    (Tm ^ n) (Finsupp.single j r) = Finsupp.single j (tR ^ n * r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih => rw [pow_succ, LinearEquiv.mul_apply, Tm_single, ih, ← mul_assoc, ← pow_succ]

end W281D

open W281D in
theorem OMA.solution : type_of% @OMA.S_mo_499111.main := by
  refine ⟨A, inferInstance, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · -- torsion
    intro f
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, two_pos, ?_⟩
    ext j
    simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, two_nsmul,
      AddMemClass.coe_add, ZeroMemClass.coe_zero]
    exact CharTwo.add_self_eq_zero _
  · -- cyclic
    refine ⟨Finsupp.single 0 1, ?_⟩
    set S := AddSubgroup.closure (Set.range fun h : OMA.S_mo_499111.H => ρ h (Finsupp.single 0 1))
      with hS
    have inv : ∀ g : OMA.S_mo_499111.H, ∀ v ∈ S, ρ g v ∈ S := by
      intro g v hv
      induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨h, rfl⟩ := hv
        apply AddSubgroup.subset_closure
        exact ⟨g * h, by simp only [map_mul, LinearEquiv.mul_apply]⟩
      | zero => simp
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | neg u _ hu => rw [map_neg]; exact neg_mem hu
    -- moves
    have shift : ∀ j r, Finsupp.single j r ∈ S → Finsupp.single (j + 1) r ∈ S := by
      intro j r h
      have := inv (PresentedGroup.of 1) _ h
      rwa [ρy, Y_single] at this
    have shiftb : ∀ j r, Finsupp.single j r ∈ S → Finsupp.single (j - 1) r ∈ S := by
      intro j r h
      have := inv (PresentedGroup.of 1)⁻¹ _ h
      rwa [map_inv, ρy, Yinv_single] at this
    have allj : ∀ r, Finsupp.single 0 r ∈ S → ∀ j, Finsupp.single j r ∈ S := by
      intro r h j
      induction j using Int.induction_on with
      | zero => exact h
      | succ i ih => exact shift _ _ ih
      | pred i ih => exact shiftb _ _ ih
    have mt : ∀ j r, Finsupp.single j r ∈ S → Finsupp.single j (tR * r) ∈ S := by
      intro j r h
      have := inv OMA.S_mo_499111.z _ h
      rwa [ρz, Tm_single] at this
    have mti : ∀ j r, Finsupp.single j r ∈ S → Finsupp.single j (tiR * r) ∈ S := by
      intro j r h
      have := inv OMA.S_mo_499111.z⁻¹ _ h
      rwa [map_inv, ρz, Tminv_single] at this
    have mx : ∀ r, Finsupp.single 0 r ∈ S → Finsupp.single 0 (wR * r) ∈ S := by
      intro r h
      have := inv (PresentedGroup.of 0) _ h
      rw [ρx, X_single] at this
      have e : cx 0 = wR := by apply Subtype.ext; simp [cx, wR]
      rwa [e] at this
    have key : ∀ x (hx : x ∈ R), ∀ s : R, (∀ j, Finsupp.single j s ∈ S) →
        ∀ j, Finsupp.single j (⟨x, hx⟩ * s) ∈ S := by
      intro x hx
      induction hx using Subring.closure_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · intro s hs j; exact mt j s (hs j)
        · intro s hs j; exact mti j s (hs j)
        · intro s hs j; exact allj _ (mx s (hs 0)) j
      | zero =>
        intro s hs j
        convert (zero_mem S) using 1
        rw [← Finsupp.single_zero j]
        congr 1
        apply Subtype.ext; simp
      | one =>
        intro s hs j
        convert hs j using 2
        apply Subtype.ext; simp
      | add x y _ _ hx hy =>
        intro s hs j
        have e : (⟨x + y, add_mem ‹_› ‹_›⟩ : R) * s = ⟨x, ‹_›⟩ * s + ⟨y, ‹_›⟩ * s := by
          apply Subtype.ext; simp [add_mul]
        rw [e, Finsupp.single_add]
        exact add_mem (hx s hs j) (hy s hs j)
      | neg x _ hx =>
        intro s hs j
        have e : (⟨-x, neg_mem ‹_›⟩ : R) * s = -(⟨x, ‹_›⟩ * s) := by
          apply Subtype.ext; simp
        rw [e, Finsupp.single_neg]
        exact neg_mem (hx s hs j)
      | mul x y _ _ hx hy =>
        intro s hs j
        have e : (⟨x * y, mul_mem ‹_› ‹_›⟩ : R) * s = ⟨x, ‹_›⟩ * (⟨y, ‹_›⟩ * s) := by
          apply Subtype.ext; simp [mul_assoc]
        rw [e]
        exact hx _ (hy s hs) j
    have h1 : ∀ j, Finsupp.single j (1 : R) ∈ S := by
      apply allj
      apply AddSubgroup.subset_closure
      exact ⟨1, by simp⟩
    have all : ∀ f : A, f ∈ S := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => exact zero_mem _
      | add f g hf hg => exact add_mem hf hg
      | single j r =>
        have := key r.1 r.2 1 h1 j
        rwa [mul_one] at this
    exact eq_top_iff.mpr (fun f _ => all f)
  · -- not FG
    intro hfg
    have hfin : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hfg
    have htor : Module.IsTorsion ℤ A := by
      intro f
      refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
      show (2 : ℤ) • f = 0
      ext j
      simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, two_zsmul,
        AddMemClass.coe_add, ZeroMemClass.coe_zero]
      exact CharTwo.add_self_eq_zero _
    have := Module.finite_of_fg_torsion A htor
    have hinj : Function.Injective (fun n : ℤ => (Finsupp.single n (1 : R) : A)) := by
      intro a b hab
      by_contra hne
      have := congrArg (fun f : A => f a) hab
      simp [Finsupp.single_apply, Ne.symm hne] at this
    have : Infinite A := Infinite.of_injective _ hinj
    exact not_finite A
  · -- z infinite order
    rw [ρz]
    intro hfin
    obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
    have h := congrArg (fun e : A ≃ₗ[ℤ] A => e (Finsupp.single 0 1)) hpow
    have h' : Finsupp.single 0 (tR ^ n * 1) = Finsupp.single (0 : ℤ) (1 : R) := by
      rw [← Tm_pow]; exact h
    have h2 := congrArg (fun f : A => ((f 0 : R) : K)) h'
    simp [tR] at h2
    exact t_pow_ne n hn h2
  · -- index
    have htop : AddSubgroup.closure
        (Set.range fun b : A => ρ OMA.S_mo_499111.z b - b) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      apply AddSubgroup.subset_closure
      refine ⟨D (fun _ => wR) 0 f, ?_⟩
      rw [ρz]
      have : ∀ g : A, Tm (D (fun _ => wR) 0 g) - D (fun _ => wR) 0 g = g := by
        intro g
        have hl : (Tm.toLinearMap ∘ₗ D (fun _ => wR) 0) - D (fun _ => wR) 0 = LinearMap.id := by
          apply ext_single
          intro j r
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, D_single,
            add_zero, Tm_single, LinearMap.id_apply, ← Finsupp.single_sub, ← mul_assoc, ← sub_mul]
          congr 1
          have e : tR * wR - wR = 1 := by
            apply Subtype.ext
            show t * w - w = 1
            simp only [w]
            have := t1_ne
            field_simp
          rw [e, one_mul]
        exact congrArg (fun F : A →ₗ[ℤ] A => F g) hl
      exact this f
    rw [htop, AddSubgroup.index_top]
    exact one_ne_zero
