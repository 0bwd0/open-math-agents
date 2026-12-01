import OMAStatements.S_mo_235664
import Mathlib

open OMA.S_mo_235664

private lemma ad_pow_mem_lowerCentralSeries {L : Type*} [LieRing L] (x y : L) (n : ℕ) :
    (LieAlgebra.ad ℤ L x ^ n) y ∈ LieModule.lowerCentralSeries ℤ L L n := by
  induction n with
  | zero =>
    simp [LieModule.lowerCentralSeries_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ih

private lemma exists_ad_pow_eq_zero {L : Type*} [LieRing L] [h : LieRing.IsNilpotent L] :
    ∃ c : ℕ, ∀ x y : L, (LieAlgebra.ad ℤ L x ^ c) y = 0 := by
  obtain ⟨c, hc⟩ := h.nilpotent (R := ℤ)
  refine ⟨c, fun x y => ?_⟩
  have hmem := ad_pow_mem_lowerCentralSeries x y c
  rw [hc] at hmem
  exact (LieSubmodule.mem_bot _).mp hmem

private lemma ad_pow_fixed {L : Type*} [LieRing L] {x y : L} (h : ⁅x, y⁆ = y) (n : ℕ) :
    (LieAlgebra.ad ℤ L x ^ n) y = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, h]

private lemma lie_der_apply {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (D₁ D₂ : LieDerivation k L L) (x : L) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

private lemma not_isLieAbelian_of_infinite_dim {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (hinf : ¬ FiniteDimensional k L) [h_nil : LieRing.IsNilpotent (LieDerivation k L L)] :
    ¬ IsLieAbelian L := by
  intro hab
  have hnt : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : L)
  have hspan_lt : Submodule.span k ({e₁} : Set L) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro hEq
    have hfin : Module.Finite k (Submodule.span k ({e₁} : Set L)) :=
      Module.Finite.span_of_finite k (Set.finite_singleton e₁)
    rw [hEq] at hfin
    exact hinf (Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl))
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : L, e₂ ∉ Submodule.span k ({e₁} : Set L) := by
    by_contra h
    push Not at h
    exact hspan_lt.ne (eq_top_iff.mpr fun x _ => h x)
  have he₁_not_mem : e₁ ∉ Submodule.span k ({e₂} : Set L) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
      exact he₁ hc.symm
    apply he₂
    rw [Submodule.mem_span_singleton]
    refine ⟨c⁻¹, ?_⟩
    rw [← hc, inv_smul_smul₀ hc0]
  obtain ⟨φ₀, hφ₀_ne, hφ₀_ker⟩ := Submodule.exists_le_ker_of_notMem he₂
  obtain ⟨ψ₀, hψ₀_ne, hψ₀_ker⟩ := Submodule.exists_le_ker_of_notMem he₁_not_mem
  let φ : L →ₗ[k] k := (φ₀ e₂)⁻¹ • φ₀
  let ψ : L →ₗ[k] k := (ψ₀ e₁)⁻¹ • ψ₀
  have hφ₂ : φ e₂ = 1 := by simp [φ, inv_mul_cancel₀ hφ₀_ne]
  have hφ₁ : φ e₁ = 0 := by
    have : φ₀ e₁ = 0 := hφ₀_ker (Submodule.subset_span (Set.mem_singleton e₁))
    simp [φ, this]
  have hψ₁ : ψ e₁ = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀_ne]
  have hψ₂ : ψ e₂ = 0 := by
    have : ψ₀ e₂ = 0 := hψ₀_ker (Submodule.subset_span (Set.mem_singleton e₂))
    simp [ψ, this]
  let A : LieDerivation k L L :=
    { toLinearMap := ψ.smulRight e₁
      leibniz' := fun a b => by simp [hab.trivial] }
  let B : LieDerivation k L L :=
    { toLinearMap := φ.smulRight e₁
      leibniz' := fun a b => by simp [hab.trivial] }
  have hAB : ⁅A, B⁆ = B := by
    ext x
    change A (B x) - B (A x) = B x
    change ψ (φ x • e₁) • e₁ - φ (ψ x • e₁) • e₁ = φ x • e₁
    simp [map_smul, hψ₁, hφ₁]
  obtain ⟨c, hc⟩ := exists_ad_pow_eq_zero (L := LieDerivation k L L)
  have hB0 : B = 0 := by
    have := hc A B
    rwa [ad_pow_fixed hAB c] at this
  have : B e₂ = 0 := by rw [hB0]; rfl
  change φ e₂ • e₁ = 0 at this
  rw [hφ₂, one_smul] at this
  exact he₁ this

private lemma lcs_ad_le {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (n : ℕ) :
    LieModule.lowerCentralSeries k L L n ≤
      LieIdeal.comap (LieDerivation.ad k L)
        (LieModule.lowerCentralSeries k (LieDerivation k L L) (LieDerivation k L L) n) := by
  induction n with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero, LieModule.lowerCentralSeries_zero]
    exact le_top
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro a _ b hb
    change LieDerivation.ad k L ⁅a, b⁆ ∈
      LieModule.lowerCentralSeries k (LieDerivation k L L) (LieDerivation k L L) (n + 1)
    rw [(LieDerivation.ad k L).map_lie a b, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hb)

private lemma lieRing_isNilpotent_of_der_isNilpotent {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [h_nil : LieRing.IsNilpotent (LieDerivation k L L)] :
    LieRing.IsNilpotent L := by
  obtain ⟨c, hc⟩ := h_nil.nilpotent (R := ℤ)
  have hc_k : LieModule.lowerCentralSeries k (LieDerivation k L L) (LieDerivation k L L) c = ⊥ := by
    ext D
    have := Set.ext_iff.mp
      (LieModule.coe_lowerCentralSeries_eq_int (R := k) (L := LieDerivation k L L)
        (M := LieDerivation k L L) c) D
    rw [hc] at this
    simpa using this
  have hL_k : LieModule.lowerCentralSeries k L L (c + 1) = ⊥ := by
    rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro a _ b hb
    have had : LieDerivation.ad k L b ∈
        LieModule.lowerCentralSeries k (LieDerivation k L L) (LieDerivation k L L) c :=
      lcs_ad_le c hb
    rw [hc_k] at had
    have hb0 : LieDerivation.ad k L b = 0 := (LieSubmodule.mem_bot _).mp had
    have hba : ⁅b, a⁆ = 0 := by
      have := congrArg (fun D : LieDerivation k L L => D a) hb0
      simpa [LieDerivation.coe_ad_apply_eq_ad_apply] using this
    have hab : ⁅a, b⁆ = 0 := by
      rw [← lie_skew a b, hba, neg_zero]
    rw [hab]
    exact LieSubmodule.zero_mem _
  refine ⟨⟨c + 1, ?_⟩⟩
  ext x
  have := Set.ext_iff.mp (LieModule.coe_lowerCentralSeries_eq_int (R := k) (L := L) (M := L) (c + 1)) x
  rw [hL_k] at this
  simpa using this.symm

private def centralDerivation {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (φ : L →ₗ[k] k) (hφ : (LieModule.lowerCentralSeries k L L 1 : Submodule k L) ≤ LinearMap.ker φ)
    (z : L) (hz : z ∈ LieAlgebra.center k L) : LieDerivation k L L where
  toLinearMap := φ.smulRight z
  leibniz' a b := by
    have hab : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries k L L 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    have hφab : φ ⁅a, b⁆ = 0 := hφ hab
    have haz : ⁅a, z⁆ = 0 := hz a
    have hbz : ⁅b, z⁆ = 0 := hz b
    simp [hφab, haz, hbz]

private lemma center_le_lcs_one {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (hnab : ¬ IsLieAbelian L) [h_nil : LieRing.IsNilpotent (LieDerivation k L L)] :
    (LieAlgebra.center k L : Submodule k L) ≤ (LieModule.lowerCentralSeries k L L 1 : Submodule k L) := by
  intro z hz
  by_contra hz_not_mem
  let I : Submodule k L := (LieModule.lowerCentralSeries k L L 1 : Submodule k L)
  obtain ⟨ψ₀, hψ₀_ne, hψ₀_ker⟩ := Submodule.exists_le_ker_of_notMem hz_not_mem
  let ψ : L →ₗ[k] k := (ψ₀ z)⁻¹ • ψ₀
  have hψz : ψ z = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀_ne]
  have hψ_ker : I ≤ LinearMap.ker ψ := by
    intro x hx
    have h0 : ψ₀ x = 0 := hψ₀_ker hx
    simp [ψ, h0]
  have hsup_lt : Submodule.span k ({z} : Set L) ⊔ I < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro hEq
    have hlcs12 : LieModule.lowerCentralSeries k L L 1 ≤ LieModule.lowerCentralSeries k L L 2 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lie_le_iff]
      intro a _ b _
      have ha : a ∈ Submodule.span k ({z} : Set L) ⊔ I := by rw [hEq]; trivial
      have hb : b ∈ Submodule.span k ({z} : Set L) ⊔ I := by rw [hEq]; trivial
      rw [Submodule.mem_sup] at ha hb
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      rw [Submodule.mem_span_singleton] at ha₁ hb₁
      obtain ⟨ca, rfl⟩ := ha₁
      obtain ⟨cb, rfl⟩ := hb₁
      have hz_right : ∀ w : L, ⁅w, z⁆ = 0 := fun w => hz w
      have hz_left : ∀ w : L, ⁅z, w⁆ = 0 := fun w => by
        rw [← lie_skew z w, hz_right w, neg_zero]
      have hbr : ⁅ca • z + a₂, cb • z + b₂⁆ = ⁅a₂, b₂⁆ := by
        simp [add_lie, lie_add, smul_lie, lie_smul, hz_left, hz_right]
      rw [hbr, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a₂) hb₂
    have hlcs_le : ∀ n : ℕ, LieModule.lowerCentralSeries k L L 1 ≤
        LieModule.lowerCentralSeries k L L (n + 1) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        refine le_trans hlcs12 ?_
        change LieModule.lowerCentralSeries k L L (1 + 1) ≤
          LieModule.lowerCentralSeries k L L (n + 1 + 1)
        rw [LieModule.lowerCentralSeries_succ k L L 1,
          LieModule.lowerCentralSeries_succ k L L (n + 1)]
        exact LieSubmodule.mono_lie le_rfl ih
    have hLnil : LieRing.IsNilpotent L := lieRing_isNilpotent_of_der_isNilpotent (k := k)
    obtain ⟨c, hc⟩ := hLnil.nilpotent (R := ℤ)
    have hc_k : LieModule.lowerCentralSeries k L L c = ⊥ := by
      ext x
      have := Set.ext_iff.mp (LieModule.coe_lowerCentralSeries_eq_int (R := k) (L := L) (M := L) c) x
      rw [hc] at this
      simpa using this
    have hbot : LieModule.lowerCentralSeries k L L 1 = ⊥ := by
      cases c with
      | zero =>
        rw [LieModule.lowerCentralSeries_zero] at hc_k
        exact le_bot_iff.mp (hc_k ▸ le_top)
      | succ c =>
        exact le_bot_iff.mp (hc_k ▸ hlcs_le c)
    apply hnab
    refine ⟨fun a b => ?_⟩
    have hab : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries k L L 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    rw [hbot] at hab
    exact (LieSubmodule.mem_bot _).mp hab
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hsup_lt
  have hφz : φ z = 0 := hφ_ker (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton z)))
  have hφI : I ≤ LinearMap.ker φ := le_trans le_sup_right hφ_ker
  let E : LieDerivation k L L := centralDerivation ψ hψ_ker z hz
  let δ : LieDerivation k L L := centralDerivation φ hφI z hz
  have hEδ : ⁅E, δ⁆ = δ := by
    ext x
    change E (δ x) - δ (E x) = δ x
    change ψ (φ x • z) • z - φ (ψ x • z) • z = φ x • z
    simp [map_smul, hψz, hφz]
  obtain ⟨c, hc⟩ := exists_ad_pow_eq_zero (L := LieDerivation k L L)
  have hδ0 : δ = 0 := by
    have := hc E δ
    rwa [ad_pow_fixed hEδ c] at this
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz_not_mem
    exact hz_not_mem (Submodule.zero_mem _)
  obtain ⟨w, hw⟩ : ∃ w : L, φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (LinearMap.ext fun x => h x)
  have hδw : δ w = 0 := by rw [hδ0]; rfl
  change φ w • z = 0 at hδw
  rcases smul_eq_zero.mp hδw with h | h
  · exact hw h
  · exact hz0 h

private lemma ad_der_pow_ad {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (D : LieDerivation k L L) (x : L) (n : ℕ) :
    (LieAlgebra.ad ℤ (LieDerivation k L L) D ^ n) (LieDerivation.ad k L x) =
      LieDerivation.ad k L (((D : L →ₗ[k] L) ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply,
      LieDerivation.lie_der_ad_eq_ad_der, pow_succ', Module.End.mul_apply]
    rfl

private lemma sub_pow_der_coe {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (D : LieDerivation k L L) (δ : LieDerivation k L L) (n : ℕ) :
    (((LinearMap.mulLeft k (D : L →ₗ[k] L) - LinearMap.mulRight k (D : L →ₗ[k] L)) ^ n)
      (δ : L →ₗ[k] L)) =
      (((LieAlgebra.ad ℤ (LieDerivation k L L) D ^ n) δ : LieDerivation k L L) : L →ₗ[k] L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    ext x
    simp [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Module.End.mul_apply]
    rfl

private lemma mulLeft_pow_apply {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (f g : Module.End k L) (n : ℕ) :
    (LinearMap.mulLeft k f ^ n) g = f ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

private lemma mulRight_pow_apply {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (f g : Module.End k L) (n : ℕ) :
    (LinearMap.mulRight k f ^ n) g = g * f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulRight_apply, pow_succ, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_235664.main := by
  intro k _ L _ _ hinf h_nil D
  have hnab : ¬ IsLieAbelian L := not_isLieAbelian_of_infinite_dim hinf
  have hLnil : LieRing.IsNilpotent L := lieRing_isNilpotent_of_der_isNilpotent (k := k)
  have hnt : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  have hlcs_lt : (LieModule.lowerCentralSeries k L L 1 : Submodule k L) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hEq : LieModule.lowerCentralSeries k L L 1 = ⊤ := by
      ext x
      have hx : x ∈ (⊤ : Submodule k L) := trivial
      rw [← htop] at hx
      simpa using hx
    have hall : ∀ n : ℕ, LieModule.lowerCentralSeries k L L n = ⊤ := by
      intro n
      induction n with
      | zero => exact LieModule.lowerCentralSeries_zero k L L
      | succ n ih =>
        rw [LieModule.lowerCentralSeries_succ, ih]
        simpa [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] using hEq
    obtain ⟨c, hc⟩ := hLnil.nilpotent (R := ℤ)
    have hc_k : LieModule.lowerCentralSeries k L L c = ⊥ := by
      ext x
      have := Set.ext_iff.mp (LieModule.coe_lowerCentralSeries_eq_int (R := k) (L := L) (M := L) c) x
      rw [hc] at this
      simpa using this
    rw [hall c] at hc_k
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have : x ∈ (⊥ : LieSubmodule k L L) := hc_k ▸ LieSubmodule.mem_top x
    exact hx ((LieSubmodule.mem_bot _).mp this)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlcs_lt
  obtain ⟨w, hw⟩ : ∃ w : L, φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (LinearMap.ext fun x => h x)
  obtain ⟨c, hc⟩ := exists_ad_pow_eq_zero (L := LieDerivation k L L)
  have hDc_center : ∀ x : L, ((D : L →ₗ[k] L) ^ c) x ∈ LieAlgebra.center k L := by
    intro x
    have h0 : LieDerivation.ad k L (((D : L →ₗ[k] L) ^ c) x) = 0 := by
      rw [← ad_der_pow_ad]
      exact hc D (LieDerivation.ad k L x)
    rw [← LieDerivation.ad_ker_eq_center]
    exact h0
  have hDc_ker : ∀ x : L, φ (((D : L →ₗ[k] L) ^ c) x) = 0 := by
    intro x
    exact hφ_ker (center_le_lcs_one hnab (hDc_center x))
  let L_D : Module.End k (Module.End k L) := LinearMap.mulLeft k (D : L →ₗ[k] L)
  let R_D : Module.End k (Module.End k L) := LinearMap.mulRight k (D : L →ₗ[k] L)
  let U : Module.End k (Module.End k L) := L_D - R_D
  have hcomm_LR : Commute L_D R_D := by
    ext f x
    simp [L_D, R_D, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.mul_apply]
  have hcomm_UR : Commute U R_D := hcomm_LR.sub_left (Commute.refl R_D)
  have hD_pow_center : ∀ z ∈ LieAlgebra.center k L, ((D : L →ₗ[k] L) ^ (2 * c)) z = 0 := by
    intro z hz
    let δ : LieDerivation k L L := centralDerivation φ hφ_ker z hz
    have hU : (U ^ c) (δ : L →ₗ[k] L) = 0 := by
      rw [sub_pow_der_coe, hc D δ]
      rfl
    have hR : (R_D ^ c) (δ : L →ₗ[k] L) = 0 := by
      rw [mulRight_pow_apply]
      ext x
      change φ (((D : L →ₗ[k] L) ^ c) x) • z = 0
      rw [hDc_ker x, zero_smul]
    have hL2c : (L_D ^ (2 * c)) (δ : L →ₗ[k] L) = 0 := by
      have hEq : L_D = U + R_D := by simp [U]
      rw [hEq, hcomm_UR.add_pow (2 * c)]
      simp only [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Nat.cast_comm, Module.End.mul_apply]
      have hterm : (U ^ i * R_D ^ (2 * c - i)) (δ : L →ₗ[k] L) = 0 := by
        have hle : c ≤ i ∨ c ≤ 2 * c - i := by omega
        rcases hle with h1 | h2
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
          have hU' : (U ^ (c + m)) (δ : L →ₗ[k] L) = 0 := by
            rw [add_comm, pow_add, Module.End.mul_apply, hU, map_zero]
          rw [(hcomm_UR.pow_pow (c + m) (2 * c - (c + m))).eq, Module.End.mul_apply, hU', map_zero]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
          have hR' : (R_D ^ (2 * c - i)) (δ : L →ₗ[k] L) = 0 := by
            rw [hm, add_comm, pow_add, Module.End.mul_apply, hR, map_zero]
          rw [Module.End.mul_apply, hR', map_zero]
      rw [hterm, map_zero]
    rw [mulLeft_pow_apply] at hL2c
    have hw0 := LinearMap.congr_fun hL2c w
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at hw0
    change ((D : L →ₗ[k] L) ^ (2 * c)) (φ w • z) = 0 at hw0
    rw [map_smul] at hw0
    rcases smul_eq_zero.mp hw0 with h | h
    · exact absurd h hw
    · exact h
  refine ⟨2 * c + c, ?_⟩
  ext x
  rw [pow_add, Module.End.mul_apply, LinearMap.zero_apply]
  exact hD_pow_center _ (hDc_center x)
