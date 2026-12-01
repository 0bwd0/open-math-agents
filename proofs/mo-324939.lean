import OMAStatements.S_mo_324939
import Mathlib

open OMA.S_mo_324939

private lemma extend_inj_linearMap_to_equiv {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (W : Submodule k V) (f : W →ₗ[k] V)
    (hf : Function.Injective f) :
    ∃ e : V ≃ₗ[k] V, ∀ w : W, e w = f w := by
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl W
  obtain ⟨U', hU⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e1 : W ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hf
  have h1 : Module.finrank k W + Module.finrank k W' = Module.finrank k V :=
    Submodule.finrank_add_eq_of_isCompl hW
  have h2 : Module.finrank k (LinearMap.range f) + Module.finrank k U' = Module.finrank k V :=
    Submodule.finrank_add_eq_of_isCompl hU
  have h3 : Module.finrank k W = Module.finrank k (LinearMap.range f) := e1.finrank_eq
  have h4 : Module.finrank k W' = Module.finrank k U' := by omega
  let e2 : W' ≃ₗ[k] U' := LinearEquiv.ofFinrankEq W' U' h4
  let e : V ≃ₗ[k] V :=
    (Submodule.prodEquivOfIsCompl W W' hW).symm.trans
      ((e1.prodCongr e2).trans (Submodule.prodEquivOfIsCompl (LinearMap.range f) U' hU))
  refine ⟨e, fun w => ?_⟩
  change Submodule.prodEquivOfIsCompl (LinearMap.range f) U' hU
      ((e1.prodCongr e2) ((Submodule.prodEquivOfIsCompl W W' hW).symm w)) = f w
  have hsw : (Submodule.prodEquivOfIsCompl W W' hW).symm w = (w, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left W W' hW w
  rw [hsw]
  simp [e1, Submodule.coe_prodEquivOfIsCompl']

private lemma finite_ball_toWord (D : ℕ) :
    Set.Finite {g : FreeGroup (Fin 2) | g.toWord.length ≤ D} := by
  have hL : Set.Finite {L : List (Fin 2 × Bool) | L.length ≤ D} := by
    have hsub : {L : List (Fin 2 × Bool) | L.length ≤ D} ⊆
        ⋃ n ∈ Finset.range (D + 1), Set.range (List.ofFn : (Fin n → Fin 2 × Bool) → _) := by
      intro L hL
      rw [Set.mem_iUnion₂]
      refine ⟨L.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hL), ?_⟩
      exact ⟨fun i => L.get i, List.ofFn_get L⟩
    refine Set.Finite.subset ?_ hsub
    exact (Finset.finite_toSet (Finset.range (D + 1))).biUnion fun n _ => Set.finite_range _
  exact hL.preimage FreeGroup.toWord_injective.injOn

private lemma reduced_head_tail {g : FreeGroup (Fin 2)} {i : Fin 2} {b : Bool}
    {rest : List (Fin 2 × Bool)} (hg : g.toWord = (i, b) :: rest) :
    let h := FreeGroup.mk rest
    h.toWord = rest ∧
      (b = true → FreeGroup.of i * h = g) ∧
      (b = false → FreeGroup.of i * g = h) := by
  intro h
  have hred_g : FreeGroup.IsReduced ((i, b) :: rest) := by
    rw [← hg]
    exact FreeGroup.isReduced_toWord
  have hred_rest : FreeGroup.IsReduced rest := by
    cases rest with
    | nil => exact FreeGroup.IsReduced.nil
    | cons hd2 rest2 => exact (FreeGroup.isReduced_cons_cons.mp hred_g).2
  have hh : h.toWord = rest := by
    rw [FreeGroup.toWord_mk, hred_rest.reduce_eq]
  refine ⟨hh, ?_, ?_⟩
  · intro hb
    subst hb
    have h1 : FreeGroup.mk ((i, true) :: rest) = g := by
      rw [← hg, FreeGroup.mk_toWord]
    rw [← h1]
    change FreeGroup.mk [(i, true)] * FreeGroup.mk rest = FreeGroup.mk ([(i, true)] ++ rest)
    rfl
  · intro hb
    subst hb
    have h1 : FreeGroup.mk ((i, false) :: rest) = g := by
      rw [← hg, FreeGroup.mk_toWord]
    have h2 : FreeGroup.mk [(i, false)] * h = g := by
      rw [← h1]
      change FreeGroup.mk [(i, false)] * FreeGroup.mk rest = FreeGroup.mk ([(i, false)] ++ rest)
      rfl
    have h3 : FreeGroup.of i * FreeGroup.mk [(i, false)] = 1 :=
      mul_inv_cancel (FreeGroup.of i)
    calc
      FreeGroup.of i * g = FreeGroup.of i * (FreeGroup.mk [(i, false)] * h) := by rw [h2]
      _ = (FreeGroup.of i * FreeGroup.mk [(i, false)]) * h := by rw [mul_assoc]
      _ = h := by rw [h3, one_mul]

private lemma not_faithful_of_finite_k {k M : Type*} [Field k] [AddCommGroup M]
    [Module (MonoidAlgebra k (FreeGroup (Fin 2))) M]
    (hfin : @Module.Finite k M _ _ (Module.compHom M (algebraMap k (MonoidAlgebra k (FreeGroup (Fin 2)))))) :
    ¬ FaithfulSMul (MonoidAlgebra k (FreeGroup (Fin 2))) M := by
  letI : Module k M := Module.compHom M (algebraMap k (MonoidAlgebra k (FreeGroup (Fin 2))))
  haveI : Module.Finite k M := hfin
  have : IsScalarTower k (MonoidAlgebra k (FreeGroup (Fin 2))) M := by
    refine ⟨fun c r m => ?_⟩
    rw [Algebra.smul_def, mul_smul]
    rfl
  intro hfaith
  let φ : MonoidAlgebra k (FreeGroup (Fin 2)) →ₗ[k] (M →ₗ[k] M) :=
    { toFun := fun r =>
        { toFun := fun m => r • m
          map_add' := fun m₁ m₂ => smul_add r m₁ m₂
          map_smul' := fun c m => by
            simp only [RingHom.id_apply]
            change r • (algebraMap k (MonoidAlgebra k (FreeGroup (Fin 2))) c • m) =
              algebraMap k (MonoidAlgebra k (FreeGroup (Fin 2))) c • (r • m)
            rw [smul_smul, smul_smul, Algebra.commutes] }
      map_add' := fun r₁ r₂ => by
        ext m
        exact add_smul r₁ r₂ m
      map_smul' := fun c r => by
        ext m
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        exact smul_assoc c r m }
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ h
    apply hfaith.eq_of_smul_eq_smul
    intro m
    exact LinearMap.congr_fun h m
  haveI : Module.Finite k (MonoidAlgebra k (FreeGroup (Fin 2))) :=
    Module.Finite.of_injective φ hφ_inj
  let f : ℕ → FreeGroup (Fin 2) := fun n => FreeGroup.of 0 ^ n
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ h
    have hw := congrArg (fun g => g.toWord.length) h
    simp only [f, FreeGroup.toWord_of_pow, List.length_replicate] at hw
    exact hw
  have hli_finsupp : LinearIndependent k (fun n : ℕ => Finsupp.single (f n) (1 : k)) :=
    (Finsupp.linearIndependent_single_one (R := k) (ι := FreeGroup (Fin 2))).comp f hf_inj
  have hli : LinearIndependent k (fun n : ℕ => MonoidAlgebra.single (f n) (1 : k)) := by
    have hcomp : (fun n : ℕ => Finsupp.single (f n) (1 : k)) =
        (MonoidAlgebra.coeffLinearEquiv k) ∘ (fun n : ℕ => MonoidAlgebra.single (f n) (1 : k)) := by
      ext n g
      simp [MonoidAlgebra.coeffLinearEquiv]
    rw [hcomp] at hli_finsupp
    exact LinearIndependent.of_comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap hli_finsupp
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

theorem OMA.solution : type_of% @OMA.S_mo_324939.main := by
  intro k _ M _ _ _ _
  let R := MonoidAlgebra k (FreeGroup (Fin 2))
  letI : Module k M := Module.compHom M (algebraMap k R)
  have : IsScalarTower k R M := by
    refine ⟨fun c r m => ?_⟩
    rw [Algebra.smul_def, mul_smul]
    rfl
  -- Step 1: Pick a nonzero vector v0 in M; by simplicity, r ↦ r • v0 is surjective.
  haveI : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨v0, hv0⟩ := exists_ne (0 : M)
  let π : R →ₗ[R] M :=
    { toFun := fun r => r • v0
      map_add' := fun r₁ r₂ => add_smul r₁ r₂ v0
      map_smul' := fun r₁ r₂ => by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hπ_surj : Function.Surjective π := by
    have hne : LinearMap.range π ≠ ⊥ := by
      intro hbot
      have hv0_mem : v0 ∈ LinearMap.range π := ⟨1, by simp [π]⟩
      rw [hbot, Submodule.mem_bot] at hv0_mem
      exact hv0 hv0_mem
    have htop : LinearMap.range π = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range π)).resolve_left hne
    intro m
    have hm : m ∈ LinearMap.range π := by rw [htop]; trivial
    exact hm
  -- Step 2: By finite presentation of M, ker π is finitely generated as a left R-module.
  have hker_fg : (LinearMap.ker π).FG := Module.FinitePresentation.fg_ker π hπ_surj
  obtain ⟨S, hS⟩ := hker_fg
  -- Step 3: Choose radius D covering the supports of all generators in S.
  let D : ℕ := S.sup (fun a => a.coeff.support.sup (fun g => g.toWord.length))
  let B : Set (FreeGroup (Fin 2)) := {g | g.toWord.length ≤ D}
  have hB_fin : B.Finite := finite_ball_toWord D
  -- Step 4: Define the finite-dimensional k-subspace V0 spanned by {g • v0 | g ∈ B}.
  let actG : FreeGroup (Fin 2) → M → M := fun g m => MonoidAlgebra.single g (1 : k) • m
  have hactG_one : ∀ m : M, actG 1 m = m := by
    intro m
    change MonoidAlgebra.single (1 : FreeGroup (Fin 2)) (1 : k) • m = m
    rw [← MonoidAlgebra.one_def, one_smul]
  have hactG_mul : ∀ g₁ g₂ : FreeGroup (Fin 2), ∀ m : M, actG (g₁ * g₂) m = actG g₁ (actG g₂ m) := by
    intro g₁ g₂ m
    change MonoidAlgebra.single (g₁ * g₂) (1 : k) • m =
      MonoidAlgebra.single g₁ (1 : k) • (MonoidAlgebra.single g₂ (1 : k) • m)
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul]
  let V0 : Submodule k M := Submodule.span k ((fun g => actG g v0) '' B)
  haveI : Module.Finite k V0 := by
    have hfg : V0.FG := ⟨(hB_fin.image (fun g => actG g v0)).toFinset, by simp [V0]⟩
    exact Module.Finite.iff_fg.mpr hfg
  have hv0_V0 : v0 ∈ V0 := by
    have h1B : (1 : FreeGroup (Fin 2)) ∈ B := by simp [B, FreeGroup.toWord_one]
    have hmem : actG 1 v0 ∈ (fun g => actG g v0) '' B := ⟨1, h1B, rfl⟩
    rw [hactG_one] at hmem
    exact Submodule.subset_span hmem
  -- Step 5: For each generator i : Fin 2, extend left multiplication by of i from W_i to an automorphism T_i of V0.
  have hT_exists : ∀ i : Fin 2, ∃ T : V0 ≃ₗ[k] V0,
      ∀ g : FreeGroup (Fin 2), (hg : g ∈ B) → FreeGroup.of i * g ∈ B →
        (T ⟨actG g v0, Submodule.subset_span ⟨g, hg, rfl⟩⟩ : M) = actG (FreeGroup.of i * g) v0 := by
    intro i
    let B_i : Set (FreeGroup (Fin 2)) := {g ∈ B | FreeGroup.of i * g ∈ B}
    let W_i : Submodule k V0 :=
      Submodule.span k (Set.range (fun g : B_i =>
        (⟨actG g.1 v0, Submodule.subset_span ⟨g.1, g.2.1, rfl⟩⟩ : V0)))
    have hxi_mem : ∀ w : W_i, actG (FreeGroup.of i) (w.1 : M) ∈ V0 := by
      intro ⟨w, hw⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨⟨g, hgB, hxgB⟩, rfl⟩
        change actG (FreeGroup.of i) (actG g v0) ∈ V0
        rw [← hactG_mul]
        exact Submodule.subset_span ⟨FreeGroup.of i * g, hxgB, rfl⟩
      · simp only [ZeroMemClass.coe_zero]
        change MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (0 : M) ∈ V0
        rw [smul_zero]
        exact V0.zero_mem
      · intro x y _ _ hx hy
        simp only [Submodule.coe_add]
        change MonoidAlgebra.single (FreeGroup.of i) (1 : k) • ((x : M) + (y : M)) ∈ V0
        rw [smul_add]
        exact V0.add_mem hx hy
      · intro c x _ hx
        simp only [SetLike.val_smul]
        change MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (c • (x : M)) ∈ V0
        have hcomm : MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (c • (x : M)) =
            c • (MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (x : M)) := by
          change MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (algebraMap k R c • (x : M)) =
            algebraMap k R c • (MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (x : M))
          rw [smul_smul, smul_smul, Algebra.commutes]
        rw [hcomm]
        exact V0.smul_mem c hx
    let f_i : W_i →ₗ[k] V0 :=
      { toFun := fun w => ⟨actG (FreeGroup.of i) (w.1 : M), hxi_mem w⟩
        map_add' := fun w₁ w₂ => by
          ext
          exact smul_add _ _ _
        map_smul' := fun c w => by
          ext
          simp only [RingHom.id_apply, SetLike.val_smul]
          change MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (algebraMap k R c • (w.1 : M)) =
            algebraMap k R c • (MonoidAlgebra.single (FreeGroup.of i) (1 : k) • (w.1 : M))
          rw [smul_smul, smul_smul, Algebra.commutes] }
    have hf_i_inj : Function.Injective f_i := by
      intro w₁ w₂ h
      have hM : actG (FreeGroup.of i) (w₁.1 : M) = actG (FreeGroup.of i) (w₂.1 : M) :=
        congrArg Subtype.val h
      have hM' : actG (FreeGroup.of i)⁻¹ (actG (FreeGroup.of i) (w₁.1 : M)) =
          actG (FreeGroup.of i)⁻¹ (actG (FreeGroup.of i) (w₂.1 : M)) := congrArg _ hM
      rw [← hactG_mul, ← hactG_mul, inv_mul_cancel, hactG_one, hactG_one] at hM'
      exact Subtype.ext (Subtype.ext hM')
    obtain ⟨T, hT⟩ := extend_inj_linearMap_to_equiv W_i f_i hf_i_inj
    refine ⟨T, fun g hgB hxgB => ?_⟩
    let v_g : V0 := ⟨actG g v0, Submodule.subset_span ⟨g, hgB, rfl⟩⟩
    have hv_g_mem : v_g ∈ W_i :=
      Submodule.subset_span ⟨⟨g, hgB, hxgB⟩, rfl⟩
    have hTv := congrArg Subtype.val (hT ⟨v_g, hv_g_mem⟩)
    simpa [f_i, v_g, hactG_mul] using hTv
  choose T hT using hT_exists
  -- Step 6: Lift T to a group homomorphism ρ : F_2 →* (V0 ≃ₗ[k] V0) and algebra hom ρ_alg : R →ₐ[k] End_k V0.
  let ρ : FreeGroup (Fin 2) →* (V0 ≃ₗ[k] V0) := FreeGroup.lift T
  let toEnd : (V0 ≃ₗ[k] V0) →* Module.End k V0 :=
    { toFun := fun e => e.toLinearMap
      map_one' := rfl
      map_mul' := fun e₁ e₂ => LinearEquiv.coe_toLinearMap_mul }
  let ρ_alg : R →ₐ[k] Module.End k V0 := MonoidAlgebra.lift k (Module.End k V0) (FreeGroup (Fin 2)) (toEnd.comp ρ)
  -- Step 7: Prove by induction on word length that ρ g v0 = actG g v0 for all g ∈ B.
  have hρ_eq : ∀ n : ℕ, ∀ g : FreeGroup (Fin 2), g.toWord.length = n → g ∈ B →
      (ρ g ⟨v0, hv0_V0⟩ : M) = actG g v0 := by
    intro n
    induction n with
    | zero =>
      intro g hlen _
      have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen)
      subst hg1
      simp [ρ, hactG_one]
    | succ n ih =>
      intro g hlen hgB
      cases hw : g.toWord with
      | nil => simp [hw] at hlen
      | cons hd rest =>
        rcases hd with ⟨i, b⟩
        obtain ⟨hh_word, htrue, hfalse⟩ := reduced_head_tail hw
        set h := FreeGroup.mk rest
        have hh_len : h.toWord.length = n := by
          rw [hh_word]
          rw [hw, List.length_cons] at hlen
          omega
        have hhB : h ∈ B := by
          change h.toWord.length ≤ D
          change g.toWord.length ≤ D at hgB
          omega
        have ih_h : (ρ h ⟨v0, hv0_V0⟩ : M) = actG h v0 := ih h hh_len hhB
        have ih_h_sub : ρ h ⟨v0, hv0_V0⟩ = ⟨actG h v0, Submodule.subset_span ⟨h, hhB, rfl⟩⟩ :=
          Subtype.ext ih_h
        cases b with
        | true =>
          have hmul : FreeGroup.of i * h = g := htrue rfl
          rw [← hmul, map_mul]
          change ((ρ (FreeGroup.of i)) (ρ h ⟨v0, hv0_V0⟩) : M) = actG (FreeGroup.of i * h) v0
          rw [ih_h_sub]
          have hρi : ρ (FreeGroup.of i) = T i := FreeGroup.lift_apply_of
          rw [hρi]
          exact hT i h hhB (by rwa [hmul])
        | false =>
          have hmul : FreeGroup.of i * g = h := hfalse rfl
          have hρi : ρ (FreeGroup.of i) = T i := FreeGroup.lift_apply_of
          have hTg : T i ⟨actG g v0, Submodule.subset_span ⟨g, hgB, rfl⟩⟩ =
              ⟨actG h v0, Submodule.subset_span ⟨h, hhB, rfl⟩⟩ := by
            apply Subtype.ext
            dsimp only
            rw [← hmul]
            exact hT i g hgB (by rwa [hmul])
          have hTg' : (T i).symm ⟨actG h v0, Submodule.subset_span ⟨h, hhB, rfl⟩⟩ =
              ⟨actG g v0, Submodule.subset_span ⟨g, hgB, rfl⟩⟩ := by
            rw [← hTg, LinearEquiv.symm_apply_apply]
          have hg_eq : g = (FreeGroup.of i)⁻¹ * h := by
            rw [← hmul, inv_mul_cancel_left]
          rw [hg_eq, map_mul, map_inv, hρi]
          change ((T i)⁻¹ (ρ h ⟨v0, hv0_V0⟩) : M) = actG ((FreeGroup.of i)⁻¹ * h) v0
          rw [ih_h_sub, ← hg_eq]
          exact congrArg Subtype.val hTg'
  -- Step 8: Show that ρ_alg a v0 = 0 for every generator a ∈ S of ker π.
  have hρ_S : ∀ a ∈ S, ρ_alg a ⟨v0, hv0_V0⟩ = 0 := by
    intro a haS
    have ha_ker : a ∈ LinearMap.ker π := by
      rw [← hS]
      exact Submodule.subset_span haS
    have ha_v0 : a • v0 = 0 := ha_ker
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    have hsum : (ρ_alg a ⟨v0, hv0_V0⟩ : M) = a • v0 := by
      have h1 : ρ_alg a = a.coeff.sum (fun g c => c • (toEnd (ρ g))) :=
        MonoidAlgebra.lift_apply (toEnd.comp ρ) a
      rw [h1]
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
        SetLike.val_smul]
      have h2 : a = a.coeff.sum (fun g c => MonoidAlgebra.single g c) :=
        (MonoidAlgebra.sum_coeff_single a).symm
      conv_rhs => rw [h2]
      simp only [Finsupp.sum]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgB : g ∈ B := by
        change g.toWord.length ≤ D
        exact le_trans (Finset.le_sup (f := fun g => g.toWord.length) hg)
          (Finset.le_sup (f := fun a => a.coeff.support.sup (fun g => g.toWord.length)) haS)
      have hρg : (ρ g ⟨v0, hv0_V0⟩ : M) = actG g v0 := hρ_eq g.toWord.length g rfl hgB
      change a.coeff g • (ρ g ⟨v0, hv0_V0⟩ : M) = MonoidAlgebra.single g (a.coeff g) • v0
      rw [hρg]
      change algebraMap k R (a.coeff g) • (MonoidAlgebra.single g (1 : k) • v0) =
        MonoidAlgebra.single g (a.coeff g) • v0
      rw [smul_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsum, ha_v0]
  -- Step 9: Equip V0 with the R-module structure from ρ_alg and factor r ↦ ρ_alg r v0 through M.
  letI : Module R V0 := Module.compHom V0 ρ_alg.toRingHom
  let ψ : R →ₗ[R] V0 :=
    { toFun := fun r => ρ_alg r ⟨v0, hv0_V0⟩
      map_add' := fun r₁ r₂ => by simp
      map_smul' := fun r₁ r₂ => by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul]
        rfl }
  have hker_le : LinearMap.ker π ≤ LinearMap.ker ψ := by
    rw [← hS, Submodule.span_le]
    intro a haS
    exact hρ_S a haS
  -- Step 10: Construct an R-linear map M → V0 sending v0 to ⟨v0, hv0_V0⟩ ≠ 0; by simplicity it is injective!
  have hlift : ∃ f : M →ₗ[R] V0, ∀ r : R, f (π r) = ψ r := by
    let q : (R ⧸ LinearMap.ker π) →ₗ[R] V0 := Submodule.liftQ (LinearMap.ker π) ψ hker_le
    let e : (R ⧸ LinearMap.ker π) ≃ₗ[R] M := LinearMap.quotKerEquivOfSurjective π hπ_surj
    refine ⟨q.comp e.symm.toLinearMap, fun r => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hre : e.symm (π r) = Submodule.Quotient.mk r := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hre]
    rfl
  obtain ⟨f, hf⟩ := hlift
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f (π 1) = ψ 1 := hf 1
    rw [h0] at h1
    change (0 : V0) = ρ_alg 1 ⟨v0, hv0_V0⟩ at h1
    rw [map_one] at h1
    exact hv0 (congrArg Subtype.val h1.symm)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker f)).resolve_right ?_
    intro htop
    apply hf_ne
    refine LinearMap.ext fun m => ?_
    have hm : m ∈ LinearMap.ker f := by rw [htop]; trivial
    exact hm
  -- Step 11: f is also k-linear and injective, so M is finite-dimensional over k!
  let fk : M →ₗ[k] V0 :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c m => by
        simp only [RingHom.id_apply]
        have h1 : f (algebraMap k R c • m) = algebraMap k R c • f m := f.map_smul (algebraMap k R c) m
        change f (algebraMap k R c • m) = c • f m
        rw [h1]
        change ρ_alg (algebraMap k R c) (f m) = c • f m
        rw [AlgHom.commutes]
        rfl }
  have hfin_M : Module.Finite k M := Module.Finite.of_injective fk hf_inj
  -- Step 12: A finite-dimensional k-module cannot be faithful over k[F_2].
  exact not_faithful_of_finite_k hfin_M
