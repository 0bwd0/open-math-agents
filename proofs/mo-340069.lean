import OMAStatements.S_mo_340069

namespace OMA.P_mo_340069

open Representation SemidirectProduct

section EquivIrred

private def subrepMap {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (U : Subrepresentation ρ) : Subrepresentation σ where
  toSubmodule := U.toSubmodule.map e.toLinearMap
  apply_mem_toSubmodule := by
    rintro g w ⟨v, hv, rfl⟩
    refine ⟨ρ g v, U.apply_mem_toSubmodule g hv, ?_⟩
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun (e.isIntertwining' g) v

private lemma isIrreducible_of_equiv {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (hσ : σ.IsIrreducible) : ρ.IsIrreducible := by
  let iso : Subrepresentation ρ ≃o Subrepresentation σ :=
    { toFun := subrepMap e
      invFun := subrepMap e.symm
      left_inv := fun U => by
        apply Subrepresentation.ext
        ext v
        simp [subrepMap, e.symm_apply_apply]
      right_inv := fun U => by
        apply Subrepresentation.ext
        ext w
        simp [subrepMap, e.apply_symm_apply]
      map_rel_iff' := fun {U₁ U₂} => by
        change U₁.toSubmodule.map e.toLinearMap ≤ U₂.toSubmodule.map e.toLinearMap ↔
          U₁.toSubmodule ≤ U₂.toSubmodule
        constructor
        · intro h v hv
          have hmem : e v ∈ U₂.toSubmodule.map e.toLinearMap := h ⟨v, hv, rfl⟩
          rcases hmem with ⟨v', hv', hv'eq⟩
          exact (e.injective hv'eq) ▸ hv'
        · rintro h w ⟨v, hv, rfl⟩
          exact ⟨v, h hv, rfl⟩ }
  exact (OrderIso.isSimpleOrder_iff iso).mpr hσ

end EquivIrred

section FiniteIndexIso

open Finsupp TensorProduct

private noncomputable def indToCoindAuxPoly {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V) (g : G) :
    V →ₗ[k] (G → V) :=
  LinearMap.pi fun g₁ =>
    if h : (QuotientGroup.rightRel S).r g₁ g then
      ρ ⟨g₁ * g⁻¹, by rcases h with ⟨s, rfl⟩; exact mul_inv_cancel_right s.1 g ▸ s.2⟩
    else 0

private lemma indToCoindAuxPoly_self {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V) (g : G) (v : V) :
    indToCoindAuxPoly ρ g v g = v := by
  rw [indToCoindAuxPoly, LinearMap.pi_apply, dif_pos ((QuotientGroup.rightRel S).refl g)]
  have h1 : (⟨g * g⁻¹, by simp⟩ : S) = 1 := by ext; simp
  rw [h1, map_one, Module.End.one_apply]

private lemma indToCoindAuxPoly_of_not_rel {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V)
    (g g₁ : G) (v : V) (h : ¬ (QuotientGroup.rightRel S).r g₁ g) :
    indToCoindAuxPoly ρ g v g₁ = 0 := by
  simp [indToCoindAuxPoly, dif_neg h]

private lemma indToCoindAuxPoly_mul_snd {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V)
    (g g₁ : G) (v : V) (s : S) :
    indToCoindAuxPoly ρ g v (s * g₁) = ρ s (indToCoindAuxPoly ρ g v g₁) := by
  rcases em ((QuotientGroup.rightRel S).r g₁ g) with ⟨s₁, hs₁⟩ | h
  · have hs₁' : (s₁ : G) * g = g₁ := hs₁
    simp only [indToCoindAuxPoly, LinearMap.pi_apply]
    have hr : (QuotientGroup.rightRel S).r (s * g₁) g := ⟨s * s₁, by
      change (s * s₁ : S).1 * g = s.1 * g₁
      rw [Subgroup.coe_mul, mul_assoc, hs₁']⟩
    rw [dif_pos hr, dif_pos ⟨s₁, hs₁⟩]
    have heq : (⟨(s * g₁) * g⁻¹, by
        rw [mul_assoc, ← hs₁', mul_inv_cancel_right]
        exact (s * s₁).2⟩ : S) = s * ⟨g₁ * g⁻¹, by
        rw [← hs₁', mul_inv_cancel_right]
        exact s₁.2⟩ := by
      ext; simp [mul_assoc]
    rw [heq, map_mul, Module.End.mul_apply]
  · rw [indToCoindAuxPoly_of_not_rel _ _ _ _ h, indToCoindAuxPoly_of_not_rel, map_zero]
    exact mt (fun ⟨s₁, hs₁⟩ => ⟨s⁻¹ * s₁, by
      have hs₁' : (s₁ : G) * g = s.1 * g₁ := hs₁
      change (s⁻¹ * s₁ : S).1 * g = g₁
      rw [Subgroup.coe_mul, mul_assoc, hs₁', Subgroup.coe_inv, inv_mul_cancel_left]⟩) h

private lemma indToCoindAuxPoly_mul_fst {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V)
    (g₁ g₂ : G) (v : V) (s : S) :
    indToCoindAuxPoly ρ (s * g₁) (ρ s v) g₂ = indToCoindAuxPoly ρ g₁ v g₂ := by
  rcases em ((QuotientGroup.rightRel S).r g₂ g₁) with ⟨s₁, hs₁⟩ | h
  · have hs₁' : (s₁ : G) * g₁ = g₂ := hs₁
    simp only [indToCoindAuxPoly, LinearMap.pi_apply]
    have hr : (QuotientGroup.rightRel S).r g₂ (s * g₁) := ⟨s₁ * s⁻¹, by
      change (s₁ * s⁻¹ : S).1 * (s.1 * g₁) = g₂
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, hs₁']⟩
    rw [dif_pos hr, dif_pos ⟨s₁, hs₁⟩]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    ext
    simp [mul_assoc]
  · rw [indToCoindAuxPoly_of_not_rel (h := h), indToCoindAuxPoly_of_not_rel]
    exact mt (fun ⟨s₁, hs₁⟩ => ⟨s₁ * s, by
      have hs₁' : (s₁ : G) * (s.1 * g₁) = g₂ := hs₁
      change (s₁ * s : S).1 * g₁ = g₂
      rw [Subgroup.coe_mul, mul_assoc, hs₁']⟩) h

private lemma indToCoindAuxPoly_mul_right {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V)
    (g₁ g₂ g₃ : G) (v : V) :
    indToCoindAuxPoly ρ g₁ v (g₂ * g₃) = indToCoindAuxPoly ρ (g₁ * g₃⁻¹) v g₂ := by
  rcases em ((QuotientGroup.rightRel S).r (g₂ * g₃) g₁) with ⟨s, hs⟩ | h
  · have hs' : (s : G) * g₁ = g₂ * g₃ := hs
    simp only [indToCoindAuxPoly, LinearMap.pi_apply]
    have hr : (QuotientGroup.rightRel S).r g₂ (g₁ * g₃⁻¹) := ⟨s, by
      change (s : G) * (g₁ * g₃⁻¹) = g₂
      rw [← mul_assoc, hs', mul_inv_cancel_right]⟩
    rw [dif_pos ⟨s, hs⟩, dif_pos hr]
    congr 2
    ext
    simp [mul_assoc]
  · rw [indToCoindAuxPoly_of_not_rel (h := h), indToCoindAuxPoly_of_not_rel]
    exact mt (fun ⟨s, hs⟩ => ⟨s, by
      have hs' : (s : G) * (g₁ * g₃⁻¹) = g₂ := hs
      change (s : G) * g₁ = g₂ * g₃
      rw [← hs', mul_assoc, inv_mul_cancel_right]⟩) h

private lemma coeffLinearEquiv_single_apply {k G : Type*} [CommRing k] (g : G) (c : k) :
    (MonoidAlgebra.coeffLinearEquiv k (.single g c : MonoidAlgebra k G) : G →₀ k) =
      Finsupp.single g c := rfl

private noncomputable def indToCoindPoly {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V) :
    IndV S.subtype ρ →ₗ[k] coindV S.subtype ρ :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.linearCombination k fun g =>
      LinearMap.codRestrict (coindV S.subtype ρ) (indToCoindAuxPoly ρ g) fun v s h₁ => by
        simpa [S.subtype_apply] using indToCoindAuxPoly_mul_snd ρ g h₁ v s) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun s => by
      ext g v g₁
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, MonoidAlgebra.lsingle_apply,
        Representation.tprod_apply, TensorProduct.map_tmul, leftRegular, MonoidHom.comp_apply,
        ofMulAction_single, smul_eq_mul, S.subtype_apply, TensorProduct.lift.tmul,
        LinearEquiv.coe_coe, coeffLinearEquiv_single_apply, Finsupp.linearCombination_single,
        one_smul]
      exact indToCoindAuxPoly_mul_fst ρ g g₁ v s

private lemma indToCoindPoly_mk {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V)
    (g : G) (v : V) (h₁ : G) :
    (indToCoindPoly ρ (Coinvariants.mk
      (Representation.tprod (MonoidHom.comp (leftRegular k G) S.subtype) ρ)
      (MonoidAlgebra.single g 1 ⊗ₜ[k] v))).1 h₁ = indToCoindAuxPoly ρ g v h₁ := by
  change (Finsupp.linearCombination k (fun g =>
      LinearMap.codRestrict (coindV S.subtype ρ) (indToCoindAuxPoly ρ g) fun v s h₁ => by
        simpa [S.subtype_apply] using indToCoindAuxPoly_mul_snd ρ g h₁ v s)
    (MonoidAlgebra.coeffLinearEquiv k (.single g 1 : MonoidAlgebra k G)) v).1 h₁ = _
  rw [coeffLinearEquiv_single_apply, Finsupp.linearCombination_single, one_smul]
  rfl

private noncomputable def coindToIndPoly {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [S.FiniteIndex]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V) :
    coindV S.subtype ρ →ₗ[k] IndV S.subtype ρ :=
  letI : Fintype (G ⧸ S) := Subgroup.fintypeQuotientOfFiniteIndex
  letI : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  { toFun := fun f => ∑ q : Quotient (QuotientGroup.rightRel S),
      Quotient.liftOn q (fun g => IndV.mk S.subtype ρ g (f.1 g)) fun g₁ g₂ ⟨s, hs⟩ => by
        have hrel : s.1 * g₂ = g₁ := hs
        have hmem := f.2 s g₂
        rw [S.subtype_apply, hrel] at hmem
        rw [hmem]
        exact ((Submodule.Quotient.eq _).2 <|
          Coinvariants.mem_ker_of_eq s (.single g₂ 1 ⊗ₜ[k] f.1 g₂) _ <| by
            simp [ofMulAction_single, hrel])
    map_add' := fun f₁ f₂ => by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      induction q using Quotient.inductionOn with | h g =>
      simp [map_add]
    map_smul' := fun r f => by
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      induction q using Quotient.inductionOn with | h g =>
      simp [map_smul] }

private noncomputable def indCoindEquivPoly {k G : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [S.FiniteIndex]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k S V) :
    (ind S.subtype ρ).Equiv (coind S.subtype ρ) := by
  classical
  letI : Fintype (G ⧸ S) := Subgroup.fintypeQuotientOfFiniteIndex
  letI : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  have h1 : indToCoindPoly ρ ∘ₗ coindToIndPoly ρ = LinearMap.id := by
    ext f g
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      coindToIndPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single (⟦g⟧ : Quotient (QuotientGroup.rightRel S))]
    · simp only [Quotient.liftOn_mk, indToCoindPoly_mk, indToCoindAuxPoly_self]
    · intro q _ hq
      induction q using Quotient.inductionOn with | h g₁ =>
      have hnr : ¬ (QuotientGroup.rightRel S).r g g₁ := fun hr => hq (Quotient.sound hr).symm
      simpa [indToCoindPoly_mk] using indToCoindAuxPoly_of_not_rel ρ g₁ g (f.1 g₁) hnr
    · simp
  have h2 : coindToIndPoly ρ ∘ₗ indToCoindPoly ρ = LinearMap.id := by
    ext g v
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      AlgebraTensorModule.curry_apply, TensorProduct.curry_apply, LinearMap.coe_restrictScalars,
      MonoidAlgebra.lsingle_apply, TensorProduct.mk_apply, coindToIndPoly, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟦g⟧ : Quotient (QuotientGroup.rightRel S))]
    · simp only [Quotient.liftOn_mk, indToCoindPoly_mk, indToCoindAuxPoly_self]
    · intro q _ hq
      induction q using Quotient.inductionOn with | h g₁ =>
      have hnr : ¬ (QuotientGroup.rightRel S).r g₁ g := fun hr => hq (Quotient.sound hr)
      simp only [Quotient.liftOn_mk, indToCoindPoly_mk, indToCoindAuxPoly_of_not_rel ρ g g₁ v hnr,
        TensorProduct.tmul_zero, map_zero]
    · simp
  exact IntertwiningMap.ofBijective
    ⟨indToCoindPoly ρ, fun g => by
      ext h v h₁
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, MonoidAlgebra.lsingle_apply,
        TensorProduct.mk_apply]
      change (indToCoindPoly ρ ((ind S.subtype ρ) g (IndV.mk S.subtype ρ h v))).1 h₁ =
        ((coind S.subtype ρ) g (indToCoindPoly ρ (IndV.mk S.subtype ρ h v))).1 h₁
      rw [ind_mk]
      change (indToCoindPoly ρ (IndV.mk S.subtype ρ (h * g⁻¹) v)).1 h₁ =
        (indToCoindPoly ρ (IndV.mk S.subtype ρ h v)).1 (h₁ * g)
      simp only [IndV.mk, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
        indToCoindPoly_mk, indToCoindAuxPoly_mul_right]⟩
    ⟨Function.HasLeftInverse.injective ⟨coindToIndPoly ρ, fun x => congr_fun (congr_arg DFunLike.coe h2) x⟩,
     Function.HasRightInverse.surjective ⟨coindToIndPoly ρ, fun x => congr_fun (congr_arg DFunLike.coe h1) x⟩⟩

end FiniteIndexIso

section Bullet1

private lemma bigStab_finiteIndex {A S : Type*} [CommGroup A] [Group S] [Finite S]
    (φ : S →* MulAut A) (χ : A →* ℂ) :
    (OMA.S_mo_340069.bigStab φ χ).FiniteIndex := by
  let H := OMA.S_mo_340069.bigStab φ χ
  let Sχ := OMA.S_mo_340069.stab φ χ
  haveI : Finite (S ⧸ Sχ) := Quotient.finite _
  let f : (A ⋊[φ] S) ⧸ H → S ⧸ Sχ :=
    Quotient.lift (fun g => (g.right : S ⧸ Sχ)) fun g₁ g₂ hrel => by
      apply Quotient.sound
      change (QuotientGroup.leftRel H).r g₁ g₂ at hrel
      change (QuotientGroup.leftRel Sχ).r g₁.right g₂.right
      rw [QuotientGroup.leftRel_apply] at hrel ⊢
      change (g₁⁻¹ * g₂).right ∈ Sχ at hrel
      simpa only [mul_right, inv_right] using hrel
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h g₁ =>
    induction q₂ using Quotient.inductionOn with | h g₂ =>
    have hrel := Quotient.exact hq
    change (QuotientGroup.leftRel Sχ).r g₁.right g₂.right at hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    apply Quotient.sound
    change (QuotientGroup.leftRel H).r g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    change (g₁⁻¹ * g₂).right ∈ Sχ
    simpa only [mul_right, inv_right] using hrel
  haveI : Finite ((A ⋊[φ] S) ⧸ H) := Finite.of_injective f hf
  exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩

private lemma coind_chiTensor_isIrreducible {A S V : Type*} [CommGroup A] [Group S] [Finite S]
    (φ : S →* MulAut A) (χ : A →* ℂ)
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (OMA.S_mo_340069.stab φ χ) V)
    (hσ : σ.IsIrreducible) :
    (Representation.coind (OMA.S_mo_340069.bigStab φ χ).subtype
      (OMA.S_mo_340069.chiTensor φ χ σ)).IsIrreducible := by
  classical
  let H := OMA.S_mo_340069.bigStab φ χ
  let Sχ := OMA.S_mo_340069.stab φ χ
  let τ := OMA.S_mo_340069.chiTensor φ χ σ
  let ρC := Representation.coind H.subtype τ
  have hv_nt : Nontrivial V := by
    haveI : Nontrivial (Subrepresentation σ) := hσ.toNontrivial
    have hbot_ne : (⊥ : Subrepresentation σ) ≠ ⊤ := bot_ne_top
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have heq : (⊥ : Subrepresentation σ) = ⊤ := by
      apply Subrepresentation.ext
      ext v
      simp [Subsingleton.elim v 0]
    exact hbot_ne heq
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let mk1 : V →ₗ[ℂ] coindV H.subtype τ :=
    { toFun := fun v => ⟨indToCoindAuxPoly τ 1 v, fun h g => by
        simpa using indToCoindAuxPoly_mul_snd τ 1 g v h⟩
      map_add' := fun v₁ v₂ => by ext g; simp
      map_smul' := fun c v => by ext g; simp }
  have hmk1_self : ∀ v : V, (mk1 v).1 1 = v := fun v => indToCoindAuxPoly_self τ 1 v
  have hmk1_off : ∀ v : V, ∀ g : A ⋊[φ] S, g.right ∉ Sχ → (mk1 v).1 g = 0 := by
    intro v g hg
    apply indToCoindAuxPoly_of_not_rel
    rintro ⟨h, hh⟩
    apply hg
    have hh' : h.1 * 1 = g := hh
    have hr := congrArg SemidirectProduct.right hh'
    simp only [mul_right, mul_one] at hr
    rw [← hr]
    exact h.2
  have hcoind_nt : Nontrivial (coindV H.subtype τ) := by
    refine ⟨⟨mk1 v₀, 0, fun h => hv₀ ?_⟩⟩
    have := congrArg (fun f : coindV H.subtype τ => f.1 1) h
    simpa [hmk1_self] using this
  have h_act_inl : ∀ (f : coindV H.subtype τ) (a : A) (t : S),
      (ρC (inl a) f).1 (inr t) = χ (φ t a) • f.1 (inr t) := by
    intro f a t
    change f.1 (inr t * inl a) = _
    have heq : inr t * inl a = (⟨φ t a, 1⟩ : A ⋊[φ] S) * inr t := by
      ext <;> simp
    rw [heq]
    have hmem : (⟨φ t a, 1⟩ : A ⋊[φ] S) ∈ H := fun x => by simp
    have hf := f.2 ⟨⟨φ t a, 1⟩, hmem⟩ (inr t)
    rw [Subgroup.coe_subtype] at hf
    rw [hf]
    change χ (φ t a) • σ ⟨1, hmem⟩ (f.1 (inr t)) = χ (φ t a) • f.1 (inr t)
    have h1 : (⟨1, hmem⟩ : Sχ) = 1 := rfl
    rw [h1, map_one, Module.End.one_apply]
  have h_act_inr : ∀ (f : coindV H.subtype τ) (s t : S),
      (ρC (inr s) f).1 (inr t) = f.1 (inr (t * s)) := by
    intro f s t
    change f.1 (inr t * inr s) = f.1 (inr (t * s))
    rw [map_mul]
  have h_eq_of_inr_zero : ∀ f : coindV H.subtype τ, (∀ t : S, f.1 (inr t) = 0) → f = 0 := by
    intro f hf
    ext g
    have hg : g = (⟨g.left, 1⟩ : A ⋊[φ] S) * inr g.right := by ext <;> simp
    have hmem : (⟨g.left, 1⟩ : A ⋊[φ] S) ∈ H := fun x => by simp
    rw [hg]
    have h2 := f.2 ⟨⟨g.left, 1⟩, hmem⟩ (inr g.right)
    simp only [Subgroup.coe_subtype, mem_coindV] at *
    rw [h2, hf g.right, map_zero]
    rfl
  have hbot_ne_top : (⊥ : Subrepresentation ρC) ≠ ⊤ := by
    intro heq
    have hm : mk1 v₀ ∈ (⊥ : Subrepresentation ρC) := by rw [heq]; trivial
    have hz : (mk1 v₀).1 1 = 0 := by
      have : mk1 v₀ = 0 := hm
      simp [this]
    exact hv₀ (hmk1_self v₀ ▸ hz)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩, eq_bot_or_eq_top := fun U => ?_ }
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    have hne : ∃ f ∈ U, f ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      apply hU
      apply Subrepresentation.ext
      ext f
      change f ∈ U.toSubmodule ↔ f ∈ (⊥ : Submodule ℂ (coindV H.subtype τ))
      rw [Submodule.mem_bot]
      exact ⟨fun hf => hnone f hf, fun hf => hf ▸ U.toSubmodule.zero_mem⟩
    let Q := Quotient (QuotientGroup.rightRel Sχ)
    letI : Fintype (S ⧸ Sχ) := Subgroup.fintypeQuotientOfFiniteIndex
    letI : Fintype Q := QuotientGroup.fintypeQuotientRightRel
    let csupp : coindV H.subtype τ → Finset Q := fun f =>
      Finset.univ.filter fun q => f.1 (inr q.out) ≠ 0
    have hcsupp_ne : ∀ f : coindV H.subtype τ, f ≠ 0 → (csupp f).Nonempty := by
      intro f hf
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      apply hf
      apply h_eq_of_inr_zero
      intro t
      have hq : (⟦t⟧ : Q) ∉ csupp f := by rw [hem]; simp
      simp only [csupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
      have hrel := Quotient.out_eq (⟦t⟧ : Q)
      rcases Quotient.exact hrel with ⟨s, hs⟩
      have hst : (s.1 * t : S) = (⟦t⟧ : Q).out := hs
      have hs_mem : inr s.1 ∈ H := s.2
      have hf2 := f.2 ⟨inr s.1, hs_mem⟩ (inr t)
      have hinr : (inr s.1 : A ⋊[φ] S) * inr t = inr (⟦t⟧ : Q).out := by
        rw [← map_mul, hst]
      rw [Subgroup.coe_subtype, hinr] at hf2
      rw [hq] at hf2
      have hback : τ ⟨inr s.1, hs_mem⟩⁻¹ (τ ⟨inr s.1, hs_mem⟩ (f.1 (inr t))) = f.1 (inr t) := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [← hback, ← hf2, map_zero]
    let P : ℕ → Prop := fun m => ∃ f ∈ U, f ≠ 0 ∧ (csupp f).card = m
    have hex : ∃ m, P m := by
      obtain ⟨f, hfU, hf0⟩ := hne
      exact ⟨(csupp f).card, f, hfU, hf0, rfl⟩
    let m₀ := Nat.find hex
    obtain ⟨f, hfU, hf0, hm₀⟩ := Nat.find_spec hex
    have hcard1 : (csupp f).card = 1 := by
      have hm_pos : 0 < (csupp f).card := (hcsupp_ne f hf0).card_pos
      by_contra hne1
      have hgt1 : 1 < (csupp f).card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hgt1
      have hnotrel : ¬ (QuotientGroup.rightRel Sχ).r q₁.out q₂.out := by
        intro hr
        apply hq12
        have := Quotient.sound hr
        simpa [Quotient.out_eq] using this
      have hnotmem : q₁.out * q₂.out⁻¹ ∉ Sχ := by
        intro hm
        apply hnotrel
        refine ⟨⟨q₁.out * q₂.out⁻¹, hm⟩, ?_⟩
        change (q₁.out * q₂.out⁻¹) * q₂.out = q₁.out
        simp
      change ¬ ∀ a : A, χ (φ (q₁.out * q₂.out⁻¹) a) = χ a at hnotmem
      push_neg at hnotmem
      obtain ⟨a, ha⟩ := hnotmem
      let a' : A := φ q₂.out⁻¹ a
      have ha' : χ (φ q₁.out a') ≠ χ (φ q₂.out a') := by
        have h1 : φ q₁.out a' = φ (q₁.out * q₂.out⁻¹) a := by
          simp [a', map_mul, MulAut.mul_apply]
        have h2 : φ q₂.out a' = a := by
          simp only [a']
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        rw [h1, h2]
        exact ha
      let f' : coindV H.subtype τ := ρC (inl a') f - χ (φ q₁.out a') • f
      have hf'U : f' ∈ U := U.toSubmodule.sub_mem (U.apply_mem_toSubmodule _ hfU) (U.toSubmodule.smul_mem _ hfU)
      have hf'2 : f'.1 (inr q₂.out) ≠ 0 := by
        simp only [f', AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
          h_act_inl, ← sub_smul]
        have hq2' : f.1 (inr q₂.out) ≠ 0 := by
          simpa [csupp] using hq₂
        exact smul_ne_zero (sub_ne_zero.mpr ha'.symm) hq2'
      have hf'0 : f' ≠ 0 := fun h0 => hf'2 (by simp [h0])
      have hsub : csupp f' ⊂ csupp f := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨q₁, hq₁, ?_⟩
          simp [csupp, f', h_act_inl]
        · intro q hq
          simp only [csupp, Finset.mem_filter, Finset.mem_univ, true_and, f',
            AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
            h_act_inl, ← sub_smul] at hq ⊢
          intro hz
          apply hq
          simp [hz]
      have hlt_card : (csupp f').card < m₀ := by
        change (csupp f').card < Nat.find hex
        rw [← hm₀]
        exact Finset.card_lt_card hsub
      exact Nat.find_min hex hlt_card ⟨f', hf'U, hf'0, rfl⟩
    obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hcard1
    have hq₀_mem : q₀ ∈ csupp f := by rw [hq₀]; simp
    have hft0 : f.1 (inr q₀.out) ≠ 0 := by simpa [csupp] using hq₀_mem
    let f₀ : coindV H.subtype τ := ρC (inr q₀.out) f
    have hf₀U : f₀ ∈ U := U.apply_mem_toSubmodule _ hfU
    have hf₀1 : f₀.1 1 ≠ 0 := by
      have h1 : (1 : A ⋊[φ] S) = inr 1 := map_one inr |>.symm
      rw [h1, show f₀ = ρC (inr q₀.out) f from rfl, h_act_inr, one_mul]
      exact hft0
    have hf₀_off : ∀ t : S, t ∉ Sχ → f₀.1 (inr t) = 0 := by
      intro t ht
      rw [show f₀ = ρC (inr q₀.out) f from rfl, h_act_inr]
      have hq_ne : (⟦t * q₀.out⟧ : Q) ≠ q₀ := by
        intro heq
        apply ht
        have heq' : (⟦t * q₀.out⟧ : Q) = ⟦q₀.out⟧ := by simpa [Quotient.out_eq] using heq
        rcases Quotient.exact heq' with ⟨s, hs⟩
        have hs' : s.1 * q₀.out = t * q₀.out := hs
        have hts : t = s.1 := mul_right_cancel hs'.symm
        rw [hts]
        exact s.2
      have hnotin : (⟦t * q₀.out⟧ : Q) ∉ csupp f := by rw [hq₀]; simp [hq_ne]
      simp only [csupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotin
      rcases Quotient.exact (Quotient.out_eq (⟦t * q₀.out⟧ : Q)) with ⟨s, hs⟩
      have hst : s.1 * (t * q₀.out) = (⟦t * q₀.out⟧ : Q).out := hs
      have hf2 := f.2 ⟨inr s.1, s.2⟩ (inr (t * q₀.out))
      have hinr : (inr s.1 : A ⋊[φ] S) * inr (t * q₀.out) = inr (⟦t * q₀.out⟧ : Q).out := by
        rw [← map_mul, hst]
      rw [Subgroup.coe_subtype, hinr] at hf2
      rw [hnotin] at hf2
      have hback : τ ⟨inr s.1, s.2⟩⁻¹ (τ ⟨inr s.1, s.2⟩ (f.1 (inr (t * q₀.out)))) = f.1 (inr (t * q₀.out)) := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [← hback, ← hf2, map_zero]
    let U_V : Subrepresentation σ :=
      { toSubmodule :=
          { carrier := {v : V | ∃ g ∈ U, g.1 1 = v ∧ ∀ t : S, t ∉ Sχ → g.1 (inr t) = 0}
            add_mem' := by
              rintro v₁ v₂ ⟨g₁, hg₁U, hg₁1, hg₁off⟩ ⟨g₂, hg₂U, hg₂1, hg₂off⟩
              exact ⟨g₁ + g₂, U.toSubmodule.add_mem hg₁U hg₂U, by simp [hg₁1, hg₂1],
                fun t ht => by simp [hg₁off t ht, hg₂off t ht]⟩
            zero_mem' := ⟨0, U.toSubmodule.zero_mem, rfl, fun _ _ => rfl⟩
            smul_mem' := by
              rintro c v ⟨g, hgU, hg1, hgoff⟩
              exact ⟨c • g, U.toSubmodule.smul_mem c hgU, by simp [hg1],
                fun t ht => by simp [hgoff t ht]⟩ }
        apply_mem_toSubmodule := by
          rintro s v ⟨g, hgU, hg1, hgoff⟩
          refine ⟨ρC (inr s.1) g, U.apply_mem_toSubmodule _ hgU, ?_, ?_⟩
          · have h1 : (1 : A ⋊[φ] S) = inr 1 := (map_one inr).symm
            rw [h1, h_act_inr, one_mul]
            have hg2 := g.2 ⟨inr s.1, s.2⟩ 1
            simpa [H, τ, OMA.S_mo_340069.chiTensor, hg1] using hg2
          · intro t ht
            rw [h_act_inr]
            apply hgoff
            intro hts
            apply ht
            have heq : t = (t * s.1) * s.1⁻¹ := by simp
            rw [heq]
            exact Sχ.mul_mem hts (Sχ.inv_mem s.2) }
    have hUV_ne : U_V ≠ ⊥ := by
      intro hbot
      have hv0 : f₀.1 1 ∈ U_V := ⟨f₀, hf₀U, rfl, hf₀_off⟩
      rw [hbot] at hv0
      exact hf₀1 hv0
    have hUV_top : U_V = ⊤ := (hσ.eq_bot_or_eq_top U_V).resolve_left hUV_ne
    have hmk1_mem : ∀ v : V, mk1 v ∈ U := by
      intro v
      have hv : v ∈ U_V := by rw [hUV_top]; trivial
      rcases hv with ⟨g, hgU, hg1, hgoff⟩
      have hgeq : g = mk1 v := by
        rw [← sub_eq_zero]
        apply h_eq_of_inr_zero
        intro t
        simp only [AddSubgroupClass.coe_sub, Pi.sub_apply]
        by_cases ht : t ∈ Sχ
        · have hg2 := g.2 ⟨inr t, ht⟩ 1
          have hm2 := (mk1 v).2 ⟨inr t, ht⟩ 1
          simp only [Subgroup.coe_subtype, mul_one] at hg2 hm2
          rw [hg2, hm2, hg1, hmk1_self, sub_self]
        · have hmk_off : (mk1 v).1 (inr t) = 0 := hmk1_off v (inr t) (by simpa using ht)
          rw [hgoff t ht, hmk_off, sub_zero]
      rwa [← hgeq]
    apply Subrepresentation.ext
    ext h
    change h ∈ U.toSubmodule ↔ h ∈ (⊤ : Submodule ℂ (coindV H.subtype τ))
    simp only [Submodule.mem_top, iff_true]
    have hsum_eq : h = ∑ q : Q, ρC (inr q.out⁻¹) (mk1 (h.1 (inr q.out))) := by
      rw [← sub_eq_zero]
      apply h_eq_of_inr_zero
      intro t
      have h_sub : (h - ∑ q : Q, ρC (inr q.out⁻¹) (mk1 (h.1 (inr q.out)))).1 (inr t) = 0 := by
        simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, Pi.sub_apply,
          Finset.sum_apply, h_act_inr]
        rw [Finset.sum_eq_single (⟦t⟧ : Q)]
        · rcases Quotient.exact (Quotient.out_eq (⟦t⟧ : Q)) with ⟨s, hs⟩
          have hts : t * (⟦t⟧ : Q).out⁻¹ = s.1⁻¹ := by
            have : s.1 * t = (⟦t⟧ : Q).out := hs
            rw [← this, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
          have hmem : inr (t * (⟦t⟧ : Q).out⁻¹) ∈ H := by
            rw [hts]
            exact Sχ.inv_mem s.2
          have hm2 := (mk1 (h.1 (inr (⟦t⟧ : Q).out))).2 ⟨inr (t * (⟦t⟧ : Q).out⁻¹), hmem⟩ 1
          simp only [Subgroup.coe_subtype, mul_one, hmk1_self] at hm2
          rw [hm2]
          have hrel_eq : (inr (t * (⟦t⟧ : Q).out⁻¹) : A ⋊[φ] S) * inr (⟦t⟧ : Q).out = inr t := by
            rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
          have hh2 := h.2 ⟨inr (t * (⟦t⟧ : Q).out⁻¹), hmem⟩ (inr (⟦t⟧ : Q).out)
          rw [Subgroup.coe_subtype, hrel_eq] at hh2
          rw [hh2, sub_self]
        · intro q _ hq
          apply hmk1_off
          intro hm
          apply hq
          rw [← Quotient.out_eq q]
          apply Eq.symm
          apply Quotient.sound
          refine ⟨⟨t * q.out⁻¹, hm⟩, ?_⟩
          change (t * q.out⁻¹ : S) * q.out = t
          simp [mul_assoc]
        · simp
      rw [← h_sub]
    rw [hsum_eq]
    exact U.toSubmodule.sum_mem fun q _ => U.apply_mem_toSubmodule _ (hmk1_mem _)

end Bullet1

section Bullet2

private lemma exists_char_eigenvector {A S W : Type*} [CommGroup A] [Group S]
    (φ : S →* MulAut A) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (A ⋊[φ] S) W) (hρ : ρ.IsIrreducible) :
    ∃ (χ : A →* ℂ) (w₀ : W), w₀ ≠ 0 ∧ ∀ a : A, ρ (inl a) w₀ = χ a • w₀ := by
  classical
  have hW_nt : Nontrivial W := by
    haveI : Nontrivial (Subrepresentation ρ) := hρ.toNontrivial
    have hbot_lt : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have heq : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.ext; ext w; simp [Subsingleton.elim w 0]
    exact hbot_lt heq
  let IsAInv : Submodule ℂ W → Prop := fun M => M ≠ ⊥ ∧ ∀ a : A, ∀ m ∈ M, ρ (inl a) m ∈ M
  let P : ℕ → Prop := fun d => ∃ M : Submodule ℂ W, IsAInv M ∧ Module.finrank ℂ M = d
  have hex : ∃ d, P d := ⟨Module.finrank ℂ W, ⊤, ⟨top_ne_bot, fun _ _ _ => trivial⟩, finrank_top _ _⟩
  let d₀ := Nat.find hex
  obtain ⟨M, ⟨hM_ne, hM_inv⟩, hM_rank⟩ := Nat.find_spec hex
  have hM_eig : ∀ a : A, ∃ μ : ℂ, ∀ m ∈ M, ρ (inl a) m = μ • m := by
    intro a
    let Ta : Module.End ℂ M := (ρ (inl a)).restrict (fun m hm => hM_inv a m hm)
    have hM_nt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Ta
    let E : Submodule ℂ M := Ta.eigenspace μ
    have hE_ne : E ≠ ⊥ := hμ
    let E_W : Submodule ℂ W := E.map M.subtype
    have hEW_ne : E_W ≠ ⊥ := by
      intro h0
      apply hE_ne
      rw [Submodule.eq_bot_iff]
      intro m hm
      have hmem : (m : W) ∈ E_W := ⟨m, hm, rfl⟩
      rw [h0] at hmem
      exact Subtype.ext hmem
    have hEW_inv : ∀ b : A, ∀ w ∈ E_W, ρ (inl b) w ∈ E_W := by
      rintro b w ⟨m, hm, rfl⟩
      refine ⟨⟨ρ (inl b) m.1, hM_inv b m.1 m.2⟩, ?_, rfl⟩
      dsimp only [E] at hm ⊢
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hm
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change ρ (inl a) (ρ (inl b) m.1) = μ • ρ (inl b) m.1
      have hab : (inl a : A ⋊[φ] S) * inl b = inl b * inl a := by ext <;> simp [mul_comm]
      rw [← Module.End.mul_apply, ← map_mul, hab, map_mul, Module.End.mul_apply]
      have hm' := congrArg Subtype.val hm
      change ρ (inl a) m.1 = μ • m.1 at hm'
      rw [hm', map_smul]
    have hEW_le : E_W ≤ M := Submodule.map_subtype_le M E
    have hEW_rank_le : Module.finrank ℂ E_W ≤ Module.finrank ℂ M :=
      Submodule.finrank_mono hEW_le
    have hEW_rank_ge : Module.finrank ℂ M ≤ Module.finrank ℂ E_W :=
      hM_rank ▸ Nat.find_min' hex ⟨E_W, ⟨hEW_ne, hEW_inv⟩, rfl⟩
    have hEW_eq : E_W = M := Submodule.eq_of_le_of_finrank_eq hEW_le (le_antisymm hEW_rank_le hEW_rank_ge)
    refine ⟨μ, fun m hm => ?_⟩
    have hmEW : m ∈ E_W := by rw [hEW_eq]; exact hm
    rcases hmEW with ⟨m', hm', rfl⟩
    dsimp only [E] at hm'
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hm'
    exact congrArg Subtype.val hm'
  have hM_nt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
  obtain ⟨⟨w₀, hw₀M⟩, hw₀_ne⟩ := exists_ne (0 : M)
  have hw₀ : w₀ ≠ 0 := fun h => hw₀_ne (Subtype.ext h)
  let χfun : A → ℂ := fun a => Classical.choose (hM_eig a)
  have hχfun : ∀ a : A, ∀ m ∈ M, ρ (inl a) m = χfun a • m := fun a => Classical.choose_spec (hM_eig a)
  let χ : A →* ℂ :=
    { toFun := χfun
      map_one' := by
        have h1 := hχfun 1 w₀ hw₀M
        rw [map_one, map_one, Module.End.one_apply] at h1
        exact smul_left_injective ℂ hw₀ (h1.symm.trans (one_smul ℂ w₀).symm)
      map_mul' := fun a b => by
        have hab := hχfun (a * b) w₀ hw₀M
        have ha := hχfun a (ρ (inl b) w₀) (hM_inv b w₀ hw₀M)
        have hb := hχfun b w₀ hw₀M
        rw [map_mul, map_mul, Module.End.mul_apply, ha, hb, smul_smul] at hab
        exact (smul_left_injective ℂ hw₀ hab).symm }
  exact ⟨χ, w₀, hw₀, fun a => hχfun a w₀ hw₀M⟩

private lemma char_sum_disjoint {A W : Type*} [CommGroup A]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ A W)
    (χ : A →* ℂ) (w : W) (hw : ∀ a : A, π a w = χ a • w) :
    ∀ (s : Finset (A →* ℂ)) (f : (A →* ℂ) → W),
      χ ∉ s →
      (∀ ψ ∈ s, ∀ a : A, π a (f ψ) = ψ a • f ψ) →
      w = ∑ ψ ∈ s, f ψ → w = 0 := by
  classical
  intro s
  induction s using Finset.induction_on generalizing w with
  | empty =>
    intro f _ _ heq
    simpa using heq
  | @insert ψ₀ s hψ₀ ih =>
    intro f hχ hfs heq
    have hne : χ ≠ ψ₀ := fun h => hχ (h ▸ Finset.mem_insert_self _ _)
    have hdiff : ∃ a : A, χ a ≠ ψ₀ a := by
      by_contra hall
      push_neg at hall
      exact hne (MonoidHom.ext hall)
    obtain ⟨a, ha⟩ := hdiff
    have hw' : ∀ b : A, π b ((χ a - ψ₀ a) • w) = χ b • ((χ a - ψ₀ a) • w) := by
      intro b
      rw [map_smul, hw b, smul_comm]
    have hsum' : (χ a - ψ₀ a) • w = ∑ ψ ∈ s, (ψ a - ψ₀ a) • f ψ := by
      have h1 : π a w - ψ₀ a • w = (χ a - ψ₀ a) • w := by rw [hw a, sub_smul]
      rw [← h1, heq, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_insert hψ₀]
      have h0 : π a (f ψ₀) - ψ₀ a • f ψ₀ = 0 := by
        rw [hfs ψ₀ (Finset.mem_insert_self _ _) a, sub_self]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun ψ hψ => ?_
      rw [hfs ψ (Finset.mem_insert_of_mem hψ) a, sub_smul]
    have hres := ih ((χ a - ψ₀ a) • w) hw' (fun ψ => (ψ a - ψ₀ a) • f ψ)
      (fun h => hχ (Finset.mem_insert_of_mem h))
      (fun ψ hψ b => by
        rw [map_smul, hfs ψ (Finset.mem_insert_of_mem hψ) b, smul_comm])
      hsum'
    exact (smul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr ha)

end Bullet2

end OMA.P_mo_340069

open Representation SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_340069.main := by
  classical
  intro A S _ _ _ φ
  letI : Fintype S := Fintype.ofFinite S
  constructor
  · intro χ V _ _ σ hσ
    haveI := OMA.P_mo_340069.bigStab_finiteIndex φ χ
    have hcoind := OMA.P_mo_340069.coind_chiTensor_isIrreducible φ χ σ hσ
    let e := OMA.P_mo_340069.indCoindEquivPoly (OMA.S_mo_340069.chiTensor φ χ σ)
    exact OMA.P_mo_340069.isIrreducible_of_equiv e hcoind
  · intro W _ _ _ ρ hρ
    obtain ⟨χ, w₀, hw₀_ne, hw₀⟩ := OMA.P_mo_340069.exists_char_eigenvector φ ρ hρ
    let Wχ : Submodule ℂ W :=
      { carrier := {w : W | ∀ a : A, ρ (inl a) w = χ a • w}
        add_mem' := fun {u v} hu hv a => by simp [hu a, hv a, smul_add]
        zero_mem' := fun a => by simp
        smul_mem' := fun c {u} hu a => by rw [map_smul, hu a, smul_comm] }
    let V : Type _ := Wχ
    let Sχ := OMA.S_mo_340069.stab φ χ
    let σ : Representation ℂ Sχ V :=
      { toFun := fun s =>
          (ρ (inr s.1)).restrict fun w hw a => by
            have heq : (inl a : A ⋊[φ] S) * inr s.1 = inr s.1 * inl (φ s.1⁻¹ a) := by
              ext <;> simp [map_inv, MulAut.mul_apply]
            change ρ (inl a) (ρ (inr s.1) w) = χ a • ρ (inr s.1) w
            rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply]
            rw [hw (φ s.1⁻¹ a), map_smul]
            have hchi : χ (φ s.1⁻¹ a) = χ a := (Sχ.inv_mem s.2) a
            rw [hchi]
        map_one' := by ext ⟨w, hw⟩; simp
        map_mul' := fun s₁ s₂ => by ext ⟨w, hw⟩; simp [map_mul] }
    have hw₀_mem : w₀ ∈ Wχ := hw₀
    have hV_nt : Nontrivial V := ⟨⟨⟨w₀, hw₀_mem⟩, 0, fun h => hw₀_ne (congrArg Subtype.val h)⟩⟩
    have hbot_ne_top_V : (⊥ : Subrepresentation σ) ≠ ⊤ := by
      intro heq
      have hm : (⟨w₀, hw₀_mem⟩ : V) ∈ (⊥ : Subrepresentation σ) := by rw [heq]; trivial
      have hz : (⟨w₀, hw₀_mem⟩ : V) = 0 := hm
      exact hw₀_ne (congrArg Subtype.val hz)
    have hσ_irred : σ.IsIrreducible := by
      refine { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top_V⟩, eq_bot_or_eq_top := fun U => ?_ }
      by_cases hU : U = ⊥
      · exact Or.inl hU
      · right
        let UG : Submodule ℂ W := ⨆ s : S, (U.toSubmodule.map Wχ.subtype).map (ρ (inr s))
        have hUG_G : ∀ g : A ⋊[φ] S, ∀ w ∈ UG, ρ g w ∈ UG := by
          intro g w hw
          have hg : g = inl g.left * inr g.right := by ext <;> simp
          rw [hg, map_mul, Module.End.mul_apply]
          have h_inr : ∀ s : S, ∀ w ∈ UG, ρ (inr s) w ∈ UG := by
            intro s w hw
            have hle : UG.map (ρ (inr s)) ≤ UG := by
              rw [Submodule.map_le_iff_le_comap]
              refine iSup_le fun t => ?_
              rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
                ← map_mul, ← map_mul]
              exact le_iSup (fun r => (U.toSubmodule.map Wχ.subtype).map (ρ (inr r))) (s * t)
            exact hle ⟨w, hw, rfl⟩
          have h_inl : ∀ a : A, ∀ w ∈ UG, ρ (inl a) w ∈ UG := by
            intro a w hw
            have hle : UG.map (ρ (inl a)) ≤ UG := by
              rw [Submodule.map_le_iff_le_comap]
              refine iSup_le fun t => ?_
              rw [← Submodule.map_le_iff_le_comap]
              rintro y ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
              have heq : (inl a : A ⋊[φ] S) * inr t = inr t * inl (φ t⁻¹ a) := by
                ext <;> simp [map_inv, MulAut.mul_apply]
              have hu_w : u.1 ∈ Wχ := u.2
              have hact : ρ (inl a) (ρ (inr t) u.1) = χ (φ t⁻¹ a) • ρ (inr t) u.1 := by
                rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
                  hu_w (φ t⁻¹ a), map_smul]
              change ρ (inl a) (ρ (inr t) u.1) ∈ UG
              rw [hact]
              exact UG.smul_mem _ (Submodule.mem_iSup_of_mem t ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩)
            exact hle ⟨w, hw, rfl⟩
          exact h_inl g.left _ (h_inr g.right w hw)
        let UG_rep : Subrepresentation ρ := ⟨UG, hUG_G⟩
        have hUG_ne : UG_rep ≠ ⊥ := by
          intro hbot
          apply hU
          refine Subrepresentation.ext (Submodule.ext fun u => ?_)
          change u ∈ U.toSubmodule ↔ u ∈ (⊥ : Submodule ℂ V)
          rw [Submodule.mem_bot]
          constructor
          · intro hu
            have hm : u.1 ∈ UG := Submodule.mem_iSup_of_mem 1 (by
              refine ⟨u.1, ⟨u, hu, rfl⟩, ?_⟩
              simp)
            have hm' : u.1 ∈ UG_rep := hm
            rw [hbot] at hm'
            exact Subtype.ext hm'
          · rintro rfl; exact U.toSubmodule.zero_mem
        have hUG_top : UG_rep = ⊤ := (hρ.eq_bot_or_eq_top UG_rep).resolve_left hUG_ne
        refine Subrepresentation.ext (Submodule.ext fun v => ?_)
        change v ∈ U.toSubmodule ↔ v ∈ (⊤ : Submodule ℂ V)
        simp only [Submodule.mem_top, iff_true]
        have hv_mem : v.1 ∈ UG := by
          have : v.1 ∈ UG_rep := by rw [hUG_top]; trivial
          exact this
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hv_mem
        rcases hv_mem with ⟨f, hf, hsum⟩
        classical
        have hdecomp : ∀ s : S, ∃ u : U, (f s : W) = ρ (inr s) u.1.1 := by
          intro s
          have hfs := hf s
          rcases hfs with ⟨_, ⟨u, hu, rfl⟩, hfeq⟩
          exact ⟨⟨u, hu⟩, hfeq.symm⟩
        choose u hu_eq using hdecomp
        have hv_sum : v.1 = ∑ s : S, ρ (inr s) (u s).1.1 := by
          rw [← hsum]
          simp only [Finsupp.sum, Finset.sum_coe_sort]
          rw [← Finset.sum_subset (Finset.subset_univ f.support)]
          · refine Finset.sum_congr rfl fun s _ => hu_eq s
          · intro s _ hs
            have hfs0 : f s = 0 := Finsupp.notMem_support_iff.mp hs
            have hu0 : ρ (inr s) (u s).1.1 = 0 := by rw [← hu_eq s, hfs0]
            exact hu0
        let u_stab_term : S → U.toSubmodule := fun s =>
          if h : s ∈ Sχ then ⟨σ ⟨s, h⟩ (u s).1, U.apply_mem_toSubmodule ⟨s, h⟩ (u s).2⟩ else 0
        let u_stab_val : U.toSubmodule := ∑ s : S, u_stab_term s
        have hu_stab_W : u_stab_val.1.1 = ∑ s : S, if s ∈ Sχ then ρ (inr s) (u s).1.1 else 0 := by
          have hu1 : (u_stab_val : V) = ∑ s : S, (u_stab_term s : V) :=
            AddSubmonoidClass.coe_finsetSum _ _
          rw [hu1, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [u_stab_term]
          split_ifs with h
          · rfl
          · rfl
        have hdiff : v.1 - u_stab_val.1.1 =
            ∑ s ∈ Finset.univ.filter (fun s : S => s ∉ Sχ), ρ (inr s) (u s).1.1 := by
          rw [hv_sum, hu_stab_W, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S => s ∈ Sχ)]
          have h1 : (∑ s ∈ Finset.univ.filter (fun s : S => s ∈ Sχ), ρ (inr s) (u s).1.1) =
              ∑ s : S, if s ∈ Sχ then ρ (inr s) (u s).1.1 else 0 := by
            rw [Finset.sum_filter]
          rw [h1]
          abel
        let actA : Representation ℂ A W := ρ.comp inl
        let charOf : S → (A →* ℂ) := fun s =>
          { toFun := fun a => χ (φ s⁻¹ a)
            map_one' := by simp
            map_mul' := fun a b => by simp }
        let F_char : (A →* ℂ) → W := fun ψ =>
          ∑ s ∈ Finset.univ.filter (fun s : S => s ∉ Sχ ∧ charOf s = ψ), ρ (inr s) (u s).1.1
        let Qset : Finset (A →* ℂ) :=
          (Finset.univ.filter (fun s : S => s ∉ Sχ)).image charOf
        have hχ_notin : χ ∉ Qset := by
          simp only [Qset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro s hs hcs
          apply hs
          intro a
          have h1 := congrArg (fun k : A →* ℂ => k (φ s a)) hcs
          exact (by simpa [charOf] using h1 : χ a = χ (φ s a)).symm
        have hF_eig : ∀ ψ ∈ Qset, ∀ a : A, actA a (F_char ψ) = ψ a • F_char ψ := by
          intro ψ _ a
          simp only [actA, MonoidHom.comp_apply, F_char, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hcs : charOf s = ψ := (Finset.mem_filter.mp hs).2.2
          have heq : (inl a : A ⋊[φ] S) * inr s = inr s * inl (φ s⁻¹ a) := by
            ext <;> simp [map_inv, MulAut.mul_apply]
          rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply,
            (u s).1.2 (φ s⁻¹ a), map_smul, ← hcs]
          rfl
        have hsum_char : v.1 - u_stab_val.1.1 = ∑ ψ ∈ Qset, F_char ψ := by
          rw [hdiff]
          simp only [F_char, Qset]
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun s : S => s ∉ Sχ))
            (t := (Finset.univ.filter (fun s : S => s ∉ Sχ)).image charOf)
            (g := charOf)
            (fun _ h => Finset.mem_image_of_mem _ h)
            (fun s => ρ (inr s) (u s).1.1)]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          congr 1
          ext s
          simp [and_comm]
        have hw_eig : ∀ a : A, actA a (v.1 - u_stab_val.1.1) = χ a • (v.1 - u_stab_val.1.1) := by
          intro a
          simp only [actA, MonoidHom.comp_apply, map_sub, v.2 a, u_stab_val.1.2 a, smul_sub]
        have hzero := OMA.P_mo_340069.char_sum_disjoint actA χ (v.1 - u_stab_val.1.1) hw_eig Qset F_char hχ_notin hF_eig hsum_char
        have hveq : v = u_stab_val.1 := Subtype.ext (sub_eq_zero.mp hzero)
        rw [hveq]
        exact u_stab_val.2
    let H := OMA.S_mo_340069.bigStab φ χ
    let τ := OMA.S_mo_340069.chiTensor φ χ σ
    let Ψlin : IndV H.subtype τ →ₗ[ℂ] W :=
      Coinvariants.lift _ (TensorProduct.lift <|
        (Finsupp.linearCombination ℂ fun g => ρ g⁻¹ ∘ₗ Wχ.subtype) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap) fun h => by
          ext g w
          simp only [LinearMap.coe_comp, Function.comp_apply,
            TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
            LinearMap.coe_restrictScalars, MonoidAlgebra.lsingle_apply,
            Representation.tprod_apply, TensorProduct.map_tmul, leftRegular, MonoidHom.comp_apply,
            ofMulAction_single, smul_eq_mul, H.subtype_apply, mul_inv_rev, map_mul,
            Module.End.mul_apply, TensorProduct.lift.tmul, LinearEquiv.coe_coe,
            OMA.P_mo_340069.coeffLinearEquiv_single_apply, Finsupp.linearCombination_single, one_smul]
          have hh : h.1 = inl h.1.left * inr h.1.right := by ext <;> simp
          have hw1 : (τ h w).1 = ρ h.1 w.1 := by
            have hw2 : ρ h.1 w.1 = ρ (inl h.1.left) (ρ (inr h.1.right) w.1) := by
              nth_rw 1 [hh]
              rw [map_mul, Module.End.mul_apply]
            have hmem : ρ (inr h.1.right) w.1 ∈ Wχ := (σ ⟨h.1.right, h.2⟩ w).2
            rw [hw2, hmem h.1.left]
            rfl
          change ρ g⁻¹ (ρ h.1⁻¹ (τ h w).1) = ρ g⁻¹ w.1
          rw [hw1, ← Module.End.mul_apply (ρ h.1⁻¹), ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply]
    have hΨ_mk : ∀ (g : A ⋊[φ] S) (w : V), Ψlin (IndV.mk H.subtype τ g w) = ρ g⁻¹ w.1 := by
      intro g w
      change (Finsupp.linearCombination ℂ (fun g => ρ g⁻¹ ∘ₗ Wχ.subtype)
        (MonoidAlgebra.coeffLinearEquiv ℂ (.single g 1 : MonoidAlgebra ℂ (A ⋊[φ] S))) w) = ρ g⁻¹ w.1
      rw [OMA.P_mo_340069.coeffLinearEquiv_single_apply, Finsupp.linearCombination_single, one_smul]
      rfl
    let Ψ : (ind H.subtype τ).IntertwiningMap ρ :=
      ⟨Ψlin, fun g => by
        ext h₁ w
        simp only [LinearMap.coe_comp, Function.comp_apply,
          TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
          LinearMap.coe_restrictScalars, MonoidAlgebra.lsingle_apply]
        change Ψlin ((ind H.subtype τ) g (IndV.mk H.subtype τ h₁ w)) =
          ρ g (Ψlin (IndV.mk H.subtype τ h₁ w))
        rw [ind_mk, hΨ_mk, hΨ_mk, mul_inv_rev, map_mul, Module.End.mul_apply, inv_inv]⟩
    haveI : (ind H.subtype τ).IsIrreducible := by
      haveI := OMA.P_mo_340069.bigStab_finiteIndex φ χ
      have hcoind := OMA.P_mo_340069.coind_chiTensor_isIrreducible φ χ σ hσ_irred
      let e := OMA.P_mo_340069.indCoindEquivPoly τ
      exact OMA.P_mo_340069.isIrreducible_of_equiv e hcoind
    haveI : ρ.IsIrreducible := hρ
    have hΨ_ne : Ψ ≠ 0 := by
      intro h0
      have hval := congrArg (fun f : (ind H.subtype τ).IntertwiningMap ρ => f (IndV.mk H.subtype τ 1 ⟨w₀, hw₀_mem⟩)) h0
      have h1 : Ψ (IndV.mk H.subtype τ 1 ⟨w₀, hw₀_mem⟩) = w₀ := by
        change Ψlin (IndV.mk H.subtype τ 1 ⟨w₀, hw₀_mem⟩) = w₀
        rw [hΨ_mk, inv_one, map_one, Module.End.one_apply]
      rw [h1] at hval
      exact hw₀_ne hval
    have hbij : Function.Bijective Ψ :=
      (Representation.IsIrreducible.bijective_or_eq_zero Ψ).resolve_right hΨ_ne
    exact ⟨χ, V, inferInstance, inferInstance, σ, hσ_irred, ⟨(IntertwiningMap.ofBijective Ψ hbij).symm⟩⟩
