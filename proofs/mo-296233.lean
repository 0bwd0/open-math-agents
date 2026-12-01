import OMAStatements.S_mo_296233

open TensorProduct KaehlerDifferential OMA.S_mo_296233

universe u

private theorem lift_tmul_eq {k R S Q : Type u}
    [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [AddCommGroup Q] [Module S Q]
    (q : (S ⊗[R] Ω[R⁄k]) →ₗ[S] Q) (f : Q →ₗ[S] Q)
    (hf : ∀ r : R, f (q ((1 : S) ⊗ₜ[R] D k R r)) = q ((1 : S) ⊗ₜ[R] D k R r))
    (u : S ⊗[R] Ω[R⁄k]) :
    f (q u) = q u := by
  let : Module R Q := Module.compHom Q (algebraMap R S)
  let : Module k Q := Module.compHom Q (algebraMap k S)
  let : IsScalarTower k R Q := ⟨fun r₀ r₁ x => by
    change (algebraMap R S (r₀ • r₁)) • x =
      (algebraMap k S r₀) • ((algebraMap R S r₁) • x)
    rw [Algebra.smul_def r₀ r₁, map_mul, IsScalarTower.algebraMap_apply k R S, smul_smul]⟩
  let ι : Ω[R⁄k] →ₗ[R] Q :=
    { toFun := fun ω => q ((1 : S) ⊗ₜ[R] ω)
      map_add' := fun ω₁ ω₂ => by rw [TensorProduct.tmul_add, LinearMap.map_add]
      map_smul' := fun r ω => by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r ((1 : S) ⊗ₜ[R] ω),
          LinearMap.map_smul]
        rfl }
  let L : Ω[R⁄k] →ₗ[R] Q :=
    { toFun := fun ω => f (q ((1 : S) ⊗ₜ[R] ω))
      map_add' := fun ω₁ ω₂ => by
        rw [TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add]
      map_smul' := fun r ω => by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r ((1 : S) ⊗ₜ[R] ω),
          LinearMap.map_smul, LinearMap.map_smul]
        rfl }
  have h_eq : L = ι :=
    Derivation.liftKaehlerDifferential_unique L ι (Derivation.ext fun r => hf r)
  refine TensorProduct.induction_on (motive := fun u => f (q u) = q u)
    u ?_ (fun s ω => ?_) (fun u₁ u₂ hu₁ hu₂ => ?_)
  · rw [LinearMap.map_zero, LinearMap.map_zero]
  · have hω : f (q ((1 : S) ⊗ₜ[R] ω)) = q ((1 : S) ⊗ₜ[R] ω) := LinearMap.congr_fun h_eq ω
    have hs : s ⊗ₜ[R] ω = s • ((1 : S) ⊗ₜ[R] ω) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs, LinearMap.map_smul, LinearMap.map_smul, hω]
  · rw [LinearMap.map_add, LinearMap.map_add, hu₁, hu₂]

private theorem hright_aux {k A B C : Type u}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [IsScalarTower k A B] [IsScalarTower k A C]
    (g : Ω[B ⊗[A] C⁄k] →ₗ[B ⊗[A] C] Ω[B ⊗[A] C⁄k])
    (hg : ∀ (b : B) (c : C), g (D k (B ⊗[A] C) (b ⊗ₜ[A] c)) = D k (B ⊗[A] C) (b ⊗ₜ[A] c)) :
    ∀ y : Ω[B ⊗[A] C⁄k], g y = y := by
  have hg_eq : g = LinearMap.id := by
    refine Derivation.liftKaehlerDifferential_unique g LinearMap.id (Derivation.ext fun x => ?_)
    change g (D k (B ⊗[A] C) x) = D k (B ⊗[A] C) x
    refine TensorProduct.induction_on (motive := fun x => g (D k (B ⊗[A] C) x) = D k (B ⊗[A] C) x)
      x ?_ hg (fun x₁ x₂ hx₁ hx₂ => ?_)
    · rw [Derivation.map_zero, LinearMap.map_zero]
    · rw [Derivation.map_add, LinearMap.map_add, hx₁, hx₂]
  exact LinearMap.congr_fun hg_eq

private theorem part1_aux (k A B C : Type u)
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [IsScalarTower k A B] [IsScalarTower k A C] :
    ∃ ξ : B ⊗[k] C →ₐ[k] B ⊗[A] C, Function.Surjective ξ ∧
      ∀ (b : B) (c : C), ξ (b ⊗ₜ[k] c) = b ⊗ₜ[A] c := by
  let : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  have htower_kCS : IsScalarTower k C (B ⊗[A] C) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change (algebraMap k B r) ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] (algebraMap k C r)
    have hB : algebraMap k B r = (algebraMap k A r) • (1 : B) := by
      rw [IsScalarTower.algebraMap_apply k A B, Algebra.smul_def, mul_one]
    have hC : algebraMap k C r = (algebraMap k A r) • (1 : C) := by
      rw [IsScalarTower.algebraMap_apply k A C, Algebra.smul_def, mul_one]
    rw [hB, hC, TensorProduct.smul_tmul]
  let fB : B →ₐ[k] B ⊗[A] C :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom
      commutes' := fun r => rfl }
  let fC : C →ₐ[k] B ⊗[A] C :=
    { toRingHom := (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom
      commutes' := fun r => by
        change (1 : B) ⊗ₜ[A] (algebraMap k C r) = (algebraMap k B r) ⊗ₜ[A] (1 : C)
        have hB : algebraMap k B r = (algebraMap k A r) • (1 : B) := by
          rw [IsScalarTower.algebraMap_apply k A B, Algebra.smul_def, mul_one]
        have hC : algebraMap k C r = (algebraMap k A r) • (1 : C) := by
          rw [IsScalarTower.algebraMap_apply k A C, Algebra.smul_def, mul_one]
        rw [hB, hC, TensorProduct.smul_tmul] }
  let ξ : B ⊗[k] C →ₐ[k] B ⊗[A] C := Algebra.TensorProduct.productMap fB fC
  refine ⟨ξ, ?_, fun b c => ?_⟩
  · intro s
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero ξ⟩
    | tmul b c =>
      refine ⟨b ⊗ₜ[k] c, ?_⟩
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      change (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) = b ⊗ₜ[A] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add ξ x' y'⟩
  · rw [Algebra.TensorProduct.productMap_apply_tmul]
    change (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) = b ⊗ₜ[A] c
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem exists_pushout_derivation {k A B C Q : Type u}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [IsScalarTower k A B] [IsScalarTower k A C]
    [Algebra C (B ⊗[A] C)] [IsScalarTower A C (B ⊗[A] C)]
    (halgC : ∀ c : C, algebraMap C (B ⊗[A] C) c = (1 : B) ⊗ₜ[A] c)
    [AddCommGroup Q] [Module (B ⊗[A] C) Q] [Module k Q] [IsScalarTower k (B ⊗[A] C) Q]
    (mkQ : ((B ⊗[A] C) ⊗[B] Ω[B⁄k] × (B ⊗[A] C) ⊗[C] Ω[C⁄k]) →ₗ[B ⊗[A] C] Q)
    (hrel_zero : ∀ a : A,
      mkQ ((1 : B ⊗[A] C) ⊗ₜ[B] D k B (algebraMap A B a), 0) =
      mkQ (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C (algebraMap A C a))) :
    ∃ δ : Derivation k (B ⊗[A] C) Q, ∀ (b : B) (c : C),
      δ (b ⊗ₜ[A] c) = mkQ ((1 ⊗ₜ[A] c) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] 1) ⊗ₜ[C] D k C c) := by
  let S := B ⊗[A] C
  let M₁ := S ⊗[B] Ω[B⁄k]
  let M₂ := S ⊗[C] Ω[C⁄k]
  let δ_fun : B →+ C →+ Q :=
    { toFun := fun b =>
        { toFun := fun c => mkQ ((1 ⊗ₜ[A] c) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] 1) ⊗ₜ[C] D k C c)
          map_zero' := by
            rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, Derivation.map_zero,
              TensorProduct.tmul_zero]
            exact mkQ.map_zero
          map_add' := fun c₁ c₂ => by
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, Derivation.map_add]
            rw [← mkQ.map_add, Prod.mk_add_mk] }
      map_zero' := by
        ext c
        rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply,
          Derivation.map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
          TensorProduct.zero_tmul]
        exact mkQ.map_zero
      map_add' := fun b₁ b₂ => by
        ext c
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          Derivation.map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
        rw [← mkQ.map_add, Prod.mk_add_mk] }
  have hδ_bal : ∀ (a : A) (b : B) (c : C), δ_fun (a • b) c = δ_fun b (a • c) := by
    intro a b c
    simp only [δ_fun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h1 : D k B (a • b) = (algebraMap A B a) • D k B b + b • D k B (algebraMap A B a) := by
      rw [Algebra.smul_def, Derivation.leibniz]
    have h2 : D k C (a • c) = (algebraMap A C a) • D k C c + c • D k C (algebraMap A C a) := by
      rw [Algebra.smul_def, Derivation.leibniz]
    have hB1 : ((1 : B) ⊗ₜ[A] c) ⊗ₜ[B] (algebraMap A B a • D k B b) =
        (a • ((1 : B) ⊗ₜ[A] c)) ⊗ₜ[B] D k B b := by
      rw [← TensorProduct.smul_tmul, IsScalarTower.algebraMap_smul]
    have hB2 : ((1 : B) ⊗ₜ[A] c) ⊗ₜ[B] (b • D k B (algebraMap A B a)) =
        (b ⊗ₜ[A] c) • ((1 : S) ⊗ₜ[B] D k B (algebraMap A B a)) := by
      rw [← TensorProduct.smul_tmul b ((1 : B) ⊗ₜ[A] c),
        TensorProduct.smul_tmul' (b ⊗ₜ[A] c) (1 : S)]
      congr 1
      rw [Algebra.smul_def, smul_eq_mul, mul_one]
      change (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) = b ⊗ₜ[A] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hC1 : ((a • b) ⊗ₜ[A] (1 : C)) ⊗ₜ[C] D k C c =
        (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (algebraMap A C a • D k C c) := by
      rw [← TensorProduct.smul_tmul' a b (1 : C),
        ← TensorProduct.smul_tmul (algebraMap A C a) (b ⊗ₜ[A] (1 : C)) (D k C c),
        IsScalarTower.algebraMap_smul]
    have hC2 : (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (c • D k C (algebraMap A C a)) =
        (b ⊗ₜ[A] c) • ((1 : S) ⊗ₜ[C] D k C (algebraMap A C a)) := by
      rw [← TensorProduct.smul_tmul c (b ⊗ₜ[A] (1 : C)),
        TensorProduct.smul_tmul' (b ⊗ₜ[A] c) (1 : S)]
      congr 1
      rw [Algebra.smul_def, smul_eq_mul, mul_one, halgC c]
      change ((1 : B) ⊗ₜ[A] c) * (b ⊗ₜ[A] (1 : C)) = b ⊗ₜ[A] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add, hB1, hB2, hC2]
    have hA_eq : (a • ((1 : B) ⊗ₜ[A] c)) ⊗ₜ[B] D k B b =
        ((1 : B) ⊗ₜ[A] (a • c)) ⊗ₜ[B] D k B b := by
      congr 1
      exact TensorProduct.smul_tmul a (1 : B) c
    rw [hA_eq, hC1]
    have hsplit1 : mkQ ((((1 : B) ⊗ₜ[A] (a • c)) ⊗ₜ[B] D k B b + (b ⊗ₜ[A] c) • (1 ⊗ₜ[B] D k B (algebraMap A B a)),
          (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (algebraMap A C a • D k C c))) =
        mkQ (((1 : B) ⊗ₜ[A] (a • c)) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (algebraMap A C a • D k C c)) +
        (b ⊗ₜ[A] c) • mkQ (1 ⊗ₜ[B] D k B (algebraMap A B a), 0) := by
      rw [← mkQ.map_smul, ← mkQ.map_add]
      simp
    have hsplit2 : mkQ ((((1 : B) ⊗ₜ[A] (a • c)) ⊗ₜ[B] D k B b,
          (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (algebraMap A C a • D k C c) + (b ⊗ₜ[A] c) • (1 ⊗ₜ[C] D k C (algebraMap A C a)))) =
        mkQ (((1 : B) ⊗ₜ[A] (a • c)) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] (algebraMap A C a • D k C c)) +
        (b ⊗ₜ[A] c) • mkQ (0, 1 ⊗ₜ[C] D k C (algebraMap A C a)) := by
      rw [← mkQ.map_smul, ← mkQ.map_add]
      simp
    rw [hsplit1, hsplit2, hrel_zero a]
  let δ_add : S →+ Q := TensorProduct.liftAddHom δ_fun hδ_bal
  have hδ_tmul : ∀ (b : B) (c : C),
      δ_add (b ⊗ₜ[A] c) = mkQ ((1 ⊗ₜ[A] c) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] 1) ⊗ₜ[C] D k C c) :=
    fun _ _ => rfl
  have hδ_smul : ∀ (r : k) (x : S), δ_add (r • x) = r • δ_add x := by
    intro r x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      have hrx : r • (b ⊗ₜ[A] c) = (r • b) ⊗ₜ[A] c := by
        rw [Algebra.smul_def, Algebra.smul_def]
        change ((algebraMap k B r) ⊗ₜ[A] (1 : C)) * (b ⊗ₜ[A] c) = (algebraMap k B r * b) ⊗ₜ[A] c
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hrx, hδ_tmul, hδ_tmul, Derivation.map_smul, TensorProduct.tmul_smul]
      rw [← LinearMap.map_smul_of_tower mkQ]
      refine congrArg mkQ (Prod.ext rfl ?_)
      change (r • b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] D k C c = r • ((b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] D k C c)
      rw [← TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  have hδ_one : δ_add 1 = 0 := by
    change δ_add ((1 : B) ⊗ₜ[A] (1 : C)) = 0
    rw [hδ_tmul, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact map_zero mkQ
  have hδ_leib : ∀ x y : S, δ_add (x * y) = x • δ_add y + y • δ_add x := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_smul, smul_zero, add_zero]
    | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, map_add, add_smul, smul_add, hx₁, hx₂]
        abel
    | tmul b₁ c₁ =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, zero_smul, smul_zero, add_zero]
      | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, map_add, smul_add, add_smul, hy₁, hy₂]
          abel
      | tmul b₂ c₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hδ_tmul, hδ_tmul, hδ_tmul]
        rw [Derivation.leibniz, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_add]
        rw [← mkQ.map_smul, ← mkQ.map_smul, ← mkQ.map_add]
        congr 1
        have hB_t1 : b₁ • ((1 : B) ⊗ₜ[A] (c₁ * c₂)) = (b₁ ⊗ₜ[A] c₁) • ((1 : B) ⊗ₜ[A] c₂) := by
          rw [Algebra.smul_def, smul_eq_mul]
          change (b₁ ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] (c₁ * c₂)) = (b₁ ⊗ₜ[A] c₁) * ((1 : B) ⊗ₜ[A] c₂)
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hB_t2 : b₂ • ((1 : B) ⊗ₜ[A] (c₁ * c₂)) = (b₂ ⊗ₜ[A] c₂) • ((1 : B) ⊗ₜ[A] c₁) := by
          rw [Algebra.smul_def, smul_eq_mul]
          change (b₂ ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] (c₁ * c₂)) = (b₂ ⊗ₜ[A] c₂) * ((1 : B) ⊗ₜ[A] c₁)
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, mul_comm c₁ c₂]
        have hC_t1 : c₁ • ((b₁ * b₂) ⊗ₜ[A] (1 : C)) = (b₁ ⊗ₜ[A] c₁) • (b₂ ⊗ₜ[A] (1 : C)) := by
          rw [Algebra.smul_def, smul_eq_mul, halgC c₁]
          change ((1 : B) ⊗ₜ[A] c₁) * ((b₁ * b₂) ⊗ₜ[A] (1 : C)) = (b₁ ⊗ₜ[A] c₁) * (b₂ ⊗ₜ[A] (1 : C))
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hC_t2 : c₂ • ((b₁ * b₂) ⊗ₜ[A] (1 : C)) = (b₂ ⊗ₜ[A] c₂) • (b₁ ⊗ₜ[A] (1 : C)) := by
          rw [Algebra.smul_def, smul_eq_mul, halgC c₂]
          change ((1 : B) ⊗ₜ[A] c₂) * ((b₁ * b₂) ⊗ₜ[A] (1 : C)) = (b₂ ⊗ₜ[A] c₂) * (b₁ ⊗ₜ[A] (1 : C))
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, mul_comm b₁ b₂]
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
        congr 1
        · rw [← TensorProduct.smul_tmul b₁, ← TensorProduct.smul_tmul b₂,
            hB_t1, hB_t2, TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_comm]
        · rw [← TensorProduct.smul_tmul c₁, ← TensorProduct.smul_tmul c₂,
            hC_t1, hC_t2, TensorProduct.smul_tmul', TensorProduct.smul_tmul', add_comm]
  let δ : Derivation k S Q :=
    { toFun := δ_add
      map_add' := δ_add.map_add'
      map_smul' := hδ_smul
      map_one_eq_zero' := hδ_one
      leibniz' := hδ_leib }
  exact ⟨δ, hδ_tmul⟩

theorem OMA.solution : type_of% @OMA.S_mo_296233.main := by
  intro k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨part1_aux k A B C, ?_⟩
  let : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra
  have htower_kBS : IsScalarTower k B (B ⊗[A] C) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    simp only [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_def,
      IsScalarTower.algebraMap_apply k A B]
    rfl
  have htower_kCS : IsScalarTower k C (B ⊗[A] C) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change (algebraMap k B r) ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] (algebraMap k C r)
    have hB : algebraMap k B r = (algebraMap k A r) • (1 : B) := by
      rw [IsScalarTower.algebraMap_apply k A B, Algebra.smul_def, mul_one]
    have hC : algebraMap k C r = (algebraMap k A r) • (1 : C) := by
      rw [IsScalarTower.algebraMap_apply k A C, Algebra.smul_def, mul_one]
    rw [hB, hC, TensorProduct.smul_tmul]
  let : IsScalarTower k B (B ⊗[A] C) := htower_kBS
  let : IsScalarTower k C (B ⊗[A] C) := htower_kCS
  let S := B ⊗[A] C
  let M₁ := S ⊗[B] Ω[B⁄k]
  let M₂ := S ⊗[C] Ω[C⁄k]
  let R := relations k A B C
  let Q := (M₁ × M₂) ⧸ R
  let φB : M₁ →ₗ[S] Ω[S⁄k] := (KaehlerDifferential.map k k B S).liftBaseChange S
  let φC : M₂ →ₗ[S] Ω[S⁄k] := (KaehlerDifferential.map k k C S).liftBaseChange S
  let φ : M₁ × M₂ →ₗ[S] Ω[S⁄k] := φB.coprod φC
  have hR_le_ker : R ≤ LinearMap.ker φ := by
    dsimp only [R]
    unfold relations
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coprod_apply]
    dsimp only [φB, φC]
    rw [LinearMap.liftBaseChange_tmul, map_neg, LinearMap.liftBaseChange_tmul,
      one_smul, one_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    have halg : (algebraMap B S) (algebraMap A B a) = (algebraMap C S) (algebraMap A C a) := by
      change (algebraMap A B a) ⊗ₜ[A] (1 : C) = (1 : B) ⊗ₜ[A] (algebraMap A C a)
      have hB : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      have hC : algebraMap A C a = a • (1 : C) := by rw [Algebra.smul_def, mul_one]
      rw [hB, hC, TensorProduct.smul_tmul]
    rw [halg, add_neg_cancel]
  let mkQ : M₁ × M₂ →ₗ[S] Q := R.mkQ
  obtain ⟨toFun, htoFun⟩ : ∃ toFun : Q →ₗ[S] Ω[S⁄k],
      ∀ (u : M₁) (v : M₂), toFun (mkQ (u, v)) = φB u + φC v :=
    ⟨R.liftQ φ hR_le_ker, fun _ _ => rfl⟩
  have hrel_zero : ∀ (a : A),
      mkQ ((1 : S) ⊗ₜ[B] D k B (algebraMap A B a), 0) =
      mkQ (0, (1 : S) ⊗ₜ[C] D k C (algebraMap A C a)) := by
    intro a
    rw [← sub_eq_zero, ← map_sub]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨a, by simp⟩
  obtain ⟨δ, hδ_tmul⟩ := exists_pushout_derivation (fun _ => rfl) mkQ hrel_zero
  obtain ⟨invFun, hinvFun⟩ : ∃ invFun : Ω[S⁄k] →ₗ[S] Q,
      ∀ (b : B) (c : C), invFun (D k S (b ⊗ₜ[A] c)) =
        mkQ ((1 ⊗ₜ[A] c) ⊗ₜ[B] D k B b, (b ⊗ₜ[A] 1) ⊗ₜ[C] D k C c) :=
    ⟨δ.liftKaehlerDifferential, fun b c => by
      rw [Derivation.liftKaehlerDifferential_comp_D δ]
      exact hδ_tmul b c⟩
  have hB_goal : ∀ b : B, invFun (toFun (mkQ ((1 : S) ⊗ₜ[B] D k B b, 0))) =
      mkQ ((1 : S) ⊗ₜ[B] D k B b, 0) := by
    intro b
    rw [htoFun, map_zero, add_zero]
    dsimp only [φB]
    rw [LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    change invFun (D k S (b ⊗ₜ[A] (1 : C))) = mkQ ((1 : S) ⊗ₜ[B] D k B b, 0)
    rw [hinvFun, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]
    rfl
  have hleft1 : ∀ u : M₁, invFun (toFun (mkQ (u, 0))) = mkQ (u, 0) :=
    lift_tmul_eq (mkQ.comp (LinearMap.inl S M₁ M₂)) (invFun.comp toFun) hB_goal
  have hC_goal : ∀ c : C, invFun (toFun (mkQ (0, (1 : S) ⊗ₜ[C] D k C c))) =
      mkQ (0, (1 : S) ⊗ₜ[C] D k C c) := by
    intro c
    rw [htoFun, map_zero, zero_add]
    dsimp only [φC]
    rw [LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    change invFun (D k S ((1 : B) ⊗ₜ[A] c)) = mkQ (0, (1 : S) ⊗ₜ[C] D k C c)
    rw [hinvFun, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]
    rfl
  have hleft2 : ∀ v : M₂, invFun (toFun (mkQ (0, v))) = mkQ (0, v) :=
    lift_tmul_eq (mkQ.comp (LinearMap.inr S M₁ M₂)) (invFun.comp toFun) hC_goal
  have hleft : ∀ x : Q, invFun (toFun x) = x := by
    intro x
    obtain ⟨⟨u, v⟩, rfl⟩ := Submodule.mkQ_surjective R x
    change invFun (toFun (mkQ (u, v))) = mkQ (u, v)
    have hsplit : (u, v) = (u, 0) + (0, v) := by rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, LinearMap.map_add mkQ, LinearMap.map_add toFun, LinearMap.map_add invFun,
      hleft1 u, hleft2 v]
  have hD_goal : ∀ (b : B) (c : C), toFun (invFun (D k S (b ⊗ₜ[A] c))) = D k S (b ⊗ₜ[A] c) := by
    intro b c
    rw [hinvFun, htoFun]
    dsimp only [φB, φC]
    rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    have h1 : (algebraMap B S b) = b ⊗ₜ[A] (1 : C) := rfl
    have h2 : (algebraMap C S c) = (1 : B) ⊗ₜ[A] c := rfl
    rw [h1, h2]
    have hmul : (b ⊗ₜ[A] c : S) = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul, Derivation.leibniz, add_comm]
  have hright : ∀ y : Ω[S⁄k], toFun (invFun y) = y :=
    hright_aux (toFun.comp invFun) hD_goal
  refine ⟨LinearEquiv.ofLinear toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft), ?_, ?_⟩
  · intro s b
    rw [LinearEquiv.ofLinear_apply]
    change toFun (mkQ (s ⊗ₜ[B] D k B b, 0)) = s • D k S (b ⊗ₜ[A] (1 : C))
    rw [htoFun, map_zero, add_zero]
    dsimp only [φB]
    rw [LinearMap.liftBaseChange_tmul, KaehlerDifferential.map_D]
    rfl
  · intro s c
    rw [LinearEquiv.ofLinear_apply]
    change toFun (mkQ (0, s ⊗ₜ[C] D k C c)) = s • D k S ((1 : B) ⊗ₜ[A] c)
    rw [htoFun, map_zero, zero_add]
    dsimp only [φC]
    rw [LinearMap.liftBaseChange_tmul, KaehlerDifferential.map_D]
    rfl
