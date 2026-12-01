import OMAStatements.S_mo_255325

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_255325

/-- Zero morphisms of the category of groups: the trivial homomorphisms. -/
abbrev zm : HasZeroMorphisms GrpCat.{0} where
  zero X Y := ⟨GrpCat.ofHom 1⟩
  comp_zero f Z := by
    apply GrpCat.ext; intro x; rfl
  zero_comp X Y Z f := by
    apply GrpCat.ext; intro x; exact map_one f.hom

theorem zero_apply {X Y : GrpCat.{0}} (x : X) :
    (@Zero.zero (X ⟶ Y) (zm.zero X Y)) x = 1 := rfl

/-- Cokernels in groups: the quotient by the normal closure of the range. -/
theorem cok : @HasCokernels GrpCat.{0} _ zm := by
  let _i := zm
  refine ⟨fun {X Y} f => ?_⟩
  let N : Subgroup Y := Subgroup.normalClosure (Set.range f.hom)
  have hw : f ≫ GrpCat.ofHom (QuotientGroup.mk' N) = 0 := by
    apply GrpCat.ext; intro x
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨x, rfl⟩)
  have hle : ∀ {Z : GrpCat.{0}} (g : Y ⟶ Z), f ≫ g = 0 → N ≤ g.hom.ker := by
    intro Z g hg
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom hg x
  exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ (GrpCat.ofHom (QuotientGroup.mk' N)) hw
    (fun g hg => GrpCat.ofHom (QuotientGroup.lift N g.hom (hle g hg)))
    (fun g hg => by apply GrpCat.ext; intro x; rfl)
    (fun g hg m hm => by
      apply GrpCat.ext; intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact ConcreteCategory.congr_hom hm y)⟩

theorem zp_apply {A : Type} [Group A] (y : A) (k : Multiplicative ℤ) :
    (GrpCat.ofHom (zpowersHom A y)) k = y ^ (Multiplicative.toAdd k : ℤ) := rfl

theorem zp_one {A : Type} [Group A] (y : A) :
    (GrpCat.ofHom (zpowersHom A y)) (Multiplicative.ofAdd (1 : ℤ)) = y := zpow_one y

theorem proto : OMA.S_mo_255325.Protomodular GrpCat.{0} := by
  intro A B A' B' p s g g' p' hs hpb M m hm ⟨a, ha⟩ ⟨b, hb⟩
  have hinj : Function.Injective m := (GrpCat.mono_iff_injective m).mp hm
  have hsurj : Function.Surjective m := by
    intro x
    have hps : p (s (p x)) = p x := ConcreteCategory.congr_hom hs (p x)
    have hy : p (x * (s (p x))⁻¹) = 1 := by
      rw [map_mul, map_inv, hps, mul_inv_cancel]
    let u : GrpCat.of (Multiplicative ℤ) ⟶ A :=
      GrpCat.ofHom (zpowersHom A (x * (s (p x))⁻¹))
    let v : GrpCat.of (Multiplicative ℤ) ⟶ B' := GrpCat.ofHom 1
    have huv : u ≫ p = v ≫ g := by
      apply GrpCat.ext; intro k
      change p ((GrpCat.ofHom (zpowersHom A (x * (s (p x))⁻¹))) k) = g 1
      rw [zp_apply, map_zpow, hy, one_zpow, map_one]
    have hl : hpb.lift u v huv ≫ g' = u := hpb.lift_fst u v huv
    have h1 : g' ((hpb.lift u v huv) (Multiplicative.ofAdd (1 : ℤ))) = x * (s (p x))⁻¹ := by
      have := ConcreteCategory.congr_hom hl (Multiplicative.ofAdd (1 : ℤ))
      exact this.trans (zp_one _)
    have h2 : m (a ((hpb.lift u v huv) (Multiplicative.ofAdd (1 : ℤ)))) = x * (s (p x))⁻¹ := by
      rw [← h1]
      exact ConcreteCategory.congr_hom ha _
    have h3 : m (b (p x)) = s (p x) := ConcreteCategory.congr_hom hb _
    refine ⟨a ((hpb.lift u v huv) (Multiplicative.ofAdd (1 : ℤ))) * b (p x), ?_⟩
    rw [map_mul, h2, h3, inv_mul_cancel_right]
  exact (ConcreteCategory.isIso_iff_bijective m).mpr ⟨hinj, hsurj⟩

theorem pow_cases (n : ℤ) : (Equiv.swap (0 : Fin 3) 1) ^ n = 1 ∨
    (Equiv.swap (0 : Fin 3) 1) ^ n = Equiv.swap (0 : Fin 3) 1 := by
  have hσσ : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap (0 : Fin 3) 1) = 1 := by decide
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left; rw [zpow_mul, zpow_two, hσσ, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, hσσ, one_zpow, zpow_one, one_mul]

end OMA.P_mo_255325

open OMA.P_mo_255325 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255325.main) := by
  intro h
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  let G : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let f : Z ⟶ G := GrpCat.ofHom (zpowersHom _ σ)
  let hh : Z ⟶ G := GrpCat.ofHom (zpowersHom _ τ)
  let _i := zm
  have _j := cok
  have hiso : IsIso (Abelian.coimageImageComparison f) := @h GrpCat.{0} _ _ zm _ cok proto Z G f
  have hσ : (cokernel.π f) σ = 1 := by
    have := ConcreteCategory.congr_hom (cokernel.condition f) (Multiplicative.ofAdd (1 : ℤ))
    have e : f (Multiplicative.ofAdd (1 : ℤ)) = σ := zp_one σ
    rw [← e]
    exact this
  have hτ : (cokernel.π f) τ = 1 := by
    have e : τ = Equiv.swap 1 2 * σ * (Equiv.swap 1 2)⁻¹ := by decide
    rw [e, map_mul, map_mul, hσ, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hhπ : hh ≫ cokernel.π f = 0 := by
    apply GrpCat.ext; intro k
    change (cokernel.π f) ((GrpCat.ofHom (zpowersHom _ τ)) k) = 1
    rw [zp_apply, map_zpow, hτ, one_zpow]
  have hk : kernel.lift (cokernel.π f) hh hhπ ≫ kernel.ι (cokernel.π f) = hh :=
    kernel.lift_ι _ _ _
  have hs1 : Function.Surjective (Abelian.coimageImageComparison f) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hiso).2
  have hs2 : Function.Surjective (Abelian.coimage.π f) :=
    (GrpCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨w, hw⟩ := hs1 ((kernel.lift (cokernel.π f) hh hhπ) (Multiplicative.ofAdd (1 : ℤ)))
  obtain ⟨x, rfl⟩ := hs2 w
  have h1 : (Abelian.image.ι f) ((Abelian.coimageImageComparison f) ((Abelian.coimage.π f) x))
      = f x := ConcreteCategory.congr_hom (Abelian.coimage_image_factorisation f) x
  have h2 : (kernel.ι (cokernel.π f))
      ((kernel.lift (cokernel.π f) hh hhπ) (Multiplicative.ofAdd (1 : ℤ))) = τ := by
    exact (ConcreteCategory.congr_hom hk (Multiplicative.ofAdd (1 : ℤ))).trans (zp_one τ)
  have h3 : σ ^ (Multiplicative.toAdd (x : Multiplicative ℤ) : ℤ) = τ := by
    rw [← h2, ← hw, ← zp_apply]
    exact h1.symm
  rcases pow_cases (Multiplicative.toAdd (x : Multiplicative ℤ) : ℤ) with h4 | h4
  · rw [h4] at h3; revert h3; decide
  · rw [h4] at h3; revert h3; decide
