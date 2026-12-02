import OMAStatements.S_mo_463508
import Mathlib

namespace W271

theorem card_mul_ann {R : Type} [CommRing R] [IsPrincipalIdealRing R] (I : Ideal R) :
    Nat.card I * Nat.card (Submodule.annihilator I) = Nat.card R := by
  obtain ⟨a, rfl⟩ : ∃ a, I = Ideal.span {a} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R a
  have hk : LinearMap.ker f = Submodule.annihilator (Ideal.span {a}) := by
    ext r
    simp [f]
  have hr : LinearMap.range f = Ideal.span {a} := by
    simp [f, LinearMap.range_toSpanSingleton]
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f), mul_comm,
    Nat.card_congr (f.quotKerEquivRange).toEquiv, hr, hk]

theorem le_ann_ann {R : Type} [CommRing R] (I : Ideal R) :
    I ≤ Submodule.annihilator (Submodule.annihilator I) := by
  intro x hx
  rw [Submodule.mem_annihilator]
  intro r hr
  rw [Submodule.mem_annihilator] at hr
  have := hr x hx
  simp only [smul_eq_mul] at this ⊢
  rw [mul_comm]; exact this

variable {R : Type} [CommRing R] [Finite R] [IsPrincipalIdealRing R]

theorem ann_ann (I : Ideal R) :
    Submodule.annihilator (Submodule.annihilator I) = I := by
  have h1 := card_mul_ann I
  have h2 := card_mul_ann (Submodule.annihilator I)
  have hpos : 0 < Nat.card R := Nat.card_pos
  have hA : 0 < Nat.card (Submodule.annihilator I) := Nat.card_pos
  have heq : Nat.card (Submodule.annihilator (Submodule.annihilator I)) = Nat.card I := by
    have : Nat.card (Submodule.annihilator I) * Nat.card (Submodule.annihilator (Submodule.annihilator I))
        = Nat.card (Submodule.annihilator I) * Nat.card I := by
      rw [h2, ← h1, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hA this
  symm
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le (le_ann_ann I) _ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact heq.le

theorem baer : Module.Baer R R := by
  intro I g
  obtain ⟨a, ha⟩ : ∃ a, I = Ideal.span {a} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  have haI : a ∈ I := ha ▸ Ideal.mem_span_singleton_self a
  set b := g ⟨a, haI⟩ with hb
  have hbI : b ∈ I := by
    rw [← ann_ann I, Submodule.mem_annihilator]
    intro r hr
    rw [Submodule.mem_annihilator] at hr
    have h0 : r • a = 0 := by
      have := hr a haI
      simpa [smul_eq_mul, mul_comm] using this
    have : r • b = g (r • ⟨a, haI⟩) := by rw [map_smul]
    rw [smul_eq_mul, mul_comm]
    rw [smul_eq_mul] at this
    rw [this]
    have : (r • (⟨a, haI⟩ : I)) = 0 := Subtype.ext h0
    rw [this, map_zero]
  rw [ha, Ideal.mem_span_singleton'] at hbI
  obtain ⟨s, hs⟩ := hbI
  refine ⟨s • LinearMap.id, fun x hx => ?_⟩
  have hx' := hx
  rw [ha, Ideal.mem_span_singleton'] at hx'
  obtain ⟨t, rfl⟩ := hx'
  have : (⟨t * a, hx⟩ : I) = t • ⟨a, haI⟩ := rfl
  rw [this, map_smul, ← hb, ← hs]
  simp [smul_eq_mul]
  ring


theorem ann_eq_bot_iff (J : Ideal R) : Submodule.annihilator J = ⊤ ↔ J = ⊥ := by
  constructor
  · intro h
    rw [← ann_ann J, h, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_annihilator] at hx
    have := hx 1 Submodule.mem_top
    rw [Submodule.mem_bot]; simpa using this
  · rintro rfl
    exact Submodule.annihilator_bot

theorem ann_max_atom (m : Ideal R) (hm : m.IsMaximal) :
    IsAtom (Submodule.annihilator m) := by
  refine ⟨?_, ?_⟩
  · intro h
    have : Submodule.annihilator (Submodule.annihilator m) = ⊤ := by
      rw [h]; exact Submodule.annihilator_bot
    rw [ann_ann] at this
    exact hm.ne_top this
  · intro J hJ
    by_contra hne
    have h1 : m ≤ Submodule.annihilator J := by
      rw [← ann_ann m]
      exact Submodule.annihilator_mono hJ.le
    have h2 : Submodule.annihilator J ≠ ⊤ := fun h => hne ((ann_eq_bot_iff J).1 h)
    have h3 : Submodule.annihilator J = m := (hm.eq_of_le h2 h1).symm
    have : J = Submodule.annihilator m := by rw [← h3, ann_ann]
    exact hJ.ne this

theorem length_dual_quot (m : Ideal R) (hm : m.IsMaximal) :
    Module.length R (R ⧸ m →ₗ[R] R) = 1 := by
  let Φ : (R ⧸ m →ₗ[R] R) →ₗ[R] R := LinearMap.applyₗ (Submodule.Quotient.mk 1)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m x
    have : (Submodule.Quotient.mk r : R ⧸ m) = r • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    simp only [LinearMap.zero_apply]
    rw [this, map_smul]
    have hf' : f (Submodule.Quotient.mk 1) = 0 := hf
    rw [hf', smul_zero]
  have hr : LinearMap.range Φ = Submodule.annihilator m := by
    ext c
    constructor
    · rintro ⟨f, rfl⟩
      rw [Submodule.mem_annihilator]
      intro r hr
      have : r • (Submodule.Quotient.mk 1 : R ⧸ m) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          Submodule.Quotient.mk_eq_zero]
        exact hr
      show f (Submodule.Quotient.mk 1) • r = 0
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, this, map_zero]
    · intro hc
      rw [Submodule.mem_annihilator] at hc
      have hle : m ≤ LinearMap.ker (LinearMap.toSpanSingleton R R c) := by
        intro r hr
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        have := hc r hr
        simpa [smul_eq_mul, mul_comm] using this
      refine ⟨m.liftQ (LinearMap.toSpanSingleton R R c) hle, ?_⟩
      show (m.liftQ (LinearMap.toSpanSingleton R R c) hle) (Submodule.Quotient.mk 1) = c
      rw [Submodule.liftQ_apply]; simp
  have e := LinearEquiv.ofInjective Φ hinj
  rw [e.length_eq, hr]
  have : IsSimpleModule R (Submodule.annihilator m) :=
    (isSimpleModule_iff_isAtom).2 (ann_max_atom m hm)
  exact Module.length_eq_one R _

theorem length_dual_simple (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Module.length R (S →ₗ[R] R) = 1 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (inferInstance : IsSimpleModule R S)
  rw [(e.arrowCongr (LinearEquiv.refl R R)).length_eq]
  exact length_dual_quot m hm

theorem main_ind (k : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M],
    Nat.card M = k → Module.length R (M →ₗ[R] R) = Module.length R M := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M _ _ _ hk
  rcases subsingleton_or_nontrivial M with hM | hM
  · have : Subsingleton (M →ₗ[R] R) := by
      constructor; intro f g; ext x; rw [Subsingleton.elim x 0]; simp
    rw [Module.length_eq_zero, Module.length_eq_zero]
  · obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule R M)
    have : IsSimpleModule R (M ⧸ N) := (isSimpleModule_iff_isCoatom).2 hN
    have hlt : Nat.card N < k := by
      have h1 : (N : Set M) ⊂ Set.univ := by
        rw [Set.ssubset_univ_iff]
        intro h
        apply hN.1
        exact SetLike.coe_injective (by simpa using h)
      have h2 := Set.ncard_lt_ncard h1 (Set.toFinite _)
      rw [Set.ncard_univ] at h2
      rw [← hk]
      calc Nat.card N = (N : Set M).ncard := Nat.card_coe_set_eq _
        _ < Nat.card M := h2
    have ihN := ih _ hlt N rfl
    have hM1 : Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
    have hsurj : Function.Surjective (N.subtype.dualMap) := by
      intro g
      obtain ⟨h, hh⟩ := Module.Baer.extension_property baer N.subtype N.injective_subtype g
      exact ⟨h, hh⟩
    have hex : Function.Exact (N.mkQ.dualMap) (N.subtype.dualMap) := by
      intro g
      constructor
      · intro hg
        refine ⟨N.liftQ g ?_, ?_⟩
        · intro x hx
          have := LinearMap.congr_fun hg ⟨x, hx⟩
          simpa using this
        · ext x; simp
      · rintro ⟨f, rfl⟩
        ext x; simp [(Submodule.Quotient.mk_eq_zero N).2 x.2]
    have hM2 := Module.length_eq_add_of_exact (N.mkQ.dualMap) (N.subtype.dualMap)
      (LinearMap.dualMap_injective_of_surjective N.mkQ_surjective) hsurj hex
    change Module.length R (Module.Dual R M) = _
    rw [hM2, hM1, add_comm]
    change Module.length R (N →ₗ[R] R) + Module.length R (M ⧸ N →ₗ[R] R) = _
    rw [ihN, length_dual_simple, Module.length_eq_one R (M ⧸ N)]

end W271

theorem OMA.solution : type_of% @OMA.S_mo_463508.main := by
  intro R _ _ _ M _ _ _
  have : Finite M := Module.finite_of_finite R
  exact W271.main_ind _ M rfl
