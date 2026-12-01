import OMAStatements.S_mo_295369
import Mathlib

open Topology Set Filter

private lemma baireSpace_of_discrete (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    BaireSpace Y := by
  refine ⟨fun f _ hd => ?_⟩
  have h_univ : ∀ n, f n = univ := fun n => by
    have := (hd n).closure_eq
    rwa [IsClosed.closure_eq (isClosed_discrete _)] at this
  simp [h_univ]

private lemma discrete_of_compact (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    DiscreteTopology C(X, Bool) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  let K₀ : Set X := f ⁻¹' {false}
  let K₁ : Set X := f ⁻¹' {true}
  have hK₀ : IsCompact K₀ := ((isClosed_discrete {false}).preimage f.continuous).isCompact
  have hK₁ : IsCompact K₁ := ((isClosed_discrete {true}).preimage f.continuous).isCompact
  have hO₀ : IsOpen {g : C(X, Bool) | MapsTo g K₀ {false}} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK₀ (isOpen_discrete _)
  have hO₁ : IsOpen {g : C(X, Bool) | MapsTo g K₁ {true}} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK₁ (isOpen_discrete _)
  have heq : ({f} : Set C(X, Bool)) =
      {g : C(X, Bool) | MapsTo g K₀ {false}} ∩ {g : C(X, Bool) | MapsTo g K₁ {true}} := by
    ext g
    simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, MapsTo, mem_preimage, K₀, K₁]
    constructor
    · rintro rfl
      exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    · rintro ⟨hg₀, hg₁⟩
      ext x
      cases hfx : f x
      · exact hg₀ hfx
      · exact hg₁ hfx
  rw [heq]
  exact hO₀.inter hO₁

private lemma baireSpace_of_discrete_domain (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : BaireSpace C(X, Bool) := by
  let e : C(X, Bool) ≃ₜ (X → Bool) :=
    { toFun := fun f x => f x
      invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun f => rfl
      continuous_toFun := continuous_pi fun x => ContinuousEvalConst.continuous_eval_const x
      continuous_invFun := by
        rw [ContinuousMap.continuous_compactOpen]
        intro K hK U _
        have hKf : K.Finite := hK.finite_of_discrete
        have heq : {f : X → Bool | MapsTo f K U} = ⋂ x ∈ K, {f : X → Bool | f x ∈ U} := by
          ext f; simp [MapsTo]
        change IsOpen {f : X → Bool | MapsTo f K U}
        rw [heq]
        exact hKf.isOpen_biInter fun x _ => (isOpen_discrete U).preimage (continuous_apply x) }
  exact e.symm.baireSpace

private lemma compact_of_finite_subbasis {X : Type*} [TopologicalSpace X]
    (f : C(X, Bool)) (s : Finset (Set C(X, Bool)))
    (hs : (s : Set (Set C(X, Bool))) ⊆
      image2 (fun K W => {g : C(X, Bool) | MapsTo g K W}) {K | IsCompact K} {W | IsOpen W})
    (hfs : f ∈ ⋂₀ (s : Set (Set C(X, Bool)))) :
    ∃ K_all : Set X, IsCompact K_all ∧
      ∀ g : C(X, Bool), (∀ x ∈ K_all, g x = f x) → g ∈ ⋂₀ (s : Set (Set C(X, Bool))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, isCompact_empty, fun _ _ => by simp⟩
  | @insert T s _ ih =>
    rw [Finset.coe_insert] at hs hfs ⊢
    have hT : T ∈ image2 (fun K W => {g : C(X, Bool) | MapsTo g K W})
        {K | IsCompact K} {W | IsOpen W} := hs (mem_insert T _)
    rcases hT with ⟨K, hK, W, _, rfl⟩
    have hfT : MapsTo f K W := hfs _ (mem_insert _ _)
    have hfS' : f ∈ ⋂₀ (s : Set (Set C(X, Bool))) :=
      fun U hU => hfs U (mem_insert_of_mem _ hU)
    obtain ⟨K_all, hK_all, h_all⟩ := ih (fun U hU => hs (mem_insert_of_mem _ hU)) hfS'
    refine ⟨K ∪ K_all, hK.union hK_all, fun g hg => ?_⟩
    rw [sInter_insert, mem_inter_iff]
    refine ⟨fun x hx => ?_, h_all g fun x hx => hg x (mem_union_right K hx)⟩
    rw [hg x (mem_union_left K_all hx)]
    exact hfT hx

private lemma meagre_and_not_baire (X : Type*) [TopologicalSpace X] [T2Space X]
    (hbasis : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s})
    (x₀ : X) (U : ℕ → Set X)
    (_ : ∀ n, U n ∈ 𝓝 x₀)
    (hU_basis : ∀ V ∈ 𝓝 x₀, ∃ n, U n ⊆ V)
    (hU_not_compact : ∀ n (K : Set X), IsCompact K → ¬ U n ⊆ K) :
    IsMeagre (Set.univ : Set C(X, Bool)) ∧ ¬ BaireSpace C(X, Bool) := by
  classical
  let F : ℕ → Set C(X, Bool) := fun n => {f | ∀ x ∈ U n, f x = f x₀}
  have h_cover : (univ : Set C(X, Bool)) ⊆ ⋃ n, F n := by
    intro f _
    have hmem : f ⁻¹' {f x₀} ∈ 𝓝 x₀ :=
      (f.continuous.isOpen_preimage _ (isOpen_discrete _)).mem_nhds (mem_singleton _)
    obtain ⟨n, hn⟩ := hU_basis _ hmem
    exact mem_iUnion.mpr ⟨n, fun x hx => hn hx⟩
  have h_closed : ∀ n, IsClosed (F n) := by
    intro n
    have heq : F n = ⋂ x ∈ U n, {f : C(X, Bool) | f x = f x₀} := by
      ext f; simp [F]
    rw [heq]
    refine isClosed_biInter fun x _ => ?_
    have hc : Continuous (fun f : C(X, Bool) => (f x, f x₀)) :=
      (ContinuousEvalConst.continuous_eval_const x).prodMk
        (ContinuousEvalConst.continuous_eval_const x₀)
    exact isClosed_diagonal.preimage hc
  have h_empty_int : ∀ n, interior (F n) = ∅ := by
    intro n
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    have hmem : F n ∈ 𝓝 f := mem_interior_iff_mem_nhds.mp hf
    have hco : TopologicalSpace.IsTopologicalBasis
        ((fun S => ⋂₀ S) '' {S : Set (Set C(X, Bool)) | S.Finite ∧
          S ⊆ image2 (fun K W => {g | MapsTo g K W}) {K | IsCompact K} {W | IsOpen W}}) :=
      TopologicalSpace.isTopologicalBasis_of_subbasis ContinuousMap.compactOpen_eq
    obtain ⟨_, ⟨S, ⟨hSfin, hSsub⟩, rfl⟩, hfS, hSF⟩ := hco.mem_nhds_iff.mp hmem
    have hK_exists : ∃ K_all : Set X, IsCompact K_all ∧
        ∀ g : C(X, Bool), (∀ x ∈ K_all, g x = f x) → g ∈ ⋂₀ S := by
      have hs_eq : (hSfin.toFinset : Set (Set C(X, Bool))) = S := hSfin.coe_toFinset
      rw [← hs_eq] at hSsub hfS ⊢
      exact compact_of_finite_subbasis f hSfin.toFinset hSsub hfS
    obtain ⟨K_all, hK_all, h_all⟩ := hK_exists
    let K' : Set X := K_all ∪ {x₀}
    have hK' : IsCompact K' := hK_all.union isCompact_singleton
    have h_not_sub : ¬ U n ⊆ K' := hU_not_compact n K' hK'
    rw [not_subset] at h_not_sub
    obtain ⟨y, hyU, hyK'⟩ := h_not_sub
    have hK'_open : IsOpen K'ᶜ := hK'.isClosed.isOpen_compl
    obtain ⟨V, hV_clopen, hyV, hVK'⟩ := hbasis.exists_subset_of_mem_open hyK' hK'_open
    have hV_open : IsOpen V := hV_clopen.isOpen
    have hV_closed : IsClosed V := hV_clopen.isClosed
    have h_front : frontier V = ∅ := by
      rw [frontier, hV_closed.closure_eq, hV_open.interior_eq, Set.sdiff_self]
    let g_fun : X → Bool := fun x => if x ∈ V then !(f x₀) else f x
    have hg_cont : Continuous g_fun :=
      Continuous.if (fun x hx => by
        rw [show ({x | x ∈ V} : Set X) = V from rfl, h_front] at hx
        exact hx.elim) continuous_const f.continuous
    let g : C(X, Bool) := ⟨g_fun, hg_cont⟩
    have hg_eq : ∀ x ∈ K_all, g x = f x := fun x hx => by
      have hxV : x ∉ V := fun hxV => hVK' hxV (mem_union_left {x₀} hx)
      simp [g, g_fun, hxV]
    have hg_mem : g ∈ F n := hSF (h_all g hg_eq)
    have hx₀V : x₀ ∉ V := fun hx₀V => hVK' hx₀V (mem_union_right K_all (mem_singleton x₀))
    have hgx₀ : g x₀ = f x₀ := by simp [g, g_fun, hx₀V]
    have hgy : g y = !(f x₀) := by simp [g, g_fun, hyV]
    have h_eq : g y = g x₀ := hg_mem y hyU
    rw [hgy, hgx₀] at h_eq
    exact Bool.not_ne_self (f x₀) h_eq
  have h_meagre : IsMeagre (univ : Set C(X, Bool)) := by
    rw [isMeagre_iff_countable_union_isNowhereDense]
    refine ⟨range F, ?_, countable_range F, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (h_closed n).isNowhereDense_iff.mpr (h_empty_int n)
    · simpa [sUnion_range] using h_cover
  refine ⟨h_meagre, fun _ => ?_⟩
  exact not_isMeagre_of_isOpen isOpen_univ ⟨ContinuousMap.const X false, mem_univ _⟩ h_meagre

theorem OMA.solution : type_of% @OMA.S_mo_295369.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _
    let := discrete_of_compact X
    exact baireSpace_of_discrete C(X, Bool)
  · intro X _ _
    exact baireSpace_of_discrete_domain X
  · intro X _ hT2 hbasis ⟨x₀, U, hU_nhds, hU_basis, hU_not_compact⟩
    exact meagre_and_not_baire X hbasis x₀ U hU_nhds hU_basis hU_not_compact
