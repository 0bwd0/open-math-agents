import OMAStatements.S_arxiv_2408_01461
import Mathlib

namespace OMA.W288B

open Topology

theorem indic_cont {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) :
    Continuous (fun x => @ite ℕ (x ∈ V) (Classical.propDecidable _) 1 0) := by
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxV : x ∈ V
  · refine ⟨V, ?_, hV.isOpen, hxV⟩
    intro y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [if_pos hxV] at hx
    rw [if_pos hy]
    exact hx
  · refine ⟨Vᶜ, ?_, hV.isClosed.isOpen_compl, hxV⟩
    intro y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [if_neg hxV] at hx
    rw [if_neg hy]
    exact hx

noncomputable def indic {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) :
    C(X, ℕ) := ⟨_, indic_cont V hV⟩

theorem indic_apply {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) (x : X) :
    indic V hV x = @ite ℕ (x ∈ V) (Classical.propDecidable _) 1 0 := rfl

theorem fiber_open {X : Type} [TopologicalSpace X] (f : C(X, ℕ)) (c : ℕ) :
    IsOpen {y | f y = c} :=
  (isOpen_discrete ({c} : Set ℕ)).preimage f.continuous

theorem coord_open {X : Type} [TopologicalSpace X] (f : C(X, ℕ)) (c : ℕ) :
    IsOpen {q : C(X, ℕ) → ℕ | q f = c} := by
  have hc : Continuous fun q : C(X, ℕ) → ℕ => q f := continuous_apply f
  exact hc.isOpen_preimage ({c} : Set ℕ) (isOpen_discrete _)

end OMA.W288B

open Topology OMA.W288B in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main := by
  intro X _ _ _ hB
  set e : X → C(X, ℕ) → ℕ := fun x f => f x with he
  have hcont : Continuous e := continuous_pi fun f => f.continuous
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨V, hV, hxV, hVs⟩ :=
      hB.exists_subset_of_mem_open (a := x) (u := {y}ᶜ) hne isOpen_compl_singleton
    have h1 := congrFun hxy (indic V hV)
    have hyV : y ∉ V := fun h => hVs h rfl
    simp only [he, indic_apply, if_pos hxV, if_neg hyV] at h1
    exact one_ne_zero h1
  have hind : IsInducing e := by
    refine ⟨le_antisymm hcont.le_induced ?_⟩
    intro s hs
    rw [@isOpen_iff_forall_mem_open _ (TopologicalSpace.induced e _) s]
    intro x hx
    obtain ⟨V, hV, hxV, hVs⟩ := hB.exists_subset_of_mem_open hx hs
    refine ⟨V, hVs, ?_, hxV⟩
    have hpre : V = e ⁻¹' {q | q (indic V hV) = 1} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, he, indic_apply]
      constructor
      · intro hy
        rw [if_pos hy]
      · intro hy
        by_contra hn
        rw [if_neg hn] at hy
        exact zero_ne_one hy
    rw [hpre]
    apply isOpen_induced
    exact coord_open _ 1
  refine ⟨⟨hind, hinj⟩, ?_⟩
  apply isClosed_of_closure_subset
  intro p hp
  by_contra hpr
  have hall : ∀ x : X, ∃ f : C(X, ℕ), f x ≠ p f := by
    intro x
    by_contra h
    push_neg at h
    exact hpr ⟨x, funext h⟩
  have hXne : Nonempty X := by
    obtain ⟨q, _, x, _⟩ := mem_closure_iff_nhds.mp hp Set.univ Filter.univ_mem
    exact ⟨x⟩
  obtain ⟨r, hrc, hrcov⟩ := (isLindelof_univ (X := X)).elim_countable_subcover
    (fun f : C(X, ℕ) => {y | f y ≠ p f})
    (fun f => (isOpen_discrete ({p f}ᶜ : Set ℕ)).preimage f.continuous) (by
      intro x _
      obtain ⟨f, hf⟩ := hall x
      exact Set.mem_iUnion.mpr ⟨f, hf⟩)
  obtain ⟨x0⟩ := hXne
  have hrne : r.Nonempty := by
    have := hrcov (Set.mem_univ x0)
    simp only [Set.mem_iUnion] at this
    obtain ⟨f, hf, _⟩ := this
    exact ⟨f, hf⟩
  obtain ⟨φ, hφ⟩ := hrc.exists_eq_range hrne
  have hcov' : ∀ y : X, ∃ n, φ n y ≠ p (φ n) := by
    intro y
    have := hrcov (Set.mem_univ y)
    simp only [Set.mem_iUnion] at this
    obtain ⟨f, hf, hfy⟩ := this
    rw [hφ] at hf
    obtain ⟨n, rfl⟩ := hf
    exact ⟨n, hfy⟩
  classical
  let g : X → ℕ := fun y => Nat.find (hcov' y)
  have hgfib : ∀ m, g ⁻¹' {m} =
      {y | φ m y ≠ p (φ m)} ∩ ⋂ i ∈ Finset.range m, {y | φ i y = p (φ i)} := by
    intro m
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iInter, Finset.mem_range, g]
    rw [Nat.find_eq_iff]
    simp
  have hg : Continuous g := by
    rw [continuous_discrete_rng]
    intro m
    rw [hgfib m]
    refine IsOpen.inter ((isOpen_discrete ({p (φ m)}ᶜ : Set ℕ)).preimage (φ m).continuous) ?_
    exact isOpen_biInter_finset fun i _ => fiber_open (φ i) (p (φ i))
  let gC : C(X, ℕ) := ⟨g, hg⟩
  set m := p gC with hm
  have hN : {q : C(X, ℕ) → ℕ | q gC = m ∧ q (φ m) = p (φ m)} ∈ 𝓝 p := by
    apply IsOpen.mem_nhds
    · exact IsOpen.inter (coord_open gC m) (coord_open (φ m) (p (φ m)))
    · exact ⟨hm.symm, rfl⟩
  obtain ⟨q, ⟨hq1, hq2⟩, y, rfl⟩ := mem_closure_iff_nhds.mp hp _ hN
  have hgy : g y = m := hq1
  have := Nat.find_spec (hcov' y)
  change φ (g y) y ≠ p (φ (g y)) at this
  rw [hgy] at this
  exact this hq2
