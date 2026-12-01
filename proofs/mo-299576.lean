import OMAStatements.S_mo_299576
import Mathlib

/-!
# MathOverflow 299576: quasicomponents of `βY` and clopen ultrafilters of `Y`

For a clopen `B ⊆ Y`, the indicator `Y → Bool` is continuous and extends to `g B : βY → Bool`.
Its `true`-set is exactly the closure of `B` in `βY`, and uniqueness of extensions gives
`g (B ∩ C) = g B && g C`, `g Bᶜ = !g B`, etc. Hence each trace is a clopen ultrafilter; a clopen
ultrafilter is realised by any point in the (nonempty, by compactness) intersection of the
closures of its members; and every clopen `A ⊆ βY` equals the `true`-set of `g (ι⁻¹ A)`, so two
points have the same trace iff they lie in the same clopen sets of `βY`, i.e. the same
quasicomponent. (The hypotheses on `Y` are not needed.)
-/

open Set

namespace OMA.MO299576

open OMA.S_mo_299576

variable {Y : Type*} [TopologicalSpace Y]

open Classical in
/-- The extension to `βY` of the indicator of a clopen set (junk `false` otherwise). -/
noncomputable def g (B : Set Y) : StoneCech Y → Bool :=
  if h : IsClopen B then stoneCechExtend ((continuous_boolIndicator_iff_isClopen B).mpr h)
  else fun _ => false

lemma g_cont (B : Set Y) : Continuous (g B) := by
  unfold g; split_ifs
  · exact continuous_stoneCechExtend _
  · exact continuous_const

lemma g_ext {B : Set Y} (hB : IsClopen B) : g B ∘ stoneCechUnit = B.boolIndicator := by
  unfold g; rw [dif_pos hB]; exact stoneCechExtend_extends _

lemma g_unit {B : Set Y} (hB : IsClopen B) (y : Y) : g B (stoneCechUnit y) = B.boolIndicator y :=
  congrFun (g_ext hB) y

lemma g_eq_of {B : Set Y} (hB : IsClopen B) {f : StoneCech Y → Bool} (hf : Continuous f)
    (h : ∀ y, f (stoneCechUnit y) = B.boolIndicator y) : g B = f :=
  stoneCech_hom_ext (g_cont B) hf (by
    funext y; simp only [Function.comp_apply]; rw [g_unit hB, h])

lemma closure_eq {B : Set Y} (hB : IsClopen B) :
    closure (stoneCechUnit '' B) = {p | g B p = true} := by
  apply Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨y, hy, rfl⟩
      simp [g_unit hB, Set.boolIndicator, hy]
    · exact (isClosed_discrete {true}).preimage (g_cont B)
  · have hO : IsOpen {p | g B p = true} := (isOpen_discrete {true}).preimage (g_cont B)
    refine (denseRange_stoneCechUnit.open_subset_closure_inter hO).trans (closure_mono ?_)
    rintro _ ⟨hp, ⟨y, rfl⟩⟩
    refine ⟨y, ?_, rfl⟩
    simp only [mem_ofPred_eq, g_unit hB, Set.boolIndicator] at hp
    by_contra hy
    simp [hy] at hp

lemma mem_trace {B : Set Y} {p : StoneCech Y} :
    B ∈ clopenTrace p ↔ IsClopen B ∧ g B p = true := by
  constructor
  · rintro ⟨hB, hp⟩
    rw [closure_eq hB] at hp
    exact ⟨hB, hp⟩
  · rintro ⟨hB, hp⟩
    refine ⟨hB, ?_⟩
    rw [closure_eq hB]
    exact hp

lemma g_inter {B C : Set Y} (hB : IsClopen B) (hC : IsClopen C) :
    g (B ∩ C) = fun p => g B p && g C p := by
  apply g_eq_of (hB.inter hC)
  · exact (continuous_of_discreteTopology (f := fun q : Bool × Bool => q.1 && q.2)).comp
      ((g_cont B).prodMk (g_cont C))
  · intro y
    rw [g_unit hB, g_unit hC]
    by_cases h1 : y ∈ B <;> by_cases h2 : y ∈ C <;> simp [Set.boolIndicator, h1, h2]

lemma g_compl {B : Set Y} (hB : IsClopen B) : g Bᶜ = fun p => !g B p := by
  apply g_eq_of hB.compl
  · exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (g_cont B)
  · intro y
    rw [g_unit hB]
    by_cases h1 : y ∈ B <;> simp [Set.boolIndicator, h1]

lemma g_univ : g (univ : Set Y) = fun _ => true := by
  apply g_eq_of isClopen_univ continuous_const
  intro y; simp [Set.boolIndicator]

lemma g_empty : g (∅ : Set Y) = fun _ => false := by
  apply g_eq_of isClopen_empty continuous_const
  intro y; simp [Set.boolIndicator]

lemma g_mono {B C : Set Y} (hB : IsClopen B) (hC : IsClopen C) (hBC : B ⊆ C) {p : StoneCech Y}
    (hp : g B p = true) : g C p = true := by
  have h := congrFun (g_inter hB hC) p
  rw [inter_eq_left.mpr hBC, hp] at h
  simpa using h.symm

lemma g_of_clopen {A : Set (StoneCech Y)} (hA : IsClopen A) :
    g (stoneCechUnit ⁻¹' A) = A.boolIndicator := by
  apply g_eq_of (hA.preimage continuous_stoneCechUnit)
    ((continuous_boolIndicator_iff_isClopen A).mpr hA)
  intro y
  simp [Set.boolIndicator]

end OMA.MO299576

open OMA.MO299576 OMA.S_mo_299576

theorem OMA.solution : type_of% @OMA.S_mo_299576.main := by
  intro Y _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨fun B hB => (mem_trace.mp hB).1, ?_, ?_, ?_, ?_, ?_⟩
    · exact mem_trace.mpr ⟨isClopen_univ, by rw [g_univ]⟩
    · intro h
      have := (mem_trace.mp h).2
      rw [g_empty] at this
      exact Bool.false_ne_true this
    · intro B hB C hC
      obtain ⟨hB1, hB2⟩ := mem_trace.mp hB
      obtain ⟨hC1, hC2⟩ := mem_trace.mp hC
      refine mem_trace.mpr ⟨hB1.inter hC1, ?_⟩
      rw [g_inter hB1 hC1]
      simp [hB2, hC2]
    · intro B hB C hC hBC
      obtain ⟨hB1, hB2⟩ := mem_trace.mp hB
      exact mem_trace.mpr ⟨hC, g_mono hB1 hC hBC hB2⟩
    · intro B hB
      cases h : g B p
      · right
        refine mem_trace.mpr ⟨hB.compl, ?_⟩
        rw [g_compl hB]
        simp [h]
      · left
        exact mem_trace.mpr ⟨hB, h⟩
  · intro F hF
    obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hF
    have hfin : ∀ u : Finset F, (⋂ B ∈ u, (B : Set Y)) ∈ F := by
      intro u
      classical
      induction u using Finset.induction_on with
      | empty => simpa using hF2
      | insert a u _ ih =>
        rw [Finset.set_biInter_insert]
        exact hF4 _ a.2 _ ih
    obtain ⟨p, -, hp⟩ := (isCompact_univ (X := StoneCech Y)).inter_iInter_nonempty
      (fun B : F => {p | g B.1 p = true})
      (fun B => (isClosed_discrete {true}).preimage (g_cont B.1))
      (by
        intro u
        have hmem := hfin u
        have hne : (⋂ B ∈ u, (B : Set Y)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro h
          rw [h] at hmem
          exact hF3 hmem
        obtain ⟨y, hy⟩ := hne
        refine ⟨stoneCechUnit y, mem_univ _, ?_⟩
        simp only [mem_iInter, mem_ofPred_eq]
        intro B hBu
        rw [g_unit (hF1 B.1 B.2)]
        have : y ∈ (B : Set Y) := by
          simp only [mem_iInter] at hy
          exact hy B hBu
        simp [Set.boolIndicator, this])
    refine ⟨p, ?_⟩
    ext B
    rw [mem_trace]
    constructor
    · rintro ⟨hB, hpB⟩
      by_contra hBF
      rcases hF6 B hB with h | h
      · exact hBF h
      · have := (mem_iInter.mp hp) ⟨Bᶜ, h⟩
        simp only [mem_ofPred_eq] at this
        rw [g_compl hB] at this
        simp [hpB] at this
    · intro hBF
      exact ⟨hF1 B hBF, (mem_iInter.mp hp) ⟨B, hBF⟩⟩
  · intro p q
    constructor
    · intro h
      simp only [quasiComponent, mem_sInter, mem_ofPred_eq]
      rintro A ⟨hA, hpA⟩
      have hB : IsClopen (stoneCechUnit ⁻¹' A : Set Y) := hA.preimage continuous_stoneCechUnit
      have hgp : g (stoneCechUnit ⁻¹' A) p = true := by
        rw [g_of_clopen hA]; simp [Set.boolIndicator, hpA]
      have hmem : (stoneCechUnit ⁻¹' A : Set Y) ∈ clopenTrace q := by
        rw [← h]; exact mem_trace.mpr ⟨hB, hgp⟩
      have hgq := (mem_trace.mp hmem).2
      rw [g_of_clopen hA] at hgq
      by_contra hqA
      simp [Set.boolIndicator, hqA] at hgq
    · intro hq
      simp only [quasiComponent, mem_sInter, mem_ofPred_eq] at hq
      ext B
      rw [mem_trace, mem_trace]
      constructor
      · rintro ⟨hB, hpB⟩
        refine ⟨hB, ?_⟩
        have hcl : IsClopen {r : StoneCech Y | g B r = true} :=
          ⟨(isClosed_discrete {true}).preimage (g_cont B),
            (isOpen_discrete {true}).preimage (g_cont B)⟩
        exact hq _ ⟨hcl, hpB⟩
      · rintro ⟨hB, hqB⟩
        refine ⟨hB, ?_⟩
        by_contra hpB
        have hpB' : g Bᶜ p = true := by rw [g_compl hB]; simpa using hpB
        have hcl : IsClopen {r : StoneCech Y | g Bᶜ r = true} :=
          ⟨(isClosed_discrete {true}).preimage (g_cont _),
            (isOpen_discrete {true}).preimage (g_cont _)⟩
        have := hq _ ⟨hcl, hpB'⟩
        simp only [mem_ofPred_eq] at this
        rw [g_compl hB] at this
        simp [hqB] at this
