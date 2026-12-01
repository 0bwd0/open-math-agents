import OMAStatements.S_mo_471104
import Mathlib

open OMA.S_mo_471104

private def finalFilter {ι : Type*} {Y : ι → Type*} {X : Type*}
    (uY : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : Filter (X × X) where
  sets := { U | IsFinalEntourage uY f U }
  univ_sets :=
    ⟨fun _ => Set.univ, Set.Subset.refl _, fun _ _ => trivial,
      fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ => Filter.univ_mem⟩
  sets_of_superset := by
    rintro U V ⟨seq, h0, hrefl, hsymm, hcomp, hpre⟩ hUV
    exact ⟨seq, h0.trans hUV, hrefl, hsymm, hcomp, hpre⟩
  inter_sets := by
    rintro U V ⟨sU, hU0, hUrefl, hUsymm, hUcomp, hUpre⟩ ⟨sV, hV0, hVrefl, hVsymm, hVcomp, hVpre⟩
    refine ⟨fun n => sU n ∩ sV n, Set.inter_subset_inter hU0 hV0,
      fun n x => ⟨hUrefl n x, hVrefl n x⟩,
      fun n x y h => ⟨hUsymm n x y h.1, hVsymm n x y h.2⟩,
      fun n x y z hxy hyz => ⟨hUcomp n x y z hxy.1 hyz.1, hVcomp n x y z hxy.2 hyz.2⟩,
      fun n i => ?_⟩
    simpa [Set.preimage_inter] using Filter.inter_mem (hUpre n i) (hVpre n i)

private def finalCore {ι : Type*} {Y : ι → Type*} {X : Type*}
    (uY : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) : UniformSpace.Core X :=
  UniformSpace.Core.mk' (finalFilter uY f)
    (fun _ ⟨_, h0, hrefl, _, _, _⟩ x => h0 (hrefl 0 x))
    (fun _ ⟨seq, h0, hrefl, hsymm, hcomp, hpre⟩ =>
      ⟨seq, fun p hp => h0 (hsymm 0 p.1 p.2 hp), hrefl, hsymm, hcomp, hpre⟩)
    (fun _ ⟨seq, h0, hrefl, hsymm, hcomp, hpre⟩ =>
      ⟨seq 1,
        ⟨fun n => seq (n + 1), Set.Subset.refl _, fun n => hrefl (n + 1),
          fun n => hsymm (n + 1), fun n => hcomp (n + 1), fun n => hpre (n + 1)⟩,
        fun p ⟨y, hxy, hyz⟩ => h0 (hcomp 0 p.1 y p.2 hxy hyz)⟩)

private noncomputable def nextEntourage {X : Type*} [UniformSpace X]
    (s : { r : Set (X × X) // r ∈ uniformity X ∧ ∀ x y, (x, y) ∈ r → (y, x) ∈ r }) :
    { r : Set (X × X) // r ∈ uniformity X ∧ ∀ x y, (x, y) ∈ r → (y, x) ∈ r } :=
  let h := comp_symm_of_uniformity s.2.1
  ⟨Classical.choose h, (Classical.choose_spec h).1, fun _ _ hxy => (Classical.choose_spec h).2.1 hxy⟩

private lemma nextEntourage_comp {X : Type*} [UniformSpace X]
    (s : { r : Set (X × X) // r ∈ uniformity X ∧ ∀ x y, (x, y) ∈ r → (y, x) ∈ r })
    {x y z : X} (hxy : (x, y) ∈ (nextEntourage s).1) (hyz : (y, z) ∈ (nextEntourage s).1) :
    (x, z) ∈ s.1 := by
  have h := Classical.choose_spec (comp_symm_of_uniformity s.2.1)
  exact h.2.2 ⟨y, hxy, hyz⟩

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro ι Y X uY f
  let u : UniformSpace X := UniformSpace.ofCore (finalCore uY f)
  have hmem : ∀ U : Set (X × X), U ∈ @uniformity X u ↔ IsFinalEntourage uY f U := fun U =>
    UniformSpace.mem_uniformity_ofCore_iff
  have hu_cont : ∀ i, @UniformContinuous (Y i) X (uY i) u (f i) := by
    intro i U hU
    rcases (hmem U).mp hU with ⟨_, h0, _, _, _, hpre⟩
    exact Filter.mem_of_superset (hpre 0 i) (Set.preimage_mono h0)
  have hu_le : ∀ v : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (uY i) v (f i)) → u ≤ v := by
    intro v hv
    rw [UniformSpace.le_def]
    intro U hU
    rw [hmem]
    let _ : UniformSpace X := v
    let s0 : { r : Set (X × X) // r ∈ uniformity X ∧ ∀ x y, (x, y) ∈ r → (y, x) ∈ r } :=
      ⟨U ∩ Prod.swap ⁻¹' U, Filter.inter_mem hU (symm_le_uniformity hU),
        fun _ _ h => ⟨h.2, h.1⟩⟩
    let seqSub : ℕ → { r : Set (X × X) // r ∈ uniformity X ∧ ∀ x y, (x, y) ∈ r → (y, x) ∈ r } :=
      Nat.rec s0 (fun _ prev => nextEntourage prev)
    refine ⟨fun n => (seqSub n).1, Set.inter_subset_left, ?_, ?_, ?_, ?_⟩
    · intro n x
      exact refl_le_uniformity (seqSub n).2.1 rfl
    · intro n x y hxy
      exact (seqSub n).2.2 x y hxy
    · intro n x y z hxy hyz
      exact nextEntourage_comp (seqSub n) hxy hyz
    · intro n i
      exact hv i (seqSub n).2.1
  refine ⟨u, hu_cont, hu_le, ?_, hmem⟩
  intro Z uZ g
  constructor
  · intro hg i
    exact @UniformContinuous.comp (Y i) X Z (uY i) u uZ g (f i) hg (hu_cont i)
  · intro hgf
    rw [@uniformContinuous_iff_le_comap X Z u uZ g]
    apply hu_le (uZ.comap g)
    intro i
    rw [@uniformContinuous_iff_le_comap (Y i) X (uY i) (uZ.comap g) (f i)]
    rw [← UniformSpace.comap_comap]
    exact (@uniformContinuous_iff_le_comap (Y i) Z (uY i) uZ (g ∘ f i)).mp (hgf i)
