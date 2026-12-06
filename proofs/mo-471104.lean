import OMAStatements.S_mo_471104
import Mathlib

universe ya yb yc

open Uniformity in
theorem Y471104_chain {X : Type*} [UniformSpace X] (R : SetRel X X) (hR : R ∈ 𝓤 X) :
    ∃ E : ℕ → SetRel X X, (∀ n, E n ∈ 𝓤 X) ∧ (∀ n, SetRel.IsSymm (E n)) ∧
      (∀ n, SetRel.comp (E (n+1)) (E (n+1)) ⊆ E n) ∧ E 0 ⊆ R := by
  classical
  have key : ∀ s : SetRel X X, ∃ t : SetRel X X, s ∈ 𝓤 X →
      (t ∈ 𝓤 X ∧ SetRel.IsSymm t ∧ SetRel.comp t t ⊆ s) := by
    intro s
    by_cases hs : s ∈ 𝓤 X
    · obtain ⟨t, ht, hts, htt⟩ := comp_symm_mem_uniformity_sets hs
      exact ⟨t, fun _ => ⟨ht, hts, htt⟩⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose T hT using key
  let E : ℕ → SetRel X X := fun n => Nat.rec (T R) (fun _ s => T s) n
  have hE0 : E 0 = T R := rfl
  have hES : ∀ n, E (n + 1) = T (E n) := fun n => rfl
  have hmem : ∀ n, E n ∈ 𝓤 X := by
    intro n
    induction n with
    | zero => exact (hT R hR).1
    | succ n ih => rw [hES]; exact (hT _ ih).1
  refine ⟨E, hmem, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact (hT R hR).2.1
    | succ n => rw [hES]; exact (hT _ (hmem n)).2.1
  · intro n
    rw [hES]; exact (hT _ (hmem n)).2.2
  · intro p hp
    apply (hT R hR).2.2
    exact ⟨p.2, hp, refl_mem_uniformity (hmem 0)⟩

theorem Y471104_main (X : Type ya) (I : Type yb) (Y : I → Type yc)
    (U : ∀ i, UniformSpace (Y i)) (f : ∀ i, Y i → X) :
    ∃ V : UniformSpace X,
        (∀ i, @UniformContinuous (Y i) X (U i) V (f i)) ∧
        (∀ W : UniformSpace X, (∀ i, @UniformContinuous (Y i) X (U i) W (f i)) →
          @uniformity X V ≤ @uniformity X W) ∧
        ∀ R : SetRel X X, R ∈ @uniformity X V ↔
          ∃ E : ℕ → SetRel X X, OMA.S_mo_471104.IsEntourageChain U f E ∧ E 0 ⊆ R := by
  let F : Filter (X × X) :=
    { sets := {R | ∃ E : ℕ → SetRel X X, OMA.S_mo_471104.IsEntourageChain U f E ∧ E 0 ⊆ R}
      univ_sets := ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
        fun _ => Set.subset_univ _, fun _ i => by simpa using @Filter.univ_mem _ (@uniformity (Y i) (U i))⟩,
        Set.subset_univ _⟩
      sets_of_superset := by
        rintro R S ⟨E, hE, h0⟩ hRS
        exact ⟨E, hE, h0.trans hRS⟩
      inter_sets := by
        rintro R S ⟨E, ⟨r1, s1, c1, p1⟩, h0⟩ ⟨E', ⟨r2, s2, c2, p2⟩, h0'⟩
        refine ⟨fun n => E n ∩ E' n, ⟨fun n x => ⟨r1 n x, r2 n x⟩,
          fun n x y h => ⟨s1 n x y h.1, s2 n x y h.2⟩, fun n => ?_, fun n i => ?_⟩,
          Set.inter_subset_inter h0 h0'⟩
        · intro p hp
          obtain ⟨b, hb1, hb2⟩ := hp
          exact ⟨c1 n ⟨b, hb1.1, hb2.1⟩, c2 n ⟨b, hb1.2, hb2.2⟩⟩
        · rw [Set.preimage_inter]
          exact @Filter.inter_mem _ (@uniformity (Y i) (U i)) _ _ (p1 n i) (p2 n i) }
  have hF : ∀ R, R ∈ F ↔ ∃ E : ℕ → SetRel X X, OMA.S_mo_471104.IsEntourageChain U f E ∧ E 0 ⊆ R :=
    fun R => Iff.rfl
  let core : UniformSpace.Core X :=
    { uniformity := F
      refl := by
        intro R hR
        obtain ⟨E, ⟨r, -, -, -⟩, h0⟩ := (hF R).1 hR
        rw [Filter.mem_principal]
        rintro ⟨x, y⟩ hxy
        have : x = y := hxy
        subst this
        exact h0 (r 0 x)
      symm := by
        intro R hR
        obtain ⟨E, hE, h0⟩ := (hF R).1 hR
        refine (hF _).2 ⟨E, hE, ?_⟩
        rintro ⟨x, y⟩ hxy
        exact h0 (hE.2.1 0 x y hxy)
      comp := by
        intro R hR
        obtain ⟨E, ⟨r, s, c, p⟩, h0⟩ := (hF R).1 hR
        have h1 : E 1 ∈ F := (hF _).2 ⟨fun n => E (n + 1),
          ⟨fun n => r (n + 1), fun n => s (n + 1), fun n => c (n + 1), fun n => p (n + 1)⟩,
          subset_rfl⟩
        exact Filter.mem_of_superset (Filter.mem_lift' h1) ((c 0).trans h0) }
  refine ⟨UniformSpace.ofCore core, ?_, ?_, ?_⟩
  · intro i R hR
    obtain ⟨E, hE, h0⟩ := (hF R).1 hR
    exact @Filter.mem_of_superset _ (@uniformity (Y i) (U i)) _ _ (hE.2.2.2 0 i)
      (fun p hp => h0 hp)
  · intro W hW R hR
    letI := W
    obtain ⟨E, hmem, hsymm, hcomp, h0⟩ := Y471104_chain R hR
    refine (hF R).2 ⟨E, ⟨fun n x => refl_mem_uniformity (hmem n),
      fun n x y h => (hsymm n).symm _ _ h, hcomp, fun n i => hW i (hmem n)⟩, h0⟩
  · intro R
    exact hF R

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := fun X I Y U f => Y471104_main X I Y U f
