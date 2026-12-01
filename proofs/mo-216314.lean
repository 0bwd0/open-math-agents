import OMAStatements.S_mo_216314
import Mathlib

open OMA.S_mo_216314 Set Topology

private def twins : Set (Option Bool) := {x | x ≠ none}
private def testTop := TopologicalSpace.generateFrom ({twins} : Set (Set (Option Bool)))

private def trivialTop : TopologicalSpace Bool where
  IsOpen := fun s => s = ∅ ∨ s = univ
  isOpen_univ := Or.inr rfl
  isOpen_inter := by
    intro s t hs ht
    rcases hs with rfl | rfl
    · exact Or.inl (empty_inter t)
    · rwa [univ_inter]
  isOpen_sUnion := by
    intro s hs
    by_cases h : univ ∈ s
    · right
      ext x
      exact ⟨fun _ => Set.mem_univ x, fun _ => mem_sUnion.mpr ⟨univ, h, Set.mem_univ x⟩⟩
    · left
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
      rcases hs t ht with rfl | rfl
      · exact hxt
      · exact h ht

private theorem testD : @IsDSpace (Option Bool) testTop := by
  letI : TopologicalSpace (Option Bool) := testTop
  intro N hN
  have hopen : IsOpen twins := TopologicalSpace.GenerateOpen.basic _ (by simp)
  obtain ⟨s, hs, hns, hsub⟩ := mem_nhds_iff.mp (hN none)
  have hall : ∀ u : Set (Option Bool), IsOpen u → none ∈ u → ∀ x, x ∈ u := by
    intro u hu
    change TopologicalSpace.GenerateOpen {twins} u at hu
    induction hu with
    | basic v hv =>
      have he : v = twins := hv
      subst v
      intro hh
      exact False.elim (hh rfl)
    | univ => simp
    | inter a b ha hb ia ib =>
      intro h x
      exact ⟨ia h.1 x, ib h.2 x⟩
    | sUnion S h ih =>
      intro hn x
      obtain ⟨v, hv, hn⟩ := mem_sUnion.mp hn
      exact mem_sUnion.mpr ⟨v, hv, ih v hv hn x⟩
  refine ⟨{none}, ?_, ?_, fun y => ⟨none, by simp, ?_⟩⟩
  · exact isOpen_compl_iff.mp hopen
  · rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    have he : y = none := hy
    subst y
    exact ⟨univ, isOpen_univ, univ_inter _⟩
  · exact hs (hall s hns hsub y)

private theorem twinMap {A : Type} [TopologicalSpace A] (k : A → Bool) :
    @Continuous A (Option Bool) _ testTop (fun a => some (k a)) := by
  apply continuous_generateFrom_iff.mpr
  intro s hs
  have he : s = twins := hs
  subst s
  have hpre : (fun a => some (k a)) ⁻¹' twins = univ := by ext; simp [twins]
  rw [hpre]
  exact isOpen_univ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216314.main) := by
  classical
  intro H
  letI : TopologicalSpace Bool := trivialTop
  letI : TopologicalSpace (Option Bool) := testTop
  obtain ⟨Y, t, hY, e, he, hur⟩ := H Bool
  letI : TopologicalSpace Y := t
  obtain ⟨g, ⟨hg, hge⟩, _⟩ := hur (Option Bool) testD some (twinMap id)
  have hinj : Function.Injective e := by
    intro a b hab
    have ha := congrFun hge a
    have hb := congrFun hge b
    simp only [Function.comp_apply] at ha hb
    exact Option.some.inj (ha.trans ((congrArg g hab).trans hb.symm))
  have hsur : Function.Surjective e := by
    intro y
    by_contra hy
    let k : Y → Bool := fun z => decide (z = y)
    let f : Bool → Option Bool := fun _ => some false
    obtain ⟨w, _, hw⟩ := hur (Option Bool) testD f (twinMap (fun _ => false))
    have h₁ := hw (fun _ => some false) ⟨twinMap (fun _ => false), rfl⟩
    have h₂ := hw (fun z => some (k z)) ⟨twinMap k, by
      funext x
      have hh : e x ≠ y := fun p => hy ⟨x,p⟩
      simp [f,k,hh]⟩
    have hc := congrFun (h₁.trans h₂.symm) y
    simp [k] at hc
  have allOpen : ∀ s : Set Y, IsOpen s → ∀ a ∈ s, ∀ b, b ∈ s := by
    intro s hs a ha b
    obtain ⟨x,rfl⟩ := hsur a
    obtain ⟨z,rfl⟩ := hsur b
    have hp := hs.preimage he
    have hp' : e ⁻¹' s = ∅ ∨ e ⁻¹' s = univ := hp
    rcases hp' with h | h
    · have hh : x ∈ e ⁻¹' s := ha
      rw [h] at hh
      contradiction
    · show z ∈ e ⁻¹' s
      rw [h]
      trivial
  obtain ⟨D,hc,hd,hcov⟩ := hY (fun _ => univ) (by simp)
  obtain ⟨a,ha,_⟩ := hcov (e true)
  have full : ∀ y, y ∈ D := by
    intro y
    by_contra hy
    exact allOpen Dᶜ hc.isOpen_compl y hy a ha
  obtain ⟨u,hu,huD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd a ha
  have hau : a ∈ u := by
    have hh : a ∈ u ∩ D := by rw [huD]; simp
    exact hh.1
  have eqA : ∀ y, y = a := by
    intro y
    have hh : y ∈ u ∩ D := ⟨allOpen u hu a hau y, full y⟩
    rwa [huD] at hh
  have := hinj ((eqA (e true)).trans (eqA (e false)).symm)
  contradiction
