import OMAStatements.S_mo_436352
import Mathlib
namespace Example436352
open Set
private def R (x y : ℕ) : Prop := x = y ∨ (2 ≤ y ∧ (x < 2 ∨ y ≤ x))
private def Upper (s : Set ℕ) := ∀ x ∈ s, ∀ y, R x y → y ∈ s
private def topol : TopologicalSpace ℕ where
  IsOpen := Upper
  isOpen_univ := by intro x hx y h; trivial
  isOpen_inter := by intro s t hs ht x hx y h; exact ⟨hs x hx.1 y h, ht x hx.2 y h⟩
  isOpen_sUnion := by
    intro S h x hx y hxy
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, h s hs x hxs y hxy⟩
private def shift (x : ℕ) := if x = 0 then 1 else if x = 1 then 0 else x+1
open OMA.S_mo_436352
universe u v
private theorem counter : ¬ (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T0Space X], AbsoluteExtensorNormal.{u,v} X → ∀ f : X → X, Continuous f → ∃ x, f x = x) := by
  classical
  intro hall
  letI : TopologicalSpace ℕ := topol
  letI : T0Space ℕ := by
    constructor
    intro x y h
    have hopen (i : ℕ) : IsOpen {j | R i j} := by
      intro a ha b hb
      change R i a at ha
      change R i b
      unfold R at *
      omega
    have hxy := (h.mem_open_iff (hopen x)).1 (show R x x from Or.inl rfl)
    have hyx := (h.mem_open_iff (hopen y)).2 (show R y y from Or.inl rfl)
    change R x y at hxy
    change R y x at hyx
    unfold R at hxy hyx
    omega
  letI : CompactSpace ℕ := by
    constructor
    apply isCompact_iff_finite_subcover.mpr
    intro ι U ho hcov
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ 0))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (mem_univ 1))
    refine ⟨{i,j}, ?_⟩
    intro x hx
    by_cases h : x = 1
    · subst x
      exact mem_iUnion₂.mpr ⟨j, by simp, hj⟩
    · exact mem_iUnion₂.mpr ⟨i, by simp, (show Upper (U i) from ho i) 0 hi x (by unfold R; omega)⟩
  have hae : AbsoluteExtensorNormal.{0,v} ℕ := by
    intro Y t n A hA g hg
    let G : Y → ℕ := fun y => if h : y ∈ A then g ⟨y,h⟩ else 2
    refine ⟨G, continuous_def.mpr ?_, fun a => by simp [G,a.property]⟩
    intro s hs
    by_cases hn : s.Nonempty
    · obtain ⟨i, hi⟩ := hn
      have h2 := (show Upper s from hs) i hi 2 (by unfold R; omega)
      obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp (hg.isOpen_preimage s hs)
      have he : G ⁻¹' s = V ∪ Aᶜ := by
        ext y
        by_cases hy : y ∈ A
        · have hv := Set.ext_iff.mp e (⟨y,hy⟩ : A)
          change y ∈ V ↔ g ⟨y,hy⟩ ∈ s at hv
          simpa [G,hy] using hv.symm
        · simp [G,hy,h2]
      rw [he]
      exact hV.union hA.isOpen_compl
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      simp
  have hc : Continuous shift := by
    apply continuous_def.mpr
    intro s hs x hx y h
    apply (show Upper s from hs) (shift x) hx
    unfold shift R at *
    split_ifs <;> omega
  let e : ULift.{u} ℕ ≃ₜ ℕ := Homeomorph.ulift
  letI : CompactSpace (ULift.{u} ℕ) := ⟨e.isCompact_preimage.mpr isCompact_univ⟩
  letI : T0Space (ULift.{u} ℕ) := e.isEmbedding.t0Space
  have ha : AbsoluteExtensorNormal.{u,v} (ULift.{u} ℕ) := by
    intro Y t n A hA g hg
    obtain ⟨G,hG,he⟩ := hae Y A hA (e ∘ g) (e.continuous.comp hg)
    exact ⟨e.symm ∘ G, e.symm.continuous.comp hG, fun a => by simp [Function.comp_apply, he]⟩
  obtain ⟨x,hx⟩ := hall _ ha (e.symm ∘ shift ∘ e) (e.symm.continuous.comp (hc.comp e.continuous))
  have hh : shift (e x) = e x := by simpa using congrArg e hx
  unfold shift at hh
  split_ifs at hh <;> omega
end Example436352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436352.main) := by
  exact Example436352.counter
