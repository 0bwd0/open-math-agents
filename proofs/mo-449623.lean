import OMAStatements.S_mo_449623
import Mathlib

universe u

theorem OMA.W275.pre {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] (i : ι)
    (w : List Bool) (A : Set (Σ i, Y i)) :
    Sigma.mk i ⁻¹' OMA.S_mo_449623.wordAction w A
      = OMA.S_mo_449623.wordAction w (Sigma.mk i ⁻¹' A) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [OMA.S_mo_449623.wordAction]
      rw [(isOpenMap_sigmaMk).preimage_closure_eq_closure_preimage continuous_sigmaMk, ih]
    | true =>
      simp only [OMA.S_mo_449623.wordAction]
      rw [Set.preimage_compl, ih]

theorem OMA.W275.sol449 : type_of% @OMA.S_mo_449623.main.{u} := by
  let P := {q : List Bool × List Bool //
    ¬ ∀ (Y : Type u) (s : TopologicalSpace Y), @OMA.S_mo_449623.IncludedOn Y s q.1 q.2}
  have h : ∀ q : P, ∃ (Y : Type u) (s : TopologicalSpace Y),
      ¬ @OMA.S_mo_449623.IncludedOn Y s q.1.1 q.1.2 := by
    intro q
    have := q.2
    push Not at this
    exact this
  choose Y s hY using h
  letI tY : ∀ q : ULift.{u} P, TopologicalSpace (Y q.down) := fun q => s q.down
  refine ⟨Σ q : ULift.{u} P, Y q.down, inferInstance, ?_⟩
  intro v w
  constructor
  · intro H
    exact H _ _
  · intro H
    by_contra hne
    let q : P := ⟨(v, w), hne⟩
    apply hY q
    intro A x hx
    let B : Set (Σ q : ULift.{u} P, Y q.down) := Sigma.mk (ULift.up q) '' A
    have hB : Sigma.mk (β := fun q : ULift.{u} P => Y q.down) (ULift.up q) ⁻¹' B = A := by
      ext z; simp [B]
    have h1 := OMA.W275.pre (Y := fun q : ULift.{u} P => Y q.down) (ULift.up q) v B
    have h2 := OMA.W275.pre (Y := fun q : ULift.{u} P => Y q.down) (ULift.up q) w B
    rw [hB] at h1 h2
    have hx' : x ∈ Sigma.mk (β := fun q : ULift.{u} P => Y q.down) (ULift.up q) ⁻¹'
        OMA.S_mo_449623.wordAction v B := by
      rw [h1]; exact hx
    have h3 : x ∈ Sigma.mk (β := fun q : ULift.{u} P => Y q.down) (ULift.up q) ⁻¹'
        OMA.S_mo_449623.wordAction w B := H B hx'
    rw [h2] at h3
    exact h3

theorem OMA.solution : type_of% @OMA.S_mo_449623.main := OMA.W275.sol449
