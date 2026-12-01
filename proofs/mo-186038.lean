import OMAStatements.S_mo_186038
import Mathlib
open OMA.S_mo_186038
namespace HeadTail
abbrev D := {p : ℕ × ℕ // p ≠ (1, 1)}
def z : D := ⟨(0,0), by decide⟩
def a : D := ⟨(2,1), by decide⟩
def b : D := ⟨(1,2), by decide⟩
def l : D := ⟨(1,0), by decide⟩
def r : D := ⟨(0,1), by decide⟩
noncomputable def T (s _t : Seq) : D := by
  classical
  exact if ∀ n, s (n+1) = false then (if s 0 then a else b) else z
lemma bottomRange {I : Type} (f : I → D) (h : z ∈ Set.range f) : IsGLB (Set.range f) z := by
  constructor
  · intro x _
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro x hx
    exact hx h
end HeadTail
open HeadTail
theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  classical
  refine ⟨D, inferInstance, T, z, bottomRange _ ⟨fun _ => true, ?_⟩, ⟨fun _ => z, ?_, bottomRange _ ⟨false,rfl⟩⟩, ?_⟩
  · simp [T]
  · intro i
    apply bottomRange
    exact ⟨fun _ => true, by simp [diag, T]⟩
  · rintro ⟨h, _, hh, _⟩
    let s : Seq := fun _ => false
    have G := hh s
    have ha : h s ≤ a := G.1 (show a ∈ _ from ⟨true, by simp [diag,T,s]⟩)
    have hb : h s ≤ b := G.1 (show b ∈ _ from ⟨false, by simp [diag,T,s]⟩)
    have hl : l ≤ h s := by
      apply G.2
      rintro _ ⟨i,rfl⟩
      cases i <;> simp [diag,T,s] <;> decide
    have hr : r ≤ h s := by
      apply G.2
      rintro _ ⟨i,rfl⟩
      cases i <;> simp [diag,T,s] <;> decide
    apply (h s).property
    exact Prod.ext (Nat.le_antisymm hb.1 hl.1) (Nat.le_antisymm ha.2 hr.2)
