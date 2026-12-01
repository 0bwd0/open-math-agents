import Mathlib
/-! # What does a partial map classifier look like as a sheaf?
https://mathoverflow.net/questions/347860

We spell out the restriction and unique-gluing axioms on opens. A section of the internal subsingleton power object is a local, restriction-stable predicate on sections below U, with at most one member at every stage.
-/
namespace OMA.S_mo_347860
open TopologicalSpace
universe u v
structure SectionSheaf (X : Type u) [TopologicalSpace X] where
  F : Opens X → Type v
  res : ∀ {A B}, A ≤ B → F B → F A
  ident : ∀ {A} (a : F A), res le_rfl a = a
  comp : ∀ {A B C} (h : A ≤ B) (k : B ≤ C) (a : F C), res h (res k a) = res (h.trans k) a
  glue : ∀ {U} (c : Set (Opens X)) (sub : ∀ A ∈ c, A ≤ U) (cov : ∀ x ∈ U, ∃ A ∈ c, x ∈ A) (f : ∀ A, A ∈ c → F A), (∀ A (a : A ∈ c) B (b : B ∈ c), res (inf_le_left : A ⊓ B ≤ A) (f A a) = res inf_le_right (f B b)) → ∃! t : F U, ∀ A (a : A ∈ c), res (sub A a) t = f A a
variable {X : Type u} [TopologicalSpace X] (S : SectionSheaf.{u,v} X) (U : Opens X)
structure Partial where
  mem : ∀ A : Opens X, A ≤ U → S.F A → Prop
  down : ∀ {A B} (k : A ≤ B) (h : B ≤ U) {t}, mem B h t → mem A (k.trans h) (S.res k t)
  local_mem : ∀ {A} (h : A ≤ U) (t : S.F A), (∀ x ∈ A, ∃ B, ∃ k : B ≤ A, x ∈ B ∧ mem B (k.trans h) (S.res k t)) → mem A h t
  single : ∀ {A} (h : A ≤ U) {s t}, mem A h s → mem A h t → s = t
/-- Unique representation by an open domain and a section there, with membership given by restriction. -/
theorem main : ∀ p : Partial S U, ∃! d : (V : {V : Opens X // V ≤ U}) × S.F V.val, ∀ A (h : A ≤ U) (t : S.F A), p.mem A h t ↔ ∃ k : A ≤ d.1.val, t = S.res k d.2 := by sorry
end OMA.S_mo_347860
