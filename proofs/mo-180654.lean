import OMAStatements.S_mo_180654
import Mathlib

open OMA.S_mo_180654 TopologicalSpace

private lemma bool_or_of_iff {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hm : P ↔ Q ∨ R) : decide P = (decide Q || decide R) := by
  apply Bool.eq_iff_iff.mpr
  simpa using hm

private lemma bool_and_of_iff {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hm : P ↔ Q ∧ R) : decide P = (decide Q && decide R) := by
  apply Bool.eq_iff_iff.mpr
  simpa using hm

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  classical
  intro X t
  letI := pointwise X
  have hi : Continuous (indicator (X := X)) := continuous_induced_dom
  have he (x : X) : Continuous (fun F : Closeds X => indicator F x) :=
    (continuous_apply x).comp hi
  have hp (x : X) : Continuous (fun p : Closeds X × Closeds X =>
      (indicator p.1 x, indicator p.2 x)) :=
    ((he x).comp continuous_fst).prodMk ((he x).comp continuous_snd)
  constructor
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    have h : Continuous (fun q : Bool × Bool => q.1 || q.2) := continuous_of_discreteTopology
    convert h.comp (hp x) using 1
    funext p
    have hm : x ∈ p.1 ⊔ p.2 ↔ x ∈ p.1 ∨ x ∈ p.2 := by
      change x ∈ (↑(p.1 ⊔ p.2) : Set X) ↔ _
      rw [Closeds.coe_sup]
      rfl
    exact bool_or_of_iff hm
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    have h : Continuous (fun q : Bool × Bool => q.1 && q.2) := continuous_of_discreteTopology
    convert h.comp (hp x) using 1
    funext p
    have hm : x ∈ p.1 ⊓ p.2 ↔ x ∈ p.1 ∧ x ∈ p.2 := by
      change x ∈ (↑(p.1 ⊓ p.2) : Set X) ↔ _
      rw [Closeds.coe_inf]
      rfl
    exact bool_and_of_iff hm
