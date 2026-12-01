import OMAStatements.S_mo_115799
import Mathlib

open CategoryTheory OMA.S_mo_115799
universe u v
variable {C : Type u} [Category.{v} C] [∀ A B : C, DecidableEq (A ⟶ B)]

private theorem iso_test (A B : C) : (∃ (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B) ↔ Nonempty (A ≅ B) := by
  constructor
  · rintro ⟨f,g,h,k⟩
    exact ⟨⟨f,g,h,k⟩⟩
  · rintro ⟨i⟩
    exact ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

private theorem test_ok (t : Tables C) {I X : C} (s : Trial X) : test t I s = true ↔ Proper I s := by
  simp only [test, Proper, Bool.and_assoc, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.all_eq_true, t.full, t.covers, true_and, forall_const, decide_eq_true_eq, ExistsUnique, iso_test]

private theorem listed (t : Tables C) {X : C} (s : Trial X) : s ∈ trials t X := by
  rcases s with ⟨A,B,p,q⟩
  simp only [trials, List.mem_flatMap, List.mem_map]
  exact ⟨A,t.covers A,B,t.covers B,p,t.full p,q,t.full q,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ t I _ X
  constructor
  · intro s h
    exact (test_ok t s).mp (List.find?_some (p := fun a => test t I a) h)
  · simp only [factor, List.find?_eq_none, not_exists]
    constructor
    · intro h s hs
      exact h s (listed t s) ((test_ok t s).mpr hs)
    · intro h s _ hs
      exact h s ((test_ok t s).mp hs)
