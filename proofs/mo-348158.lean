import OMAStatements.S_mo_348158
import Mathlib
open OMA.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  classical
  intro n hn V _ G hconn
  constructor
  · rintro ⟨f, inj, A⟩
    let c (x y : V) := if h : G.Adj x y then ((A x y).mp h).choose else ⟨0, hn⟩
    have spec (x y : V) (h : G.Adj x y) : f x (c x y) ≠ f y (c x y) ∧ ∀ j, j ≠ c x y → f x j = f y j := by
      simpa [c, h] using ((A x y).mp h).choose_spec
    have s (x y : V) (h : G.Adj x y) : c x y = c y x := by
      by_contra hn'
      exact (spec x y h).1 ((spec y x h.symm).2 _ hn').symm
    have same (i : Fin n) (x y : V) (h : (deleted G c s i).Reachable x y) : f x i = f y i := by
      apply (SimpleGraph.reachable_iff_reflTransGen _ _).mp at h
      induction h with
      | refl => rfl
      | tail _ e ih => exact ih.trans ((spec _ _ e.1).2 _ (Ne.symm e.2))
    refine ⟨c, s, ?_, ?_⟩
    · intro x y h r
      exact (spec x y h).1 (same _ _ _ r)
    · intro x y ne na
      obtain ⟨i, hi⟩ : ∃ i, f x i ≠ f y i := by
        by_contra! h
        exact ne (inj (funext h))
      obtain ⟨j, hj, hd⟩ : ∃ j, j ≠ i ∧ f x j ≠ f y j := by
        by_contra! h
        exact na ((A x y).mpr ⟨i, hi, h⟩)
      exact ⟨i, j, hj.symm, fun r => hi (same _ _ _ r), fun r => hd (same _ _ _ r)⟩
  · rintro ⟨c, s, edge, nonedge⟩
    let D := deleted G c s
    choose k E using fun i => Finite.exists_equiv_fin (D i).ConnectedComponent
    let f (x : V) (i : Fin n) : ℕ := ((E i).some ((D i).connectedComponentMk x)).val
    have eqv (x y : V) (i : Fin n) : f x i = f y i ↔ (D i).Reachable x y := by
      change ((E i).some _).val = ((E i).some _).val ↔ _
      rw [Fin.val_inj, Equiv.apply_eq_iff_eq]
      exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
    refine ⟨f, ?_, ?_⟩
    · intro x y h
      by_contra ne
      have allr (i : Fin n) := (eqv x y i).mp (congrFun h i)
      by_cases a : G.Adj x y
      · exact edge x y a (allr _)
      · obtain ⟨i, _, _, hi, _⟩ := nonedge x y ne a
        exact hi (allr i)
    · intro x y
      constructor
      · intro a
        refine ⟨c x y, fun h => edge x y a ((eqv _ _ _).mp h), ?_⟩
        intro j hj
        exact (eqv _ _ _).mpr (SimpleGraph.Adj.reachable (G := D j) ⟨a, hj.symm⟩)
      · rintro ⟨i, hi, rest⟩
        by_contra na
        have ne : x ≠ y := fun h => hi (h ▸ rfl)
        obtain ⟨j, l, jl, hj, hl⟩ := nonedge x y ne na
        by_cases e : j = i
        · exact hl ((eqv _ _ _).mp (rest l (e ▸ jl.symm)))
        · exact hj ((eqv _ _ _).mp (rest j e))
