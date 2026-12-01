import OMAStatements.S_mo_380336
import Mathlib

open OMA.S_mo_380336

private theorem thin {C : Type*} (L : ℕ → Bool → C) (e : Set ℕ) (he : e.Infinite) :
    ∃ s ⊆ e, s.Infinite ∧ ∀ c, (∀ n ∈ e, c ∈ Set.range (L n)) →
      ∃ i, ∀ n ∈ s, L n i = c := by
  classical
  by_cases h : ∃ c, ∀ n ∈ e, c ∈ Set.range (L n)
  · obtain ⟨a, ha⟩ := h
    let S (i : Bool) : Set ℕ := {n | n ∈ e ∧ L n i = a}
    have hu : e ⊆ S false ∪ S true := by
      intro n hn
      obtain ⟨i, hi⟩ := ha n hn
      cases i with
      | false => exact Or.inl ⟨hn, hi⟩
      | true => exact Or.inr ⟨hn, hi⟩
    have hi : ∃ i, (S i).Infinite := by
      rcases Set.infinite_union.mp (he.mono hu) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨i, hi⟩ := hi
    refine ⟨S i, fun _ hn => hn.1, hi, ?_⟩
    intro c hc
    by_cases eq : c = a
    · subst c
      exact ⟨i, fun _ hn => hn.2⟩
    · refine ⟨!i, ?_⟩
      intro n hn
      obtain ⟨j, hj⟩ := hc n hn.1
      have hji : j ≠ i := by
        rintro rfl
        exact eq (hj.symm.trans hn.2)
      rwa [← Bool.eq_not_of_ne hji]
  · exact ⟨e, Set.Subset.rfl, he, fun c hc => (h ⟨c, hc⟩).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  classical
  intro E hE C L hL hbad
  have t := fun e : E => thin L e.val (hE e.val e.property)
  choose S hsub hinf hconst using t
  refine ⟨Set.range S, Cardinal.mk_range_le, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact hinf e
  · intro b
    obtain ⟨e, he, c, hc⟩ := hbad (fun n => L n (b n)) (fun n => ⟨b n, rfl⟩)
    let x : E := ⟨e, he⟩
    obtain ⟨i, hi⟩ := hconst x c (fun n hn => ⟨b n, hc n hn⟩)
    exact ⟨S x, ⟨x, rfl⟩, i, fun n hn => hL n ((hc n (hsub x hn)).trans (hi n hn).symm)⟩
