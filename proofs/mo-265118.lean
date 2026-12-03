import OMAStatements.S_mo_265118
import Mathlib

open scoped BigOperators
open OMA.S_mo_265118

namespace OMA

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma adjust_separator {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {i j : Fin n} {s d : C} (hd : d.val i = 1) (hs : s.val i ≠ s.val j) :
    ∃ c : C, c.val i = 1 ∧ c.val j = 0 := by
  rcases zmod2_eq_zero_or_one (s.val i) with hsi | hsi
  · have hsj : s.val j = 1 := by
      rcases zmod2_eq_zero_or_one (s.val j) with h | h
      · exfalso
        exact hs (by rw [hsi, h])
      · exact h
    by_cases hdj0 : d.val j = 0
    · exact ⟨d, hd, hdj0⟩
    · have hdj : d.val j = 1 := by
        rcases zmod2_eq_zero_or_one (d.val j) with h | h
        · exact False.elim (hdj0 h)
        · exact h
      refine ⟨s + d, ?_, ?_⟩
      · change s.val i + d.val i = 1
        rw [hsi, hd]
        decide
      · change s.val j + d.val j = 0
        rw [hsj, hdj]
        decide
  · have hsj : s.val j = 0 := by
      rcases zmod2_eq_zero_or_one (s.val j) with h | h
      · exact h
      · exfalso
        exact hs (by rw [hsi, h])
    exact ⟨s, hsi, hsj⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, hne, hprod⟩
    have hi_prod : (∏ c ∈ T, c.val i) = 1 := by
      have h := congrFun hprod i
      simpa using h
    have hall : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      by_contra hc1
      have hc0 : c.val i = 0 := by
        rcases OMA.zmod2_eq_zero_or_one (c.val i) with h | h
        · exact h
        · exact False.elim (hc1 h)
      have hzero : (∏ c ∈ T, c.val i) = 0 := Finset.prod_eq_zero hc hc0
      rw [hi_prod] at hzero
      exact one_ne_zero hzero
    constructor
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, hall c hc⟩
    · intro j hji
      have hj_prod : (∏ c ∈ T, c.val j) = 0 := by
        have h := congrFun hprod j
        simpa [Pi.single_eq_of_ne hji] using h
      obtain ⟨c, hcT, hc0⟩ := Finset.prod_eq_zero_iff.mp hj_prod
      exact ⟨c, by simp [hall c hcT, hc0]⟩
  · rintro ⟨hdex, hsep⟩
    obtain ⟨d, hdi⟩ := hdex
    have hchoose : ∀ j : Fin n, ∃ c : C, c.val i = 1 ∧ (j ≠ i → c.val j = 0) := by
      intro j
      by_cases hji : j = i
      · subst j
        exact ⟨d, hdi, by simp⟩
      · obtain ⟨s, hs⟩ := hsep j hji
        obtain ⟨c, hci, hcj⟩ := OMA.adjust_separator hdi hs
        exact ⟨c, hci, fun _ => hcj⟩
    classical
    choose c hc using hchoose
    let T : Finset C := Finset.univ.image c
    refine ⟨T, ?_, ?_⟩
    · exact ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    · funext j
      by_cases hji : j = i
      · subst j
        rw [Pi.single_eq_same]
        apply Finset.prod_eq_one
        intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact (hc j).1
      · rw [Pi.single_eq_of_ne hji]
        apply Finset.prod_eq_zero
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · exact (hc j).2 hji
