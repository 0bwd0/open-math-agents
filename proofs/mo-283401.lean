import OMAStatements.S_mo_283401
import Mathlib

theorem OMA.aux283401 {A : Type*} {B : Type*} [DecidableEq A] [DecidableEq B]
    (w x : A × B → ℝ) : ∀ (m : ℕ) (E : Finset (A × B)) (μ : ℝ), 0 ≤ μ →
      (∀ e ∈ E, μ ≤ w e) → (∀ e ∈ E, 0 ≤ x e) →
      (∀ a : A, (∑ e ∈ E.filter (fun e => e.1 = a), x e) ≤ 1) →
      (m : ℝ) ≤ ∑ e ∈ E, x e →
      ∃ F : Finset (A × B), F ⊆ E ∧
        (∀ a : A, (F.filter (fun e => e.1 = a)).card ≤ 1) ∧
        F.card = m ∧
        (∑ e ∈ F, w e) + ((∑ e ∈ E, x e) - m) * μ ≤ ∑ e ∈ E, x e * w e := by
  intro m
  induction m with
  | zero =>
    intro E μ hμ hw hx _ _
    refine ⟨∅, Finset.empty_subset _, by simp, by simp, ?_⟩
    simp only [Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hw e he) (hx e he)
  | succ m ih =>
    intro E μ hμ hw hx hs hm
    have hne : E.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      simp at hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image E w hne
    set E' := E.filter (fun e => ¬ e.1 = e0.1) with hE'
    have hsub : E' ⊆ E := Finset.filter_subset _ _
    have hsplit : ∑ e ∈ E, x e = ∑ e ∈ E.filter (fun e => e.1 = e0.1), x e + ∑ e ∈ E', x e :=
      (Finset.sum_filter_add_sum_filter_not E (fun e => e.1 = e0.1) x).symm
    have hsplit2 : ∑ e ∈ E, x e * w e =
        ∑ e ∈ E.filter (fun e => e.1 = e0.1), x e * w e + ∑ e ∈ E', x e * w e :=
      (Finset.sum_filter_add_sum_filter_not E (fun e => e.1 = e0.1) (fun e => x e * w e)).symm
    have hsa := hs e0.1
    have hw0 : 0 ≤ w e0 := le_trans hμ (hw e0 he0)
    have hPa : (∑ e ∈ E.filter (fun e => e.1 = e0.1), x e) * w e0 ≤
        ∑ e ∈ E.filter (fun e => e.1 = e0.1), x e * w e := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e he => ?_
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      exact mul_le_mul_of_nonneg_left (hmin e heE) (hx e heE)
    have hm' : (m : ℝ) ≤ ∑ e ∈ E', x e := by
      push_cast at hm
      linarith
    obtain ⟨F', hF'sub, hF'card1, hF'card, hF'ineq⟩ := ih E' (w e0) hw0
      (fun e he => hmin e (hsub he)) (fun e he => hx e (hsub he))
      (fun a => le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hsub)
        (fun e he _ => hx e (Finset.mem_filter.mp he).1)) (hs a)) hm'
    have hnot : e0 ∉ F' := by
      intro h
      have := hF'sub h
      rw [hE', Finset.mem_filter] at this
      exact this.2 rfl
    refine ⟨insert e0 F', ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with h | h
      · rw [h]; exact he0
      · exact hsub (hF'sub h)
    · intro a
      by_cases ha : e0.1 = a
      · have : (insert e0 F').filter (fun e => e.1 = a) ⊆ {e0} := by
          intro e he
          rw [Finset.mem_filter, Finset.mem_insert] at he
          rcases he.1 with h | h
          · rw [h]; exact Finset.mem_singleton_self _
          · exfalso
            have := hF'sub h
            rw [hE', Finset.mem_filter] at this
            exact this.2 (he.2.trans ha.symm)
        exact le_trans (Finset.card_le_card this) (by simp)
      · rw [Finset.filter_insert, if_neg ha]
        exact hF'card1 a
    · rw [Finset.card_insert_of_notMem hnot, hF'card]
    · rw [Finset.sum_insert hnot, hsplit, hsplit2]
      push_cast
      have h1 : 0 ≤ w e0 - μ := sub_nonneg.mpr (hw e0 he0)
      have h2 : 0 ≤ (∑ e ∈ E.filter (fun e => e.1 = e0.1), x e) + (∑ e ∈ E', x e) - (m + 1) := by
        push_cast at hm
        linarith
      nlinarith [mul_nonneg h2 h1]

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx _ hs
  have hnn : 0 ≤ ∑ e ∈ E, x e := Finset.sum_nonneg hx
  obtain ⟨F, hF, h1, h2, h3⟩ := OMA.aux283401 w x (Nat.floor (∑ e ∈ E, x e)) E 0 le_rfl hw hx
    (fun a => (hs a).2) (Nat.floor_le hnn)
  refine ⟨F, hF, h1, h2, ?_⟩
  simpa using h3
