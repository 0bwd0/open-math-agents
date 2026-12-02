import OMAStatements.S_arxiv_2011_07582
import Mathlib

open OMA.S_arxiv_2011_07582 in
theorem OMA.S281_fiber_cons {n M : ℕ} (a : Fin M) (g : Fin n → Fin M) (y : Fin M) :
    (fiber (Fin.cons a g : Fin (n + 1) → Fin M) y).card = (if a = y then 1 else 0) + (fiber g y).card := by
  unfold fiber
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

open OMA.S_arxiv_2011_07582 in
theorem OMA.S281_count (M : ℕ) (y : Fin M) : ∀ n k : ℕ,
    (∑ f : Fin n → Fin M, if (fiber f y).card = k then 1 else 0) = n.choose k * (M - 1) ^ (n - k) := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k <;> simp [fiber]
  | succ n ih =>
    intro k
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin M)).sum_comp, Fintype.sum_prod_type]
    have hc : ∀ (a : Fin M) (g : Fin n → Fin M),
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin M)) (a, g) = Fin.cons a g := fun _ _ => rfl
    simp only [hc, OMA.S281_fiber_cons]
    have hsplit : ∀ F : Fin M → ℕ, (∑ a : Fin M, F a) = F y + ∑ a ∈ Finset.univ.erase y, F a := by
      intro F
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    rw [hsplit]
    have hrest : (∑ a ∈ Finset.univ.erase y, ∑ g : Fin n → Fin M,
        (if (if a = y then 1 else 0) + (fiber g y).card = k then 1 else 0))
        = (M - 1) * (n.choose k * (M - 1) ^ (n - k)) := by
      rw [Finset.sum_congr rfl (g := fun _ => n.choose k * (M - 1) ^ (n - k))]
      · simp [Finset.card_erase_of_mem]
      · intro a ha
        rw [if_neg (Finset.ne_of_mem_erase ha)]
        simp only [zero_add]
        exact ih k
    rw [hrest]
    simp only [if_true]
    rcases k with _ | j
    · have : ∀ g : Fin n → Fin M, ¬ (1 + (fiber g y).card = 0) := fun g => by omega
      simp only [this, if_false, Finset.sum_const_zero, zero_add, Nat.choose_zero_right]
      simp [pow_succ]
      ring
    · have : ∀ g : Fin n → Fin M, (1 + (fiber g y).card = j + 1) ↔ ((fiber g y).card = j) :=
        fun g => by omega
      simp only [this]
      rw [ih j]
      rcases Nat.lt_or_ge j n with hj | hj
      · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
        rw [Nat.choose_succ_succ]
        have e1 : j + 1 + d + 1 - (j + 1) = d + 1 := by omega
        have e2 : j + 1 + d - j = d + 1 := by omega
        have e3 : j + 1 + d - (j + 1) = d := by omega
        rw [e1, e2, e3, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.choose_succ_succ,
          Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
        have e1 : n + 1 - (j + 1) = n - j := by omega
        rw [e1]
        ring

open OMA.S_arxiv_2011_07582 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07582.main := by
  intro n M k s hs
  have hsum : (∑ f : Fin n → Fin M, observed f s k : ℕ) = s.card * (n.choose k * (M - 1) ^ (n - k)) := by
    unfold observed
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => n.choose k * (M - 1) ^ (n - k))]
    · simp
    · intro y _
      exact OMA.S281_count M y n k
  obtain ⟨y0, _⟩ := hs
  have hM : (M : ℚ) ≠ 0 := by
    have : 0 < M := Fin.pos y0
    exact_mod_cast this.ne'
  have hc : (s.card : ℚ) ≠ 0 := by
    have : 0 < s.card := Finset.card_pos.mpr ⟨y0, by assumption⟩
    exact_mod_cast this.ne'
  rw [hsum]
  push_cast [Nat.cast_mul, Nat.cast_pow]
  field_simp
