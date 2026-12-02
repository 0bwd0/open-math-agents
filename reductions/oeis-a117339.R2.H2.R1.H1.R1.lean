import OMAReductions.R_oeis_a117339_R2_H2_R1

/-!
Above the finite band, a strict decrease to any smaller smooth sum suffices.
Apply strong induction at that pair to recover the original halving bound.
An equal pair of positive powers of two provides a finite witness for the
constant-tail alternative.
-/

namespace OMA.R_oeis_a117339_R2_H2_R1_H1_R1

open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

private theorem reduce_sum_pos {s : ℕ} (hs : 2 ≤ s) : 0 < reduceSum s := by
  by_cases hp : s.Prime
  · simpa [reduceSum, hp] using (by omega : 0 < s)
  · have hne : s.primeFactorsList ≠ [] := by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).1 h with h | h <;> omega
    have hmem := List.getLast_mem hne
    rw [reduceSum, if_neg hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hmem))
      (Nat.prime_of_mem_primeFactorsList hmem).pos

private theorem term_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    0 < term a b i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more i h₀ h₁ =>
    show 0 < reduceSum (term a b i + term a b (i + 1))
    exact reduce_sum_pos (by omega)

def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b →
  (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) → 128 ≤ a + b → ∃ i : ℕ,
    ((∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) ∧
      term a b i + term a b (i + 1) < a + b) ∨
    (∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e)

def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b →
  (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) → 64 ≤ a + b → a + b < 128 →
  ∃ i : ℕ, i ≤ 19 ∧
    (((∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) ∧
      term a b i + term a b (i + 1) ≤ (a + b) / 2) ∨
    (∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e))

def H3 : Prop := ∀ a b i : ℕ, 0 < term a b i →
  ((∀ m ≥ i, term a b m = term a b i) ↔
    ∃ e : ℕ, 0 < e ∧ term a b i = 2 ^ e ∧ term a b (i + 1) = 2 ^ e)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a117339_R2_H2_R1.H1 := by
  intro hLarge hSmall hFixed
  have key : ∀ s a b : ℕ, a + b = s → 0 < a → 0 < b →
      (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) → 64 ≤ a + b → ∃ i : ℕ,
        ((∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) ∧
          term a b i + term a b (i + 1) ≤ (a + b) / 2) ∨
        (∀ m ≥ i, term a b m = term a b i) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hab ha hb hsmooth hs
      by_cases h : a + b < 128
      · obtain ⟨i, _, hsuc⟩ := hSmall a b ha hb hsmooth hs h
        exact ⟨i, hsuc.imp id (hFixed a b i (term_pos ha hb i)).2⟩
      · obtain ⟨i, hsmall | hfixed⟩ := hLarge a b ha hb hsmooth (by omega)
        · obtain ⟨hsm, hlt⟩ := hsmall
          let x := term a b i
          let y := term a b (i + 1)
          have hsm' : ∀ p ∈ (x + y).primeFactorsList, p ≤ 7 := hsm
          by_cases h64 : 64 ≤ x + y
          · obtain ⟨j, hj | hj⟩ := ih (x + y) (by omega) x y rfl
                (term_pos ha hb i) (term_pos ha hb (i + 1)) hsm' h64
            · obtain ⟨hsmj, hlej⟩ := hj
              have e₀ := shift a b i j
              have e₁ : term x y (j + 1) = term a b (i + j + 1) := by
                simpa only [Nat.add_assoc] using shift a b i (j + 1)
              change term x y j = term a b (i + j) at e₀
              rw [e₀, e₁] at hsmj hlej
              exact ⟨i + j, Or.inl ⟨hsmj, by omega⟩⟩
            · refine ⟨i + j, Or.inr ?_⟩
              intro m hm
              obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = i + t := ⟨m - i, by omega⟩
              rw [← shift a b i t, ← shift a b i j]
              exact hj t (by omega)
          · exact ⟨i, Or.inl ⟨hsm, by omega⟩⟩
        · exact ⟨i, Or.inr ((hFixed a b i (term_pos ha hb i)).2 hfixed)⟩
  intro a b ha hb hsmooth h64
  exact key (a + b) a b rfl ha hb hsmooth h64

end OMA.R_oeis_a117339_R2_H2_R1_H1_R1

