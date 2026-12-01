import Mathlib

/-!
# Is this observation about the Borel Hierarchy trivial?
[Source](https://mathoverflow.net/questions/66390)
-/

namespace OMA.S_mo_66390

/-- Baire space `ℕ → ℕ` equipped with the product of discrete topologies. -/
abbrev BaireSpace : Type := ℕ → ℕ

/-- The boldface Borel pointclass `Σ⁰_n` on Baire space for `n ≥ 1`. -/
def IsSigma : ℕ → Set BaireSpace → Prop
  | 0, _ => False
  | 1, s => IsOpen s
  | n + 2, s => ∃ f : ℕ → Set BaireSpace, (∀ k, IsSigma (n + 1) (f k)ᶜ) ∧ s = ⋃ k, f k

/-- The boldface Borel pointclass `Π⁰_n` on Baire space: complements of `Σ⁰_n` sets. -/
def IsPi (n : ℕ) (s : Set BaireSpace) : Prop :=
  IsSigma n sᶜ

/-- The boldface ambiguous Borel pointclass `Δ⁰_n = Σ⁰_n ∩ Π⁰_n` on Baire space. -/
def IsDelta (n : ℕ) (s : Set BaireSpace) : Prop :=
  IsSigma n s ∧ IsPi n s

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (S : Set BaireSpace) (X Y : ℕ → ℕ → Set BaireSpace),
      (∀ i j, IsDelta n (X i j)) →
      (∀ i j, IsDelta n (Y i j)) →
      S = ⋃ i, ⋂ j, X i j →
      S = ⋂ i, ⋃ j, Y i j →
      ∃ Z : ℕ → ℕ → Set BaireSpace,
        (∀ i j, IsDelta n (Z i j)) ∧
        S = ⋃ i, ⋂ j, Z i j ∧
        S = ⋂ i, ⋃ j, Z i j := by
  sorry

end OMA.S_mo_66390
