import Mathlib

/-! # Probability estimates for pairwise majority votes
https://mathoverflow.net/questions/26166

Use a uniformly chosen latent ranking. In each trial copy it with probability
`e`, and otherwise draw a fresh uniform permutation. Thus even conditionally
the ranking law can be made arbitrarily close to uniform. -/
namespace OMA.S_mo_26166
abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def law {n} (e : ℝ) (r s : Rank n) : ℝ :=
  (1-e) / Fintype.card (Rank n) + if s = r then e else 0
noncomputable def win {n} (e : ℝ) (r : Rank n) (i j : Fin n) : ℝ :=
  if r i < r j then (1+e)/2 else (1-e)/2
noncomputable def likelihood {n} (e : ℝ) (r : Rank n) (W : Fin n → Fin n → ℕ) : ℝ :=
  ∏ i, ∏ j, win e r i j ^ W i j
noncomputable def predict {n} (e : ℝ) (W : Fin n → Fin n → ℕ) (i j : Fin n) : ℝ :=
  if i = j then 1/2 else
  (∑ r : Rank n, likelihood e r W * win e r i j) / ∑ r : Rank n, likelihood e r W
noncomputable def observations {n} (a b c : Fin n) (m u k v : ℕ) (i j : Fin n) : ℕ :=
  (if i = a ∧ j = b then m else 0) + (if i = b ∧ j = a then u else 0) +
  (if i = b ∧ j = c then k else 0) + (if i = c ∧ j = b then v else 0)

theorem main : ∀ (n : ℕ) (e : ℝ), 0 < e → e < 1 →
    (∀ (r : Rank n) (i j : Fin n), i ≠ j →
      (∑ s : Rank n, if s i < s j then law e r s else 0) = win e r i j) ∧
    (∀ (a b c : Fin n), a < b → b < c → ∀ (m u k v : ℕ), u < m → v < k →
      1/2 < predict e (observations a b c m u k v) a c) := by sorry
end OMA.S_mo_26166
