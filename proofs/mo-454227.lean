import OMAStatements.S_mo_454227
import Mathlib

private theorem obstruction (a b u v : ℚ) (h₀ : u + v = 2)
    (h₁ : u*a + v*b = 0) (h₂ : u*a^2 + v*b^2 = 2/3)
    (h₃ : u*a^3 + v*b^3 = 0) : False := by
  have hp : a*b = -1/3 := by
    linear_combination -(a*b*h₀ - (a+b)*h₁ + h₂)/2
  have hs : a+b = 0 := by
    linear_combination (-3/2:ℚ) * (-a*b*h₁ + (a+b)*h₂ - h₃)
  have he : (3*a)^2 = (3:ℚ) := by nlinarith [congrArg (fun z : ℚ => a*z) hs]
  have hs' : IsSquare ((3:ℕ) : ℚ) := ⟨3*a, by norm_num; nlinarith⟩
  exact (Nat.prime_three.prime.irreducible.not_isSquare) (Rat.isSquare_natCast_iff.mp hs')

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro h
  obtain ⟨m, hm, hb, x, w, -, H⟩ := h 3 (by decide) (-1) 1 (by norm_num)
  have M (k : ℕ) (hk : k ≤ 3) := H (Polynomial.X ^ k) (by simpa using hk)
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval_pow, Polynomial.eval_X, integral_pow] at M
  have N (k : ℕ) (hk : k ≤ 3) : (∑ i, w i * (x i)^k) = (1^(k+1) - (-1)^(k+1)) / ((k:ℚ)+1) := by
    exact_mod_cast (M k hk).symm
  have h0 := N 0 (by decide)
  have h1 := N 1 (by decide)
  have h2 := N 2 (by decide)
  have h3 := N 3 (by decide)
  norm_num at hb
  interval_cases m
  · apply obstruction (x 0) 0 (w 0) 0 <;> norm_num [Fin.sum_univ_one] at h0 h1 h2 h3 ⊢ <;> assumption
  · apply obstruction (x 0) (x 1) (w 0) (w 1) <;> norm_num [Fin.sum_univ_two] at h0 h1 h2 h3 ⊢ <;> assumption
