import Mathlib

/-!
# The prime congruences attached to the congruent-number curve

Source: https://mathoverflow.net/questions/505998

The third displayed congruence in the question contains `x² - n²x`.
Divisibility by the signed integer `s - 3x` expresses congruence modulo
its absolute value. Both signs of `s` are allowed. Each row below refers
to a fixed triple in the question and lists all its solutions over all primes.
The question gives no fixed triple for its final observation about n = 17.
-/

namespace OMA.S_mo_505998

def fits (n x k : ℤ) (p : ℕ) (s : ℤ) : Prop :=
  x ≠ 0 ∧ x ≠ n ∧ x ≠ -n ∧ Nat.Prime p ∧
  (p : ℤ) ∣ k^2 - 64*(x^3 - n^2*x) ∧
  s^2 = k*p + 4*n^2 - 3*x^2 ∧
  s-3*x ∣ k^2 - 64*(x^2 - n^2*x)

structure Row where
  n : ℤ
  x : ℤ
  k : ℤ
  solutions : List (ℕ × ℤ)

def rows : List Row := [
  ⟨5, -4, 48, [(3,-14)]⟩,
  ⟨6, -2, 64, [(3,-18), (3,18)]⟩,
  ⟨6, 12, 288, [(3,24), (19,72)]⟩,
  ⟨6, 18, 576, [(2,-18), (2,18), (3,30), (29,126), (47,-162),
    (47,162), (857,702), (2837,1278), (6203,1890), (22727,-3618)]⟩,
  ⟨34, -2, 384, []⟩,
  ⟨41, -9, 960, []⟩,
  ⟨65, -16, 2016, []⟩,
  ⟨65, -25, 2400, [(569,1175), (619,1225)]⟩]

theorem main :
    (∀ n x k : ℤ, 0 < n → ∃ bound : ℕ,
      ∀ (p : ℕ) (s : ℤ), fits n x k p s → p ≤ bound) ∧
    (∀ n x k : ℤ, x ≠ 0 → x ≠ n → x ≠ -n → k^2 = 64*(x^3-n^2*x) →
      ∀ (p : ℕ) (s : ℤ), fits n x k p s ↔
        p.Prime ∧ ∃ d : ℤ, d ∣ 64*x^2*(x-1) ∧
          s = 3*x+d ∧ k*p = (3*x+d)^2-4*n^2+3*x^2) ∧
    (∀ r ∈ rows,
      (∃ y : ℤ, r.k = 8*y ∧ y^2 = r.x^3-r.n^2*r.x) ∧
      ∀ (p : ℕ) (s : ℤ), fits r.n r.x r.k p s ↔ (p,s) ∈ r.solutions) := by
  sorry

end OMA.S_mo_505998

