import Mathlib

/-!
# About the Stirling's approximation of the incomplete gamma function $|\gamma(a+ib, z)|$
[Source](https://mathoverflow.net/questions/263428)
-/

namespace OMA.S_mo_263428

/-- The lower incomplete gamma function $\gamma(s, z) = z^s \sum_{n=0}^{\infty} \frac{(-z)^n}{n!(s+n)}$,
which agrees with $\int_0^z t^{s-1} e^{-t}\,dt$ for $\operatorname{Re}(s) > 0$ and gives its
analytic continuation for $s \notin \{0, -1, -2, \dots\}$. -/
noncomputable def lowerIncompleteGamma (s z : ℂ) : ℂ :=
  z ^ s * ∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * (s + n))

/-- For any fixed $a, c, d \in \mathbb{R}$ with $c > 0$, as $|b| \to \infty$,
$$|\gamma(a + ib, c + id)| \sim \frac{(c^2 + d^2)^{a/2} e^{-c - b \arctan(d/c)}}{|b|}.$$ -/
theorem main :
    ∀ a c d : ℝ, 0 < c →
      Asymptotics.IsEquivalent (Filter.cocompact ℝ)
        (fun b : ℝ => ‖lowerIncompleteGamma (a + b * Complex.I) (c + d * Complex.I)‖)
        (fun b : ℝ =>
          (c ^ 2 + d ^ 2) ^ (a / 2) * Real.exp (-c - b * Real.arctan (d / c)) / |b|) := by
  sorry

end OMA.S_mo_263428
