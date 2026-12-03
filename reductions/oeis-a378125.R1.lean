import OMAStatements.S_oeis_a378125

/-!
The first two steps concern the Somos-4 model and an explicit rational point.
The third holds for any integral Weierstrass model: its displayed expression
is the abscissa on an integral short model. Nagell–Lutz then gives infinite
order, and the rank-zero theorem of Gross–Zagier and Kolyvagin implies
central vanishing. The analytic continuation comes from modularity over ℚ.
-/
namespace OMA.R_oeis_a378125_R1
open OMA.S_oeis_a378125

def H1 : Prop := ∀ m : ℤ, (0 < m ∨ m < -1) → (curve m).Δ ≠ 0

def H2 : Prop := ∀ m : ℤ, (0 < m ∨ m < -1) → ∃ x y : ℚ,
  y ^ 2 + (((m : ℚ) + 1) * x + 1) * y = x * (x + 1) ^ 2 ∧
  (36 * x + 3 * (((m : ℚ) + 1) ^ 2 + 8)).den ≠ 1

def H3 : Prop := ∀ a b c d e : ℤ,
  let W : WeierstrassCurve ℚ := ⟨a, b, c, d, e⟩
  W.Δ ≠ 0 → ∀ x y : ℚ,
    y ^ 2 + ((a : ℚ) * x + c) * y = x ^ 3 + b * x ^ 2 + d * x + e →
    (36 * x + 3 * W.b₂).den ≠ 1 → CentralZero W

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a378125.main := by
  intro hn hp hz m hm
  obtain ⟨x, y, he, hd⟩ := hp m hm
  have eqn : y ^ 2 + (((m : ℚ) + 1) * x + 1) * y = x ^ 3 + 2 * x ^ 2 + 1 * x + 0 := by
    rw [he]
    ring
  have h := hz (m+1) 2 1 1 0
  push_cast at h
  apply h (hn m hm) x y
  · simpa using eqn
  · norm_num [WeierstrassCurve.b₂]
    exact hd

end OMA.R_oeis_a378125_R1
