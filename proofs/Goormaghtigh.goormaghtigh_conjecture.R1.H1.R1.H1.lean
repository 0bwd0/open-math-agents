import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
import Mathlib

/-!
Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction
Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.

Assume the only solutions of `(x² + x + 1)(y - 1) + 1 = y^(2k+5)` with `2 ≤ y < x` have `x = 5` or
`x = 90`. If `x ≠ y` are at least `2`, `n ≥ 3` is odd and `1 + x + x² = 1 + y + ... + y^(n-1)`, then
`1 + x + x²` is `31` or `8191`.

Proof. If `n = 3` then `1 + x + x² = 1 + y + y²` forces `x = y`. So `n ≥ 5` and `n = 2k + 5`. If
`x ≤ y`, the right side is at least `1 + y + y² + y³ > 1 + x + x²`; so `y < x`. Multiplying the
geometric sum by `y - 1` gives `(x² + x + 1)(y - 1) + 1 = y^n`, and the hypothesis gives `x = 5` or
`x = 90`, that is `1 + x + x² = 31` or `8191`.
-/

namespace OMA.GoormaghtighR1H1R1H1Proof

theorem repunit_three (x : ℕ) : Goormaghtigh.repunit x 3 = 1 + x + x ^ 2 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]

theorem repunit_four_le (y n : ℕ) (hn : 4 ≤ n) :
    1 + y + y ^ 2 + y ^ 3 ≤ Goormaghtigh.repunit y n := by
  have h : Goormaghtigh.repunit y 4 = 1 + y + y ^ 2 + y ^ 3 := by
    simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  rw [← h]
  unfold Goormaghtigh.repunit
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hn)

/-- `(1 + y + ... + y^(n-1)) * (y - 1) + 1 = y^n` for `y ≥ 1`. -/
theorem repunit_mul (y n : ℕ) (hy : 1 ≤ y) :
    Goormaghtigh.repunit y n * (y - 1) + 1 = y ^ n := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact geom_sum_mul_add z n

end OMA.GoormaghtighR1H1R1H1Proof

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro h x y n hx hy hxy hn hodd heq
  rw [OMA.GoormaghtighR1H1R1H1Proof.repunit_three] at heq ⊢
  -- n ≠ 3
  have hn3 : n ≠ 3 := by
    rintro rfl
    rw [OMA.GoormaghtighR1H1R1H1Proof.repunit_three] at heq
    apply hxy
    rcases Nat.lt_trichotomy x y with hlt | heq' | hgt
    · nlinarith
    · exact heq'
    · nlinarith
  obtain ⟨t, rfl⟩ := hodd
  have ht : 2 ≤ t := by omega
  -- y < x
  have hyx : y < x := by
    by_contra hle
    have hle : x ≤ y := Nat.le_of_not_lt hle
    have h4 := OMA.GoormaghtighR1H1R1H1Proof.repunit_four_le y (2 * t + 1) (by omega)
    have hy3 : 0 < y ^ 3 := by positivity
    nlinarith
  have hkey := OMA.GoormaghtighR1H1R1H1Proof.repunit_mul y (2 * t + 1) (by omega)
  rw [← heq] at hkey
  have hk : (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * (t - 2) + 5) := by
    have he : 2 * (t - 2) + 5 = 2 * t + 1 := by omega
    rw [he, ← hkey]
    ring
  rcases h x y (t - 2) hy hyx hk with rfl | rfl
  · left; norm_num
  · right; norm_num
