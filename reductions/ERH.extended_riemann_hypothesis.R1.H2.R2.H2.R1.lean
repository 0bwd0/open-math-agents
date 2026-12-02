import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2

-- Credit: @Oceanswave

/-!
# Grid-Free Disk Lower-Bound Reduction for Extended Riemann Hypothesis Taylor Certificates

`ERH.extended_riemann_hypothesis.R1.H2.R2.H2` asks for arbitrarily late Taylor truncations
`P l` (`l = (n + 1) ^ 2 + 2`) of the damped regularized Dedekind zeta function
`F(w) = (1 - w) ^ d * ((T w - 1) * ζ_K(T w))` together with an explicit lattice resolution `D > 0`
such that `1 / (n + 1) + 2 * B / D < ‖P l v‖` at every grid point `v = (j / D, k / D)` in the
closed disk `‖v‖ ≤ m / (m + 1)`, where `B = ∑_{j < l} ‖a_j‖ * j`.

This reduction eliminates the finite lattice discretization `(D, j, k, B, 2 * B / D)` and the
degenerate radius `m = 0` via compactness of closed disks in `ℂ`:
* `H1`: **Compactness Uniform-Margin & Archimedean Grid-Resolution Theorem** for complex
  polynomials: any polynomial whose modulus stays strictly above `t` on a closed disk `‖w‖ ≤ r`
  automatically admits a positive integer resolution `D` absorbing the derivative-sum margin
  `2 * B / D`.
* `H2`: **Grid-Free Continuous Disk Lower Bound** for `1 ≤ m`: existence of `n ≥ L` such that
  `1 / (n + 1) < ‖P ((n + 1) ^ 2 + 2) w‖` on the closed disk `‖w‖ ≤ m / (m + 1)`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1

/-- Compactness uniform-margin and Archimedean resolution theorem for complex polynomials on a
closed disk: strict lower bound `t < ‖P w‖` on `‖w‖ ≤ r` upgrades to `t + 2 * B / D < ‖P w‖`
for some `D > 0`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (l : ℕ) (r t : ℝ), 0 ≤ r →
    (∀ w : ℂ, ‖w‖ ≤ r → t < ‖∑ j ∈ Finset.range l, a j * w ^ j‖) →
    ∃ D : ℕ, 0 < D ∧
      ∀ w : ℂ, ‖w‖ ≤ r →
        t + 2 * (∑ j ∈ Finset.range l, ‖a j‖ * (j : ℝ)) / (D : ℝ) <
          ‖∑ j ∈ Finset.range l, a j * w ^ j‖

/-- Grid-free continuous disk lower bound for Taylor truncations of the regularized Dedekind
zeta function on `‖w‖ ≤ m / (m + 1)` with `1 ≤ m`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w) / (1 - w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1 - w) ^ d * ((T w - 1) * NumberField.dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let P := fun (l : ℕ) (w : ℂ) => ∑ j ∈ Finset.range l, a j * w ^ j
    ∀ m L : ℕ, 1 ≤ m → ∃ n : ℕ, L ≤ n ∧
      ∀ w : ℂ, ‖w‖ ≤ (m : ℝ) / ((m : ℝ) + 1) →
        1 / ((n : ℝ) + 1) < ‖P ((n + 1) ^ 2 + 2) w‖

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2]
  intro K _ _ m L
  let T : ℂ → ℂ := fun w => (2 + w) / (1 - w)
  let d : ℕ := Module.finrank ℚ K + 5
  let F : ℂ → ℂ := fun w => (1 - w) ^ d * ((T w - 1) * NumberField.dedekindZeta K (T w))
  let a : ℕ → ℂ := fun j => iteratedDeriv j F 0 / j.factorial
  let m' : ℕ := max m 1
  have hm_real : (m : ℝ) ≤ (m' : ℝ) := Nat.cast_le.mpr (le_max_left m 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm'1 : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
  have hm_le : (m : ℝ) / ((m : ℝ) + 1) ≤ (m' : ℝ) / ((m' : ℝ) + 1) := by
    rw [div_le_div_iff₀ hm1 hm'1]
    linarith
  obtain ⟨n, hLn, hcont⟩ := h2 K m' L (le_max_right m 1)
  obtain ⟨D, hD, hgrid⟩ :=
    h1 a ((n + 1) ^ 2 + 2) ((m' : ℝ) / ((m' : ℝ) + 1)) (1 / ((n : ℝ) + 1)) (by positivity) hcont
  exact ⟨n, D, hLn, hD, fun j _ k _ hv => hgrid _ (hv.trans hm_le)⟩

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1
