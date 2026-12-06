import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib.Tactic

/-!
# Reduction to Compact Fundamental Cube [0, 1]³ & Sobolev H² Energy Bound

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2`
(uniform velocity bound on `ℝ³ × [0, T)`) to two modular analytical conditions on the
compact fundamental period cube `[0, 1]³`:
1. `H1`: Sobolev embedding `H²([0, 1]³) ↪ L∞([0, 1]³)` for smooth 1-periodic vector fields.
2. `H2`: Uniform a priori `H²` energy bound on `[0, 1]³ × [0, T)` for smooth divergence-free
   1-periodic solutions at unit viscosity (`ν = 1`).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

def H1 : Prop :=
  ∃ C_sob : ℝ, 0 ≤ C_sob ∧
    ∀ w : ℝ³ → ℝ³, ContDiff ℝ ∞ w → IsOnePeriodic w →
      ∀ y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
        ‖w y‖ ≤ C_sob * ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖w x‖ ^ 2 + ‖fderiv ℝ w x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 w x‖ ^ 2)

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E_max : ℝ, 0 ≤ E_max ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖v x t‖ ^ 2 + ‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) ≤ E_max

lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | hz =>
      have h0 : EuclideanSpace.single i (0 : ℝ) = 0 := by
        ext j; simp [EuclideanSpace.single_apply]
      rw [h0, add_zero]
  | hp k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℕ) : ℝ)) =
          (x + EuclideanSpace.single i (k : ℝ)) + EuclideanSpace.single i 1 := by
        ext j
        simp only [PiLp.add_apply, EuclideanSpace.single_apply, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      rw [hstep, hf, ih]
  | hn k ih =>
      have hstep : (x + EuclideanSpace.single i ((-((k + 1 : ℕ) : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i ((-((k : ℕ) : ℤ) : ℝ)) := by
        ext j
        simp only [PiLp.add_apply, EuclideanSpace.single_apply, Int.cast_neg, Int.cast_natCast,
          Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i ((-((k + 1 : ℕ) : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), f x = f y := by
  let y : ℝ³ := x - EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) -
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) - EuclideanSpace.single 2 (⌊x 2⌋ : ℝ)
  have hy_mem : y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    intro i
    fin_cases i
    · have hc : y 0 = Int.fract (x 0) := by
        simp [y, EuclideanSpace.single_apply, Int.fract]
      rw [hc]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · have hc : y 1 = Int.fract (x 1) := by
        simp [y, EuclideanSpace.single_apply, Int.fract]
      rw [hc]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · have hc : y 2 = Int.fract (x 2) := by
        simp [y, EuclideanSpace.single_apply, Int.fract]
      rw [hc]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    simp [y]
  rw [h0]
  rw [isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

lemma slice_x_Ico {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro ⟨C_sob, hC_nn, hsob⟩ h2 u₀ hu₀ T hT v p hsol
  obtain ⟨E_max, hE_nn, henergy⟩ := h2 u₀ hu₀ T hT v p hsol
  refine ⟨C_sob * E_max, fun x t ht => ?_⟩
  have hper : IsOnePeriodic (v · t) := hsol.2.2.2.2.2.1 t ht
  obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep hper x
  rw [hxy]
  have hsmooth : ContDiff ℝ ∞ (v · t) := slice_x_Ico hsol.2.2.2.1 ht
  have h1_bound := hsob (v · t) hsmooth hper y hy
  have h2_bound := henergy t ht
  exact h1_bound.trans (mul_le_mul_of_nonneg_left h2_bound hC_nn)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1
