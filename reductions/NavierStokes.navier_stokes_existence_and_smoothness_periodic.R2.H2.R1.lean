import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib.Tactic

/-!
# Reduction to Compact Fundamental Torus Cube [0, 1]³

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces the global-in-space uniform velocity bound
`OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2` on `ℝ³ × [0, T)`
to the corresponding uniform bound on the compact fundamental period cube `[0, 1]³ × [0, T)`
by shifting arbitrary spatial coordinates `x ∈ ℝ³` via the integer lattice `ℤ³`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

def UnitCube : Set ℝ³ :=
  {x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}

def H1 : Prop :=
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
      ∃ M : ℝ, ∀ y ∈ UnitCube, ∀ t ∈ Ico 0 T, ‖v y t‖ ≤ M

lemma single_coord_eq (i j : Fin 3) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ3) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | zero =>
      simp only [Int.cast_zero]
      have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : ℝ³) := by
        ext j; rw [single_coord_eq]; simp
      rw [h0, add_zero]
  | succ k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℤ) : ℝ)) =
          (x + EuclideanSpace.single i ((k : ℤ) : ℝ)) + EuclideanSpace.single i 1 := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      rw [hstep, hf, ih]
  | pred k ih =>
      have hstep : (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i (((-k : ℤ) : ℝ)) := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ UnitCube, f x = f y := by
  let y : ℝ³ := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => Int.fract (x i))
  have hy_coord : ∀ i : Fin 3, y i = Int.fract (x i) := fun _ => rfl
  have hy_mem : y ∈ UnitCube := by
    intro i
    rw [hy_coord i]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    ext i
    simp only [PiLp.add_apply, hy_coord, single_coord_eq]
    fin_cases i <;> norm_num
  rw [h0]
  rw [isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

theorem main :
    H1 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro h1 u₀ hu₀ T hT v p hsol
  obtain ⟨M, hM⟩ := h1 u₀ hu₀ T hT v p hsol
  refine ⟨M, fun x t ht => ?_⟩
  have hper : IsOnePeriodic (v · t) := hsol.2.2.2.2.2.1 t ht
  obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep hper x
  rw [hxy]
  exact hM y hy t ht

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1
