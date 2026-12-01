import OMAStatements.S_mo_356892
import Mathlib

open OMA.S_mo_356892 Filter

private def sweeps (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => sweeps b n + (if b n then 2 else 1)

private theorem count_ge (b : ℕ → Bool) (n : ℕ) : n ≤ sweeps b n := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : b n <;> simp [sweeps, h] <;> omega

private theorem run_eq {X : Type} (f : X → X) (x : X) (b : ℕ → Bool) (n : ℕ) :
    run f x b n = f^[sweeps b n] x := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : b n <;> simp [run, sweeps, h, ih, Function.iterate_succ_apply']

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  constructor
  · intro X _ _ _ K f hf x b
    refine ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, ?_⟩
    rw [funext (run_eq f x b)]
    have h : Tendsto (sweeps b) atTop atTop := tendsto_atTop_mono (count_ge b) tendsto_id
    exact (hf.tendsto_iterate_fixedPoint x).comp h
  · let f : ℝ → ℝ := fun x => (1/2) * x
    refine ⟨1/2, f, 1, ⟨by norm_num, ?_⟩, by norm_num [f], ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro a b
      norm_num [f, Real.dist_eq, ← mul_sub, abs_mul]
    · intro b n
      have pos : 0 < run f 1 b n := by
        induction n with
        | zero => norm_num [run]
        | succ n ih => cases h : b n <;> simp [run, h, f] <;> linarith
      dsimp [f] at *
      linarith
