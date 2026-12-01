import OMAStatements.S_mo_119025
import Mathlib

open Polynomial Matrix
noncomputable section
private def d (t : ℕ) : ℝ := (1 + 1 / ((t:ℝ)+1)) / 2
private def r (t : ℕ) : ℝ := d (t+1) / d t
private theorem dp (t : ℕ) : 0 < d t := by unfold d; positivity
private theorem rp (t : ℕ) : 0 < r t := div_pos (dp _) (dp _)
private theorem rl (t : ℕ) : r t < 1 := by
  rw [r, div_lt_one (dp _)]
  unfold d
  push_cast
  have h : 1 / ((t:ℝ)+1+1) < 1 / ((t:ℝ)+1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith
private theorem rmin (t : ℕ) : r 0 ≤ r t := by
  rw [r, r, le_div_iff₀ (dp _)]
  norm_num [d]
  field_simp
  nlinarith [sq_nonneg (t:ℝ), Nat.cast_nonneg (α := ℝ) t]
private def A (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+r t)/2, (1-r t)/2; (1-r t)/2, (1+r t)/2]
private def x (t : ℕ) : Fin 2 → ℝ := ![d t / 2, -(d t / 2)]

private theorem cp (t : ℕ) : ((A t).map (algebraMap ℝ ℂ)).charpoly = (X-1)*(X-C (r t : ℂ)) := by
  rw [Matrix.charpoly_fin_two]
  have ht : ((A t).map (algebraMap ℝ ℂ)).trace = 1 + (r t : ℂ) := by
    simp [Matrix.trace,Fin.sum_univ_two,A] <;> push_cast <;> ring
  have hd : ((A t).map (algebraMap ℝ ℂ)).det = (r t : ℂ) := by
    simp [Matrix.det_fin_two,A] <;> push_cast <;> ring
  rw [ht,hd,map_add,map_one] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119025.main) := by
  intro h
  obtain ⟨N,hN⟩ := h 1 (by decide)
  have pos (t : ℕ) (i j : Fin 2) : 0 < A t i j := by
    fin_cases i <;> fin_cases j <;> simp [A] <;> linarith [rp t,rl t]
  have bad := hN A (fun t _ => (r t : ℂ)) (r 0) x (fun t i j => (pos t i j).le) (by
    intro t i; fin_cases i <;> simp [A, Fin.sum_univ_two] <;> ring) (by
    intro t; exact ⟨1,by decide,by simpa using pos t⟩) (by
    intro t; simpa using cp t) (by intro t i; simpa [abs_of_pos (rp t)] using rl t) (by
    refine ⟨r, ?_, ⟨⟨0,rfl⟩, ?_⟩⟩
    · intro t
      simp [IsGreatest, upperBounds, abs_of_pos (rp t)]
    · rintro _ ⟨t,rfl⟩; exact rmin t) (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [x,d]) (by
    intro t; funext i
    have hh : r t * d t = d (t+1) := div_mul_cancel₀ _ (dp t).ne'
    fin_cases i <;> simp [x,A,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith) (1/4) (by norm_num) _ (le_refl _) 0 1
  let t := N (r 0) (1/4)
  change |d t / 2 - -(d t / 2)| ≤ 1/4 at bad
  have small := (abs_le.mp bad).2
  unfold d at small
  have pp : 0 < 1 / ((t:ℝ)+1) := by positivity
  linarith
