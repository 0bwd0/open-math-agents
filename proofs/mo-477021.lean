import OMAStatements.S_mo_477021
import Mathlib

namespace OMA.W28

lemma absbound (x δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ x) (h2 : δ ≤ 1 - x) (J : ℤ) : δ ≤ |x + J| := by
  rcases le_or_gt 0 J with hJ | hJ
  · have : (0 : ℝ) ≤ J := by exact_mod_cast hJ
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (J : ℝ) ≤ -1 := by exact_mod_cast (show J ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

lemma exists_delta (n : ℕ) (x : Fin n → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k, x k = 0 ∨ x k = 1 ∨ (δ ≤ x k ∧ δ ≤ 1 - x k) := by
  have : ∀ k, ∃ d : ℝ, 0 < d ∧ (x k = 0 ∨ x k = 1 ∨ (d ≤ x k ∧ d ≤ 1 - x k)) := by
    intro k
    obtain ⟨h0, h1⟩ := hx k
    rcases h0.lt_or_eq with h0 | h0
    · rcases h1.lt_or_eq with h1 | h1
      · exact ⟨min (x k) (1 - x k), lt_min h0 (by linarith),
          Or.inr (Or.inr ⟨min_le_left _ _, min_le_right _ _⟩)⟩
      · exact ⟨1, one_pos, Or.inr (Or.inl h1)⟩
    · exact ⟨1, one_pos, Or.inl h0.symm⟩
  choose d hd using this
  let S : Finset ℝ := insert 1 (Finset.univ.image d)
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun k => ?_⟩
  · have hm := S.min'_mem hne
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      rw [← hk]; exact (hd k).1
  · have hle : S.min' hne ≤ d k :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rcases (hd k).2 with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hle.trans h1, hle.trans h2⟩)

end OMA.W28

open OMA.W28 in
theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  intro n x hx
  obtain ⟨δ, hδ, hδ1, hxδ⟩ := exists_delta n x hx
  let y : ℕ → (Fin n → ℝ) := fun j k => Int.fract ((j : ℝ) * x k)
  have hy : ∀ j, y j ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro j
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    simp only [y, Real.norm_eq_abs]
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hy
  obtain ⟨j0, hj0⟩ := Metric.tendsto_atTop.1 hlim (δ / 4) (by linarith)
  have hcomp : ∀ j, j0 ≤ j → ∀ k, |y (φ j) k - a k| < δ / 4 := by
    intro j hj k
    have := (dist_le_pi_dist (y (φ j)) a k).trans_lt (hj0 j hj)
    rwa [Real.dist_eq] at this
  refine ⟨δ / 4, by linarith, ?_⟩
  let f : ℕ → ℕ := fun i => φ (j0 + 1 + i) - φ j0 + 1
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro i i' h
    simp only [f] at h
    have h1 := hφ.monotone (show j0 ≤ j0 + 1 + i by omega)
    have h2 := hφ.monotone (show j0 ≤ j0 + 1 + i' by omega)
    have : φ (j0 + 1 + i) = φ (j0 + 1 + i') := by omega
    have := hφ.injective this
    omega
  · intro i
    set j := j0 + 1 + i with hj
    have hle : φ j0 ≤ φ j := hφ.monotone (by omega)
    refine ⟨by simp [f], ?_⟩
    intro k l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
    have hLpos : (0 : ℝ) < (f i : ℝ) := by simp only [f]; positivity
    have hLcast : (f i : ℝ) = ((φ j : ℝ) - (φ j0 : ℝ)) + 1 := by
      show ((φ j - φ j0 + 1 : ℕ) : ℝ) = _
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
    have key : δ / 4 ≤ |(f i : ℝ) * x k - l| := by
      rcases hxδ k with h0 | h1 | ⟨h1, h2⟩
      · rw [h0, mul_zero, zero_sub, abs_neg]
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        rw [abs_of_pos (by linarith)]; linarith
      · have hl2' : l + 1 ≤ f i := by omega
        have : (l : ℝ) + 1 ≤ f i := by exact_mod_cast hl2'
        rw [h1, mul_one, abs_of_pos (by linarith)]; linarith
      · have e1 := Int.floor_add_fract ((φ j : ℝ) * x k)
        have e2 := Int.floor_add_fract ((φ j0 : ℝ) * x k)
        have c1 := hcomp j (by omega) k
        have c2 := hcomp j0 le_rfl k
        simp only [y] at c1 c2
        set M : ℤ := ⌊(φ j : ℝ) * x k⌋ - ⌊(φ j0 : ℝ) * x k⌋ - l with hM
        have hab := absbound (x k) δ hδ h1 h2 M
        have hexp : (f i : ℝ) * x k - l = (x k + M) +
            (Int.fract ((φ j : ℝ) * x k) - Int.fract ((φ j0 : ℝ) * x k)) := by
          rw [hLcast, hM]; push_cast; linarith
        rw [hexp]
        have := abs_sub_abs_le_abs_sub (x k + M)
          (-(Int.fract ((φ j : ℝ) * x k) - Int.fract ((φ j0 : ℝ) * x k)))
        rw [sub_neg_eq_add, abs_neg] at this
        have h3 : |Int.fract ((φ j : ℝ) * x k) - Int.fract ((φ j0 : ℝ) * x k)| < δ / 2 := by
          have := abs_sub_le (Int.fract ((φ j : ℝ) * x k)) (a k) (Int.fract ((φ j0 : ℝ) * x k))
          rw [abs_sub_comm (a k)] at this
          linarith
        linarith
    have : x k - (l : ℝ) / (f i : ℝ) = ((f i : ℝ) * x k - l) / (f i : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hLpos]
    exact div_le_div_of_nonneg_right key hLpos.le
