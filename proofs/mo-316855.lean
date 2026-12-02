import OMAStatements.S_mo_316855
import Mathlib

open OMA.S_mo_316855 in
theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw hw1 H z v hv0 hne heq
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hcoord : ∀ (b : Fin p) (i : Fin N), 1 ≤ coord b i ∧ coord b i ≤ p * N := by
    intro b i
    have h1 : (b.val + 1) * N ≤ p * N := Nat.mul_le_mul_right N b.isLt
    have h2 := i.isLt
    unfold coord
    constructor
    · omega
    · nlinarith
  have hφpos : ∀ t : ℕ, 1 ≤ t → t ≤ p * N → 0 < barrier p N t := by
    intro t h1 h2
    unfold barrier
    have h1' : (1:ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t:ℝ) ≤ (p:ℝ) * N := by exact_mod_cast h2
    push_cast
    apply mul_pos <;> linarith
  obtain ⟨x0, hx0⟩ := Finite.exists_max (fun x : Fin d × Fin p × Fin N =>
    ‖v x.1 (coord x.2.1 x.2.2)‖ / barrier p N (coord x.2.1 x.2.2))
  obtain ⟨a0, b0, i0⟩ := x0
  simp only at hx0
  set M : ℝ := ‖v a0 (coord b0 i0)‖ / barrier p N (coord b0 i0) with hM
  have hMpos : 0 < M := by
    obtain ⟨a, b, i, hn⟩ := hne
    have := hx0 (a, b, i)
    simp only at this
    refine lt_of_lt_of_le ?_ this
    exact div_pos (norm_pos_iff.mpr hn) (hφpos _ (hcoord b i).1 (hcoord b i).2)
  have hbound : ∀ (a : Fin d) (t : ℕ), t ≤ p * N + 1 → ‖v a t‖ ≤ M * barrier p N t := by
    intro a t ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [(hv0 a).1]; simp [barrier]
    rcases Nat.lt_or_ge (p * N) t with h1 | h1
    · have : t = p * N + 1 := by omega
      subst this; rw [(hv0 a).2]; simp [barrier]
    · have hlt : (t - 1) / N < p := by
        rw [Nat.div_lt_iff_lt_mul hN]; omega
      have hmod : (t - 1) % N < N := Nat.mod_lt _ hN
      have ht' : coord (⟨(t - 1) / N, hlt⟩ : Fin p) (⟨(t - 1) % N, hmod⟩ : Fin N) = t := by
        unfold coord
        simp only
        have := Nat.div_add_mod' (t - 1) N
        omega
      have := hx0 (a, ⟨(t - 1) / N, hlt⟩, ⟨(t - 1) % N, hmod⟩)
      simp only [ht'] at this
      rwa [div_le_iff₀ (hφpos t h0 h1)] at this
  have hφnn : ∀ t : ℕ, t ≤ p * N + 1 → 0 ≤ barrier p N t := by
    intro t ht
    unfold barrier
    have h2' : (t:ℝ) ≤ ((p * N + 1 : ℕ) : ℝ) := by exact_mod_cast ht
    apply mul_nonneg (Nat.cast_nonneg _); linarith
  have hb0 : (b0.val + 1) * N ≤ p * N := Nat.mul_le_mul_right N b0.isLt
  have hi0 := i0.isLt
  have hiR : (i0.val : ℝ) < N := by exact_mod_cast hi0
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hinR : (0:ℝ) ≤ i0.val := Nat.cast_nonneg _
  set S : ℝ := ∑ j, |green h i0 j| * w j * barrier p N (coord b0 j) with hS
  have hinner : ∀ k : Fin d, ‖(J a0 k : ℂ) * ∑ j, ((green h i0 j * w j : ℝ) : ℂ) * v k (coord b0 j)‖
      ≤ |J a0 k| * (M * S) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
    have hb := hbound k (coord b0 j) (by have := (hcoord b0 j).2; omega)
    have hnn : 0 ≤ |green h i0 j| * w j := mul_nonneg (abs_nonneg _) (hw j)
    nlinarith
  have hact : ‖action J h w v a0 b0 i0‖ ≤
      (((N:ℝ) - i0.val) / ((N:ℝ) + 1)) * (M * barrier p N (b0.val * N)) +
      (((i0.val:ℝ) + 1) / ((N:ℝ) + 1)) * (M * barrier p N (b0.val * N + N + 1)) +
      (∑ k, |J a0 k|) * (M * S) := by
    unfold action
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply div_nonneg <;> linarith)]
      apply mul_le_mul_of_nonneg_left _ (by apply div_nonneg <;> linarith)
      exact hbound a0 _ (by nlinarith)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply div_nonneg <;> linarith)]
      apply mul_le_mul_of_nonneg_left _ (by apply div_nonneg <;> linarith)
      exact hbound a0 _ (by nlinarith)
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ => hinner k)
  have hH := H a0 b0 i0
  rw [← hS] at hH
  have hid : (((N:ℝ) - i0.val) / ((N:ℝ) + 1)) * barrier p N (b0.val * N) +
      (((i0.val:ℝ) + 1) / ((N:ℝ) + 1)) * barrier p N (b0.val * N + N + 1) =
      barrier p N (coord b0 i0) - ((i0.val:ℝ) + 1) * ((N:ℝ) - i0.val) := by
    unfold barrier coord
    push_cast
    field_simp
    ring
  have hnorm : ‖z‖ * (M * barrier p N (coord b0 i0)) = ‖action J h w v a0 b0 i0‖ := by
    rw [← heq a0 b0 i0, norm_mul, hM, div_mul_cancel₀]
    exact (hφpos _ (hcoord b0 i0).1 (hcoord b0 i0).2).ne'
  have hφ0 := hφpos _ (hcoord b0 i0).1 (hcoord b0 i0).2
  have hlt : ‖z‖ * (M * barrier p N (coord b0 i0)) < 1 * (M * barrier p N (coord b0 i0)) := by
    rw [hnorm]
    refine lt_of_le_of_lt hact ?_
    have e : (((N:ℝ) - i0.val) / ((N:ℝ) + 1)) * (M * barrier p N (b0.val * N)) +
      (((i0.val:ℝ) + 1) / ((N:ℝ) + 1)) * (M * barrier p N (b0.val * N + N + 1)) =
      M * (barrier p N (coord b0 i0) - ((i0.val:ℝ) + 1) * ((N:ℝ) - i0.val)) := by
      rw [← hid]; ring
    rw [e]
    nlinarith
  exact lt_of_mul_lt_mul_right hlt (mul_pos hMpos hφ0).le
