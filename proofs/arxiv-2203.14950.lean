import OMAStatements.S_arxiv_2203_14950
import Mathlib

namespace W287D
open OMA.S_arxiv_2203_14950

theorem hl {ι : Type} [Fintype ι] (K u v : ι → ℝ) (hK : ∀ k, 0 ≤ K k) (hu : ∀ k, 0 < u k)
    (hv : ∀ k, 0 < v k) (θ C D T : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : ∑ k, K k * u k ≤ C * T) (hy : ∑ k, K k * v k ≤ D * T) :
    ∑ k, K k * (u k ^ θ * v k ^ (1 - θ)) ≤ C ^ θ * D ^ (1 - θ) * T := by
  rcases hC.lt_or_eq with hC' | hC'
  · rcases hD.lt_or_eq with hD' | hD'
    · set c0 := C ^ θ * D ^ (1 - θ) with hc0
      have hc0p : 0 < c0 := by positivity
      have pt : ∀ k, K k * (u k ^ θ * v k ^ (1 - θ)) ≤
          K k * (c0 * (θ * (u k / C) + (1 - θ) * (v k / D))) := by
        intro k
        apply mul_le_mul_of_nonneg_left _ (hK k)
        have e : u k ^ θ * v k ^ (1 - θ) = c0 * ((u k / C) ^ θ * (v k / D) ^ (1 - θ)) := by
          rw [Real.div_rpow (hu k).le hC'.le, Real.div_rpow (hv k).le hD'.le, hc0]
          have : 0 < C ^ θ := by positivity
          have : 0 < D ^ (1 - θ) := Real.rpow_pos_of_pos hD' _
          field_simp
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hc0p.le
        exact Real.geom_mean_le_arith_mean2_weighted h0.le (by linarith)
          (div_pos (hu k) hC').le (div_pos (hv k) hD').le (by ring)
      refine le_trans (Finset.sum_le_sum fun k _ => pt k) ?_
      have e : ∑ k, K k * (c0 * (θ * (u k / C) + (1 - θ) * (v k / D))) =
          c0 * (θ / C * ∑ k, K k * u k + (1 - θ) / D * ∑ k, K k * v k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
      rw [e]
      have a1 : θ / C * ∑ k, K k * u k ≤ θ * T := by
        calc θ / C * ∑ k, K k * u k ≤ θ / C * (C * T) :=
              mul_le_mul_of_nonneg_left hx (div_pos h0 hC').le
          _ = θ * T := by field_simp
      have a2 : (1 - θ) / D * ∑ k, K k * v k ≤ (1 - θ) * T := by
        calc (1 - θ) / D * ∑ k, K k * v k ≤ (1 - θ) / D * (D * T) :=
              mul_le_mul_of_nonneg_left hy (div_pos (by linarith) hD').le
          _ = (1 - θ) * T := by field_simp
      nlinarith
    · subst hD'
      have hz : ∀ k, K k * v k = 0 := by
        have hs : ∑ k, K k * v k = 0 := by
          apply le_antisymm (by linarith)
          exact Finset.sum_nonneg fun k _ => mul_nonneg (hK k) (hv k).le
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hK k) (hv k).le)).mp hs k
          (Finset.mem_univ k)
      have : ∀ k, K k * (u k ^ θ * v k ^ (1 - θ)) = 0 := by
        intro k
        rcases mul_eq_zero.mp (hz k) with h | h
        · rw [h, zero_mul]
        · exact absurd h (hv k).ne'
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_const_zero,
        Real.zero_rpow (by linarith), mul_zero, zero_mul]
  · subst hC'
    have hz : ∀ k, K k * u k = 0 := by
      have hs : ∑ k, K k * u k = 0 := by
        apply le_antisymm (by linarith)
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hK k) (hu k).le
      intro k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hK k) (hu k).le)).mp hs k
        (Finset.mem_univ k)
    have : ∀ k, K k * (u k ^ θ * v k ^ (1 - θ)) = 0 := by
      intro k
      rcases mul_eq_zero.mp (hz k) with h | h
      · rw [h, zero_mul]
      · exact absurd h (hu k).ne'
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_const_zero,
      Real.zero_rpow h0.ne', zero_mul, zero_mul]

theorem gap_pos (p : ℤ → ℝ) (hp : StrictMono p) (i : ℤ) : 0 < gap p i := by
  unfold gap
  apply lt_min
  · have := hp (show i - 1 < i by omega); linarith
  · have := hp (show i < i + 1 by omega); linarith

noncomputable def Kf {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (ij : Fin n × Fin n) : ℝ :=
  if ij.1 = ij.2 then 0 else
    t ij.1 * t ij.2 / (p ((ij.1.val : ℤ) + 1) - p ((ij.2.val : ℤ) + 1)) ^ 2

noncomputable def P {n : ℕ} (p : ℤ → ℝ) (a : ℝ) (ij : Fin n × Fin n) : ℝ :=
  (gap p ((ij.1.val : ℤ) + 1)) ^ (2 - a) * (gap p ((ij.2.val : ℤ) + 1)) ^ a

theorem term_eq {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) (ij : Fin n × Fin n) :
    term p t a ij = Kf p t ij * P p a ij := by
  unfold term Kf P
  by_cases h : ij.1 = ij.2
  · simp [h]
  · simp only [h, if_false]; ring

theorem P_pos {n : ℕ} (p : ℤ → ℝ) (hp : StrictMono p) (a : ℝ) (ij : Fin n × Fin n) :
    0 < P p a ij := by
  unfold P
  have := gap_pos p hp ((ij.1.val : ℤ) + 1)
  have := gap_pos p hp ((ij.2.val : ℤ) + 1)
  positivity

theorem Kf_nonneg {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ij : Fin n × Fin n) : 0 ≤ Kf p t ij := by
  unfold Kf
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _)

theorem P_interp {n : ℕ} (p : ℤ → ℝ) (hp : StrictMono p) (a b θ : ℝ) (ij : Fin n × Fin n) :
    P p (θ * a + (1 - θ) * b) ij = P p a ij ^ θ * P p b ij ^ (1 - θ) := by
  have g1 := gap_pos p hp ((ij.1.val : ℤ) + 1)
  have g2 := gap_pos p hp ((ij.2.val : ℤ) + 1)
  have pa := P_pos p hp a ij
  have pb := P_pos p hp b ij
  rw [Real.rpow_def_of_pos pa, Real.rpow_def_of_pos pb]
  unfold P at pa pb ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow g1, Real.log_rpow g2, Real.log_rpow g1, Real.log_rpow g2,
    Real.rpow_def_of_pos g1, Real.rpow_def_of_pos g2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem P_swap {n : ℕ} (p : ℤ → ℝ) (a : ℝ) (ij : Fin n × Fin n) :
    P p (2 - a) ij = P p a ij.swap := by
  unfold P
  simp only [Prod.fst_swap, Prod.snd_swap, sub_sub_cancel]
  ring

theorem Kf_swap {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (ij : Fin n × Fin n) :
    Kf p t ij.swap = Kf p t ij := by
  unfold Kf
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : ij.1 = ij.2
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]
    rw [mul_comm (t ij.2), show (p ((ij.2.val : ℤ) + 1) - p ((ij.1.val : ℤ) + 1)) ^ 2 =
      (p ((ij.1.val : ℤ) + 1) - p ((ij.2.val : ℤ) + 1)) ^ 2 by ring]

theorem sum_swap {n : ℕ} (p : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) :
    ∑ ij, term p t (2 - a) ij = ∑ ij, term p t a ij := by
  simp only [term_eq]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [Equiv.prodComm_apply]
  rw [P_swap, Kf_swap, Prod.swap_swap]

theorem part1 (n : ℕ) (a C : ℝ) : bound n a C ↔ bound n (2 - a) C := by
  unfold bound
  constructor
  · intro h p hp t ht; rw [sum_swap]; exact h p hp t ht
  · intro h p hp t ht; rw [← sum_swap]; exact h p hp t ht

theorem part2 (n : ℕ) (a b θ C D : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : bound n a C) (hb : bound n b D) : bound n (θ * a + (1 - θ) * b) (C ^ θ * D ^ (1 - θ)) := by
  intro p hp t ht
  simp only [term_eq, P_interp p hp]
  have hx := ha p hp t ht
  have hy := hb p hp t ht
  simp only [term_eq] at hx hy
  exact hl (Kf p t) (P p a) (P p b) (Kf_nonneg p t ht) (P_pos p hp a) (P_pos p hp b) θ C D _
    h0 h1 hC hD hx hy

end W287D

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14950.main := by
  intro n
  refine ⟨W287D.part1 n, fun a b θ C D h0 h1 hC hD ha hb => W287D.part2 n a b θ C D h0 h1 hC hD ha hb, ?_⟩
  intro a b C ha hab hb1 hC hA
  rcases hab.lt_or_eq with hab' | hab'
  · have ha1 : a < 1 := lt_of_lt_of_le hab' hb1
    have hden : 0 < 2 - 2 * a := by linarith
    set θ := (2 - a - b) / (2 - 2 * a) with hθ
    have h0 : 0 < θ := div_pos (by linarith) hden
    have h1 : θ < 1 := by rw [hθ, div_lt_one hden]; linarith
    have H := W287D.part2 n a (2 - a) θ C C h0 h1 hC hC hA ((W287D.part1 n a C).mp hA)
    have e1 : θ * a + (1 - θ) * (2 - a) = b := by
      have hm : θ * (2 - 2 * a) = 2 - a - b := by rw [hθ]; exact div_mul_cancel₀ _ hden.ne'
      linear_combination -hm
    have e2 : C ^ θ * C ^ (1 - θ) = C := by
      rw [← Real.rpow_add' hC (by ring_nf; norm_num)]
      ring_nf
      exact Real.rpow_one C
    rw [e1, e2] at H
    exact H
  · rw [← hab']; exact hA
