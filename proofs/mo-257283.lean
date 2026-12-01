import OMAStatements.S_mo_257283
import Mathlib

open OMA.S_mo_257283

private lemma mulVec_ofLp_real_smul {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (t : ℝ) (x : EuclideanSpace ℂ (Fin N)) (i : Fin M) :
    (A.mulVec (t • x).ofLp) i = (t : ℂ) * (A.mulVec x.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A i j * (t • x.ofLp j) = (t : ℂ) * (A i j * x.ofLp j)
  rw [Complex.real_smul]
  ring

private lemma mulVec_ofLp_add {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) (i : Fin M) :
    (A.mulVec (x + y).ofLp) i = (A.mulVec x.ofLp) i + (A.mulVec y.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A i j * (x.ofLp j + y.ofLp j) = A i j * x.ofLp j + A i j * y.ofLp j
  ring

private lemma mulVec_ofLp_neg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin M) :
    (A.mulVec (-x).ofLp) i = -((A.mulVec x.ofLp) i) := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A i j * (-x.ofLp j) = -(A i j * x.ofLp j)
  ring

private lemma objective_neg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (c : ℝ)
    (x : EuclideanSpace ℂ (Fin N)) :
    objective A c (-x) = objective A c x := by
  unfold objective
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_ofLp_neg, norm_neg]

private lemma objective_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (c : ℝ) :
    objective A c 0 = |c| := by
  unfold objective
  simp [abs_neg]

private lemma continuous_objective {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (c : ℝ) :
    Continuous (objective A c) := by
  unfold objective
  have hcoord : ∀ j : Fin N, Continuous (fun x : EuclideanSpace ℂ (Fin N) => x.ofLp j) := by
    intro j
    exact (EuclideanSpace.proj j).continuous
  have hmul : ∀ i : Fin M, Continuous (fun x : EuclideanSpace ℂ (Fin N) => (A.mulVec x.ofLp) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (hcoord j)
  exact ((continuous_finsetSum _ fun i _ => (hmul i).norm).sub continuous_const).abs

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro M N A hA b hb c
  dsimp only
  set B : Set (EuclideanSpace ℂ (Fin N)) := Metric.closedBall 0 b
  constructor
  · rintro ⟨g, hg_conv, hmin⟩
    by_contra hc_not
    push Not at hc_not
    have h0B : (0 : EuclideanSpace ℂ (Fin N)) ∈ B := Metric.mem_closedBall_self hb.le
    have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall 0 b
    have hB_nonempty : B.Nonempty := ⟨0, h0B⟩
    obtain ⟨x₀, hx₀B, hx₀_min⟩ :=
      hB_compact.exists_isMinOn hB_nonempty (continuous_objective A c).continuousOn
    have hneg_x₀B : -x₀ ∈ B := by
      simpa [B, Metric.mem_closedBall, dist_zero_right, norm_neg] using hx₀B
    have hneg_x₀_min : IsMinOn (objective A c) B (-x₀) := by
      intro y hy
      rw [objective_neg]
      exact hx₀_min hy
    have hg_x₀ : IsMinOn g B x₀ := (hmin x₀ hx₀B).mpr hx₀_min
    have hg_neg_x₀ : IsMinOn g B (-x₀) := (hmin (-x₀) hneg_x₀B).mpr hneg_x₀_min
    have hg_eq : g (-x₀) = g x₀ := le_antisymm (hg_neg_x₀ hx₀B) (hg_x₀ hneg_x₀B)
    have hcomb : ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀)) = 0 := by
      rw [smul_neg, add_neg_cancel]
    have hg_zero_le : g 0 ≤ g x₀ := by
      have hconv := hg_conv.2 hx₀B hneg_x₀B (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      rw [hcomb, hg_eq, smul_eq_mul] at hconv
      linarith
    have hg_zero_min : IsMinOn g B 0 := fun y hy => hg_zero_le.trans (hg_x₀ hy)
    have hf_zero_min : IsMinOn (objective A c) B 0 := (hmin 0 h0B).mp hg_zero_min
    have hex : ∃ i₀ : Fin M, ∃ j₀ : Fin N, A i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hA
      ext i j
      exact hall i j
    obtain ⟨i₀, j₀, hAij⟩ := hex
    let e : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single j₀ (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by
      simp [e]
    have hAe : ∀ i : Fin M, (A.mulVec e.ofLp) i = A i j₀ := by
      intro i
      simp [e, Matrix.mulVec, dotProduct]
    let s : ℝ := ∑ i : Fin M, ‖(A.mulVec e.ofLp) i‖
    have hs_pos : 0 < s := by
      have hterm : 0 < ‖(A.mulVec e.ofLp) i₀‖ := by
        rw [hAe i₀]
        exact norm_pos_iff.mpr hAij
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ i₀))
    let t : ℝ := min b (c / s)
    have ht_pos : 0 < t := lt_min hb (div_pos hc_not hs_pos)
    have ht_le_b : t ≤ b := min_le_left b (c / s)
    have hts_le_c : t * s ≤ c := by
      have h1 : t ≤ c / s := min_le_right b (c / s)
      exact (le_div_iff₀ hs_pos).mp h1
    let y : EuclideanSpace ℂ (Fin N) := t • e
    have hyB : y ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖t‖ * ‖e‖ := norm_smul t e
        _ = |t| * 1 := by rw [Real.norm_eq_abs, he_norm]
        _ = t := by rw [abs_of_pos ht_pos, mul_one]
        _ ≤ b := ht_le_b
    have hAy_sum : ∑ i : Fin M, ‖(A.mulVec y.ofLp) i‖ = t * s := by
      calc ∑ i : Fin M, ‖(A.mulVec (t • e).ofLp) i‖
          = ∑ i : Fin M, ‖(t : ℂ) * (A.mulVec e.ofLp) i‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mulVec_ofLp_real_smul]
        _ = ∑ i : Fin M, t * ‖(A.mulVec e.ofLp) i‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        _ = t * s := by rw [← Finset.mul_sum]
    have hfy : objective A c y = c - t * s := by
      unfold objective
      rw [hAy_sum, abs_of_nonpos (by linarith)]
      ring
    have hf0 : objective A c 0 = c := by
      rw [objective_zero, abs_of_pos hc_not]
    have hle : objective A c 0 ≤ objective A c y := hf_zero_min hyB
    have hts_pos : 0 < t * s := mul_pos ht_pos hs_pos
    linarith
  · intro hc
    refine ⟨objective A c, ?_, fun _ _ => Iff.rfl⟩
    refine ⟨convex_closedBall 0 b, ?_⟩
    intro x _ y _ u v hu hv huv
    have hobj : ∀ z : EuclideanSpace ℂ (Fin N),
        objective A c z = (∑ i : Fin M, ‖(A.mulVec z.ofLp) i‖) - c := by
      intro z
      unfold objective
      have hsum_nonneg : 0 ≤ ∑ i : Fin M, ‖(A.mulVec z.ofLp) i‖ :=
        Finset.sum_nonneg fun i _ => norm_nonneg _
      exact abs_of_nonneg (by linarith)
    rw [hobj (u • x + v • y), hobj x, hobj y, smul_eq_mul, smul_eq_mul]
    have hsum_le :
        ∑ i : Fin M, ‖(A.mulVec (u • x + v • y).ofLp) i‖ ≤
          u * (∑ i : Fin M, ‖(A.mulVec x.ofLp) i‖) +
          v * (∑ i : Fin M, ‖(A.mulVec y.ofLp) i‖) := by
      calc ∑ i : Fin M, ‖(A.mulVec (u • x + v • y).ofLp) i‖
          = ∑ i : Fin M, ‖(u : ℂ) * (A.mulVec x.ofLp) i + (v : ℂ) * (A.mulVec y.ofLp) i‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mulVec_ofLp_add, mulVec_ofLp_real_smul, mulVec_ofLp_real_smul]
        _ ≤ ∑ i : Fin M, (u * ‖(A.mulVec x.ofLp) i‖ + v * ‖(A.mulVec y.ofLp) i‖) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc ‖(u : ℂ) * (A.mulVec x.ofLp) i + (v : ℂ) * (A.mulVec y.ofLp) i‖
                  ≤ ‖(u : ℂ) * (A.mulVec x.ofLp) i‖ + ‖(v : ℂ) * (A.mulVec y.ofLp) i‖ :=
                    norm_add_le _ _
                _ = u * ‖(A.mulVec x.ofLp) i‖ + v * ‖(A.mulVec y.ofLp) i‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
        _ = u * (∑ i : Fin M, ‖(A.mulVec x.ofLp) i‖) +
            v * (∑ i : Fin M, ‖(A.mulVec y.ofLp) i‖) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hc_split : c = u * c + v * c := by
      calc c = (u + v) * c := by rw [huv, one_mul]
        _ = u * c + v * c := add_mul u v c
    linarith
