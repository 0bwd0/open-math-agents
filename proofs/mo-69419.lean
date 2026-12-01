import OMAStatements.S_mo_69419
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_69419.main := by
  have hvan : ∀ f : lp (fun _ : ℕ => ℝ) 2, Tendsto (fun j => f j) atTop (𝓝 0) := by
    intro f
    have hs := Memℓp.summable (by norm_num) (lp.memℓp f)
    have h1 := hs.tendsto_atTop_zero
    have h2 : Tendsto (fun j => ‖f j‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at this
      refine this.congr fun j => ?_
      simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two]
      exact Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.2 h2
  have hsing : ∀ (j : ℕ) (c : ℝ), (lp.single 2 j c : lp (fun _ : ℕ => ℝ) 2) =
      c • (lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) := by
    intro j c
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have part1 : ∀ (a : ℕ → ℝ) (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2),
      (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
      (IsCompactOperator T ↔ ∀ k, a k = 0) := by
    intro a T hT
    constructor
    · rintro ⟨K, hK, hKn⟩ k
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hKn
      set c : ℝ := r / 2 with hc
      have hc0 : 0 < c := by positivity
      set x : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun j => T (lp.single 2 j c) with hx
      have hxK : ∀ j, x j ∈ K := by
        intro j
        apply hball
        rw [Metric.mem_ball, dist_zero_right, lp.norm_single (by norm_num), Real.norm_eq_abs,
          abs_of_pos hc0]
        linarith
      have hxapp : ∀ i j, x j i = c * a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
        intro i j
        simp only [hx, hsing j c, map_smul]
        rw [lp.coeFn_smul, Pi.smul_apply, hT, smul_eq_mul]
      obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
      have hy : y = 0 := by
        ext i
        have h1 : Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.tendsto y).comp hlim
        have h3 : ∀ j, x j i = c * T (lp.single 2 i 1) j := by
          intro j
          rw [hxapp, hT, ← Int.natAbs_neg, neg_sub]
        have h2 : Tendsto (fun n => x (φ n) i) atTop (𝓝 0) := by
          simp only [h3]
          have := ((hvan (T (lp.single 2 i 1))).comp hφ.tendsto_atTop).const_mul c
          rwa [mul_zero] at this
        rw [lp.coeFn_zero]
        exact tendsto_nhds_unique h1 h2
      rw [hy] at hlim
      have hn := hlim.norm
      rw [norm_zero] at hn
      have hlow : ∀ n, c * |a k| ≤ ‖(x ∘ φ) n‖ := by
        intro n
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x (φ n)) (φ n + k)
        have hk : Int.natAbs (((φ n + k : ℕ) : ℤ) - ((φ n : ℕ) : ℤ)) = k := by
          push_cast
          simp
        rw [hxapp, hk, Real.norm_eq_abs, abs_mul, abs_of_pos hc0] at hle
        exact hle
      have := ge_of_tendsto' hn hlow
      have hak : |a k| = 0 := by
        have h0 : 0 ≤ |a k| := abs_nonneg _
        nlinarith
      exact abs_eq_zero.1 hak
    · intro ha
      have hT0 : T = 0 := by
        ext f : 1
        have hsum := T.hasSum (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f)
        have hz : ∀ i, T (lp.single 2 i (f i)) = 0 := by
          intro i
          rw [hsing i (f i), map_smul]
          have h0 : T (lp.single 2 i 1) = 0 := by
            ext j
            simp [hT, ha]
          rw [h0, smul_zero]
        simp only [hz] at hsum
        rw [zero_apply]
        exact (hasSum_zero.unique hsum).symm
      rw [hT0]
      exact isCompactOperator_zero
  refine ⟨part1, fun h => ?_⟩
  set a : ℕ → ℝ := fun k => if k = 0 then 1 else 0 with ha
  have hsum : Summable (fun i => a i ^ 2) :=
    (hasSum_single 0 (fun b hb => by simp [ha, hb])).summable
  have hid : ∀ i j : ℕ, (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) (lp.single 2 j 1) i =
      a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    intro i j
    rw [ContinuousLinearMap.id_apply, lp.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp [ha]
    · rw [if_neg hij]
      have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 :=
        Int.natAbs_ne_zero.2 (sub_ne_zero.2 (by exact_mod_cast hij))
      simp [ha, hne]
  have hc := h a hsum _ hid
  have := ((part1 a _ hid).1 hc) 0
  simp [ha] at this
