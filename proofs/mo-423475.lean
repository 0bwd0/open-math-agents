import OMAStatements.S_mo_423475

-- Credit: @Oceanswave

/-!
# Proof of `OMA.S_mo_423475.main`

Every Hausdorff, second-countable smooth `n`-manifold `M` with `1 ≤ n` admits a smooth map
`f : M → EuclideanSpace ℝ (Fin 2)` whose differential `mfderiv (𝓡 n) (𝓡 2) f x` is nonzero at every
point `x : M`.

We take a locally finite `SmoothBumpCovering` `φ` of `M` (which has a countable index set `ι` since
`M` is locally compact and second-countable, hence `σ`-compact). Over the complete metric (hence
Baire) space `ι →ᵇ (ℝⁿ →L[ℝ] ℝ²)` of uniformly bounded families of linear maps `A : ι → (ℝⁿ →L[ℝ] ℝ²)`
(with the discrete topology on `ι`), we define the smooth map
`f_A x := ∑ᶠ i, A i (φ i x • extChartAt (𝓡 n) (φ.c i) x)`.

Covering the open regions `chartAt _ (φ.c i) '' interior {z | φ i z = 1}` by countably many compact
rational closed balls `closedBall q r`, the set `𝒢` of parameters `A` for which
`fderiv ℝ (f_A ∘ (extChartAt (𝓡 n) (φ.c i)).symm)` is nowhere zero on `closedBall q r` is open (by
local finiteness and compactness) and dense: perturbing only the `i`-th map `A i` adds a constant
linear map `B` to `fderiv ℝ (f_A ∘ (extChartAt (𝓡 n) (φ.c i)).symm)` on `closedBall q r`, and by a
finite box-and-grid pigeonhole argument, a Lipschitz map from a closed ball in `ℝⁿ` into
`ℝⁿ →L[ℝ] ℝ²` (dimension `2n > n` since `1 ≤ n`) misses arbitrarily small linear maps `B`.
By the Baire category theorem, there exists `A` belonging to all `𝒢`, giving a smooth map `f_A`
whose differential vanishes nowhere on `M`.
-/

namespace OMA.P_mo_423475

open Filter Function Set Topology
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Parameter space of uniformly bounded families of linear maps `ℝⁿ →L[ℝ] ℝ²`. -/
private abbrev ParamSpace (ι : Type*) [TopologicalSpace ι] (n : ℕ) :=
  ι →ᵇ (Euc n →L[ℝ] Euc 2)

/-- Single-coordinate perturbation in `ParamSpace`. -/
private def singleCLM {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [DecidableEq ι]
    {n : ℕ} (i : ι) (B : Euc n →L[ℝ] Euc 2) : ParamSpace ι n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun j => if j = i then B else 0)
    continuous_of_discreteTopology
    ‖B‖
    (fun j => by
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg])

private lemma singleCLM_apply {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [DecidableEq ι] {n : ℕ} (i j : ι) (B : Euc n →L[ℝ] Euc 2) :
    singleCLM i B j = if j = i then B else 0 := rfl

private lemma norm_singleCLM_le {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [DecidableEq ι] {n : ℕ} (i : ι) (B : Euc n →L[ℝ] Euc 2) :
    ‖singleCLM i B‖ ≤ ‖B‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg B) _

/-- Linear map `ℝⁿ →L[ℝ] ℝ²` determined by a `2 × n` matrix of real entries. -/
private def matToCLM {n : ℕ} (M : Fin 2 × Fin n → ℝ) : Euc n →L[ℝ] Euc 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun a : Fin 2 => ∑ b : Fin n, M (a, b) * x b)
      map_add' := fun x y => by
        ext a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext a
        simp [Finset.mul_sum, mul_left_comm] }
    (2 * ∑ p : Fin 2 × Fin n, |M p|)
    (fun x => by
      have hcoord : ∀ a : Fin 2,
          ‖∑ b : Fin n, M (a, b) * x b‖ ≤ (∑ p : Fin 2 × Fin n, |M p|) * ‖x‖ := fun a => by
        rw [Real.norm_eq_abs]
        calc |∑ b : Fin n, M (a, b) * x b|
            ≤ ∑ b : Fin n, |M (a, b) * x b| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin n, |M (a, b)| * |x b| := by
              refine Finset.sum_congr rfl fun b _ => abs_mul _ _
          _ ≤ ∑ b : Fin n, |M (a, b)| * ‖x‖ := by
              refine Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x b
          _ = (∑ b : Fin n, |M (a, b)|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ p : Fin 2 × Fin n, |M p|) * ‖x‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
              have hle : ∑ b : Fin n, |M (a, b)| ≤
                  ∑ a' : Fin 2, ∑ b : Fin n, |M (a', b)| :=
                Finset.single_le_sum (f := fun a' : Fin 2 => ∑ b : Fin n, |M (a', b)|)
                  (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
              simpa [Fintype.sum_prod_type] using hle
      have hS : 0 ≤ (∑ p : Fin 2 × Fin n, |M p|) * ‖x‖ :=
        mul_nonneg (Finset.sum_nonneg fun p _ => abs_nonneg _) (norm_nonneg x)
      rw [PiLp.norm_eq_of_L2]
      calc √(∑ a : Fin 2, ‖(WithLp.toLp 2 fun a : Fin 2 => ∑ b : Fin n, M (a, b) * x b) a‖ ^ 2)
          ≤ √(∑ _a : Fin 2, ((∑ p : Fin 2 × Fin n, |M p|) * ‖x‖) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
            exact pow_le_pow_left₀ (norm_nonneg _) (hcoord a) 2
        _ = √(2 * ((∑ p : Fin 2 × Fin n, |M p|) * ‖x‖) ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ ≤ √((2 * ((∑ p : Fin 2 × Fin n, |M p|) * ‖x‖)) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [sq_nonneg ((∑ p : Fin 2 × Fin n, |M p|) * ‖x‖)]
        _ = 2 * (∑ p : Fin 2 × Fin n, |M p|) * ‖x‖ := by
            rw [Real.sqrt_sq (by linarith)]; ring)

private lemma matToCLM_single {n : ℕ} (M : Fin 2 × Fin n → ℝ) (a : Fin 2) (b : Fin n) :
    (matToCLM M (PiLp.single 2 b (1 : ℝ))) a = M (a, b) := by
  change ∑ b' : Fin n, M (a, b') * (PiLp.single 2 b (1 : ℝ) : Euc n) b' = M (a, b)
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma norm_matToCLM_le {n : ℕ} (M : Fin 2 × Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ p, |M p| ≤ δ) : ‖matToCLM M‖ ≤ 2 * (n : ℝ) * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcoord : ∀ a : Fin 2, ‖(matToCLM M x) a‖ ≤ (n : ℝ) * δ * ‖x‖ := fun a => by
    change ‖∑ b : Fin n, M (a, b) * x b‖ ≤ (n : ℝ) * δ * ‖x‖
    rw [Real.norm_eq_abs]
    calc |∑ b : Fin n, M (a, b) * x b|
        ≤ ∑ b : Fin n, |M (a, b) * x b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : Fin n, |M (a, b)| * |x b| := Finset.sum_congr rfl fun b _ => abs_mul _ _
      _ ≤ ∑ _b : Fin n, δ * ‖x‖ := by
          refine Finset.sum_le_sum fun b _ =>
            mul_le_mul (hM (a, b)) ?_ (abs_nonneg _) hδ
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x b
      _ = (n : ℝ) * δ * ‖x‖ := by
          simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  rw [PiLp.norm_eq_of_L2]
  calc √(∑ a : Fin 2, ‖(matToCLM M x) a‖ ^ 2)
      ≤ √(∑ _a : Fin 2, ((n : ℝ) * δ * ‖x‖) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hcoord a) 2
    _ = √(2 * ((n : ℝ) * δ * ‖x‖) ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ √((2 * ((n : ℝ) * δ * ‖x‖)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_nonneg ((n : ℝ) * δ * ‖x‖)]
    _ = 2 * (n : ℝ) * δ * ‖x‖ := by
        rw [Real.sqrt_sq (by positivity)]; ring

/-- Coordinate extraction `T ↦ (T e_b)_a` on `ℝⁿ →L[ℝ] ℝ²` is `1`-Lipschitz. -/
private lemma abs_coord_sub_le {n : ℕ} (T₁ T₂ : Euc n →L[ℝ] Euc 2) (a : Fin 2) (b : Fin n) :
    |(T₁ (PiLp.single 2 b (1 : ℝ))) a - (T₂ (PiLp.single 2 b (1 : ℝ))) a| ≤ ‖T₁ - T₂‖ := by
  have h1 : |(T₁ (PiLp.single 2 b (1 : ℝ))) a - (T₂ (PiLp.single 2 b (1 : ℝ))) a| =
      ‖((T₁ - T₂) (PiLp.single 2 b (1 : ℝ))) a‖ := by
    simp [Real.norm_eq_abs]
  rw [h1]
  calc ‖((T₁ - T₂) (PiLp.single 2 b (1 : ℝ))) a‖
      ≤ ‖(T₁ - T₂) (PiLp.single 2 b (1 : ℝ))‖ := PiLp.norm_apply_le _ a
    _ ≤ ‖T₁ - T₂‖ * ‖(PiLp.single 2 b (1 : ℝ) : Euc n)‖ := (T₁ - T₂).le_opNorm _
    _ = ‖T₁ - T₂‖ := by
        rw [PiLp.norm_single 2]
        simp

/-- Finite box-and-grid pigeonhole lemma: any Lipschitz map from a closed ball in `ℝⁿ` (`n ≥ 1`)
into `ℝⁿ →L[ℝ] ℝ²` (dimension `2n > n`) misses some point `-B` with `‖B‖ < ε`. -/
private lemma exists_small_shift_avoiding_lipschitz {n : ℕ} (hn : 1 ≤ n)
    {q : Euc n} {r C ε : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hε : 0 < ε)
    {g : Euc n → (Euc n →L[ℝ] Euc 2)}
    (hlip : ∀ y₁ ∈ Metric.closedBall q r, ∀ y₂ ∈ Metric.closedBall q r,
      ‖g y₁ - g y₂‖ ≤ C * ‖y₁ - y₂‖) :
    ∃ B : Euc n →L[ℝ] Euc 2, ‖B‖ < ε ∧ ∀ y ∈ Metric.closedBall q r, g y + B ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let M₀ : ℕ := ⌈4 * C * (n : ℝ) ^ 2 * (2 * r + 1) / ε⌉₊ + 1
  have hM₀_gt : 4 * C * (n : ℝ) ^ 2 * (2 * r + 1) / ε < (M₀ : ℝ) := by
    have hle : 4 * C * (n : ℝ) ^ 2 * (2 * r + 1) / ε ≤
        (⌈4 * C * (n : ℝ) ^ 2 * (2 * r + 1) / ε⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [M₀]
    linarith
  have hM₀_pos : 0 < M₀ := Nat.succ_pos _
  let K : ℕ := M₀ + 1
  let N : ℕ := M₀ * K
  have hK_pos : 0 < K := Nat.succ_pos _
  have hN_pos : 0 < N := Nat.mul_pos hM₀_pos hK_pos
  have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let h : ℝ := (2 * r + 1) / (N : ℝ)
  let η : ℝ := ε / (4 * (n : ℝ) * (K : ℝ))
  have hh_pos : 0 < h := div_pos (by linarith) hN_real
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hstep_lt : C * (n : ℝ) * h < η := by
    have h1 : 4 * C * (n : ℝ) ^ 2 * (2 * r + 1) < ε * (M₀ : ℝ) := by
      linarith [(div_lt_iff₀ hε).mp hM₀_gt]
    have h2 : 4 * (n : ℝ) * (K : ℝ) * (C * (n : ℝ) * (2 * r + 1)) <
        ε * ((M₀ : ℝ) * (K : ℝ)) := by
      have := mul_lt_mul_of_pos_right h1 hK_real
      linarith
    have hN_cast : (N : ℝ) = (M₀ : ℝ) * (K : ℝ) := by simp [N]
    rw [show C * (n : ℝ) * h = C * (n : ℝ) * (2 * r + 1) / (N : ℝ) by dsimp only [h]; ring]
    rw [div_lt_div_iff₀ hN_real (by positivity)]
    rw [hN_cast]
    linarith
  let matOf (v : Fin 2 × Fin n → Fin K) : Fin 2 × Fin n → ℝ := fun p => (v p : ℝ) * η
  have hnorm_lt : ∀ v : Fin 2 × Fin n → Fin K, ‖matToCLM (matOf v)‖ < ε := fun v => by
    have hle : ‖matToCLM (matOf v)‖ ≤ 2 * (n : ℝ) * ((K : ℝ) * η) := by
      refine norm_matToCLM_le (matOf v) (by positivity) fun p => ?_
      have hv_nonneg : (0 : ℝ) ≤ (v p : ℝ) := Nat.cast_nonneg _
      have hv_le : (v p : ℝ) ≤ (K : ℝ) := by exact_mod_cast (v p).isLt.le
      rw [show matOf v p = (v p : ℝ) * η from rfl, abs_of_nonneg (mul_nonneg hv_nonneg hη_pos.le)]
      exact mul_le_mul_of_nonneg_right hv_le hη_pos.le
    have heq : 2 * (n : ℝ) * ((K : ℝ) * η) = ε / 2 := by
      dsimp only [η]
      field_simp [hn_pos.ne', hK_real.ne']
      ring
    linarith
  by_contra hall
  push Not at hall
  have hhit : ∀ v : Fin 2 × Fin n → Fin K,
      ∃ y ∈ Metric.closedBall q r, g y + matToCLM (matOf v) = 0 :=
    fun v => hall (matToCLM (matOf v)) (hnorm_lt v)
  choose y hy_mem hy_zero using hhit
  -- Assign each `y v ∈ closedBall q r` to its sub-box `u v : Fin n → Fin N`
  have hbox : ∀ v : Fin 2 × Fin n → Fin K, ∀ b : Fin n,
      ⌊(y v b - (q b - r)) / h⌋₊ < N := fun v b => by
    have hdist : |y v b - q b| ≤ r := by
      have := PiLp.norm_apply_le (y v - q) b
      have hcb : ‖y v - q‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem v
      simpa [Real.norm_eq_abs] using this.trans hcb
    have hlow : 0 ≤ y v b - (q b - r) := by linarith [(abs_le.mp hdist).1]
    have hhigh : y v b - (q b - r) < (N : ℝ) * h := by
      have hNh : (N : ℝ) * h = 2 * r + 1 := by
        dsimp only [h]
        exact mul_div_cancel₀ _ hN_real.ne'
      linarith [(abs_le.mp hdist).2]
    exact (Nat.floor_lt (div_nonneg hlow hh_pos.le)).mpr ((div_lt_iff₀ hh_pos).mpr hhigh)
  let u : (Fin 2 × Fin n → Fin K) → (Fin n → Fin N) :=
    fun v b => ⟨⌊(y v b - (q b - r)) / h⌋₊, hbox v b⟩
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin 2 × Fin n → Fin K) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    rw [pow_mul]
    have hN_lt : N < K ^ 2 := by
      dsimp only [N, K]
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M₀) hK_pos
    exact Nat.pow_lt_pow_left hN_lt (by omega)
  obtain ⟨v₁, v₂, hne, hu_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt u hcard
  have hcoord_diff : ∀ b : Fin n, |y v₂ b - y v₁ b| ≤ h := fun b => by
    have hdist₁ : |y v₁ b - q b| ≤ r := by
      have := PiLp.norm_apply_le (y v₁ - q) b
      have hcb : ‖y v₁ - q‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem v₁
      simpa [Real.norm_eq_abs] using this.trans hcb
    have hdist₂ : |y v₂ b - q b| ≤ r := by
      have := PiLp.norm_apply_le (y v₂ - q) b
      have hcb : ‖y v₂ - q‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_mem v₂
      simpa [Real.norm_eq_abs] using this.trans hcb
    have hnn₁ : 0 ≤ (y v₁ b - (q b - r)) / h :=
      div_nonneg (by linarith [(abs_le.mp hdist₁).1]) hh_pos.le
    have hnn₂ : 0 ≤ (y v₂ b - (q b - r)) / h :=
      div_nonneg (by linarith [(abs_le.mp hdist₂).1]) hh_pos.le
    have hfl : ⌊(y v₁ b - (q b - r)) / h⌋₊ = ⌊(y v₂ b - (q b - r)) / h⌋₊ := by
      have := congr_arg (fun f : Fin n → Fin N => (f b).val) hu_eq
      exact this
    have h1a := Nat.floor_le hnn₁
    have h1b := Nat.lt_floor_add_one ((y v₁ b - (q b - r)) / h)
    have h2a := Nat.floor_le hnn₂
    have h2b := Nat.lt_floor_add_one ((y v₂ b - (q b - r)) / h)
    rw [hfl] at h1a h1b
    have hd : |(y v₂ b - (q b - r)) / h - (y v₁ b - (q b - r)) / h| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have heq : (y v₂ b - (q b - r)) / h - (y v₁ b - (q b - r)) / h = (y v₂ b - y v₁ b) / h := by
      ring
    rw [heq, abs_div, abs_of_pos hh_pos, div_le_one hh_pos] at hd
    exact hd
  have hnorm_y : ‖y v₂ - y v₁‖ ≤ (n : ℝ) * h := by
    rw [PiLp.norm_eq_of_L2]
    have hsq : ∑ b : Fin n, ‖(y v₂ - y v₁) b‖ ^ 2 ≤ ((n : ℝ) * h) ^ 2 := by
      calc ∑ b : Fin n, ‖(y v₂ - y v₁) b‖ ^ 2
          ≤ ∑ _b : Fin n, h ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hb : ‖(y v₂ - y v₁) b‖ ≤ h := by
              simpa [Real.norm_eq_abs] using hcoord_diff b
            exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (n : ℝ) * h ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
        _ ≤ ((n : ℝ) * h) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith [sq_nonneg h]
    calc √(∑ b : Fin n, ‖(y v₂ - y v₁) b‖ ^ 2)
        ≤ √(((n : ℝ) * h) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) * h := Real.sqrt_sq (by positivity)
  have hex_ne : ∃ p : Fin 2 × Fin n, v₁ p ≠ v₂ p := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨⟨a, b⟩, hp_ne⟩ := hex_ne
  have hgap : η ≤ |matOf v₁ (a, b) - matOf v₂ (a, b)| := by
    have hval_ne : (v₁ (a, b)).val ≠ (v₂ (a, b)).val := fun h' => hp_ne (Fin.ext h')
    have hnat_ge : (1 : ℝ) ≤ |((v₁ (a, b)).val : ℝ) - ((v₂ (a, b)).val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : ((v₁ (a, b)).val : ℝ) + 1 ≤ ((v₂ (a, b)).val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : ((v₂ (a, b)).val : ℝ) + 1 ≤ ((v₁ (a, b)).val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have heq : |matOf v₁ (a, b) - matOf v₂ (a, b)| =
        |((v₁ (a, b)).val : ℝ) - ((v₂ (a, b)).val : ℝ)| * η := by
      dsimp only [matOf]
      rw [← sub_mul, abs_mul, abs_of_pos hη_pos]
    rw [heq]
    nlinarith
  have hm₁ : matToCLM (matOf v₁) = -g (y v₁) := eq_neg_of_add_eq_zero_right (hy_zero v₁)
  have hm₂ : matToCLM (matOf v₂) = -g (y v₂) := eq_neg_of_add_eq_zero_right (hy_zero v₂)
  have hupper : |matOf v₁ (a, b) - matOf v₂ (a, b)| ≤ ‖g (y v₂) - g (y v₁)‖ := by
    rw [← matToCLM_single (matOf v₁) a b, ← matToCLM_single (matOf v₂) a b]
    exact (abs_coord_sub_le (matToCLM (matOf v₁)) (matToCLM (matOf v₂)) a b).trans_eq
      (by rw [hm₁, hm₂, neg_sub_neg])
  have hlip_y : ‖g (y v₂) - g (y v₁)‖ ≤ C * (n : ℝ) * h := by
    calc ‖g (y v₂) - g (y v₁)‖
        ≤ C * ‖y v₂ - y v₁‖ := hlip (y v₂) (hy_mem v₂) (y v₁) (hy_mem v₁)
      _ ≤ C * ((n : ℝ) * h) := mul_le_mul_of_nonneg_left hnorm_y hC
      _ = C * (n : ℝ) * h := by ring
  linarith

/-- Inside an open subset `W` of `ℝⁿ`, every compact closed ball `closedBall q r ⊆ W` (`0 ≤ r`)
sits inside a strictly larger compact closed ball `closedBall q r' ⊆ W`. -/
private lemma exists_larger_closedBall_subset_open {n : ℕ} {W : Set (Euc n)} (hW : IsOpen W)
    {q : Euc n} {r : ℝ} (hr : 0 ≤ r) (hsub : Metric.closedBall q r ⊆ W) :
    ∃ r' : ℝ, r < r' ∧ Metric.closedBall q r' ⊆ W := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall q r).exists_thickening_subset_open hW hsub
  refine ⟨r + δ / 2, by linarith, fun y hy => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  have hy_norm : ‖y - q‖ ≤ r + δ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  by_cases hle : ‖y - q‖ ≤ r
  · exact ⟨y, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, by simpa using hδ⟩
  · push Not at hle
    have hpos : 0 < ‖y - q‖ := lt_of_le_of_lt hr hle
    let z : Euc n := q + (r / ‖y - q‖) • (y - q)
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hz : z - q = (r / ‖y - q‖) • (y - q) := by dsimp only [z]; abel
      rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']
    · rw [dist_eq_norm]
      have hyz : y - z = (1 - r / ‖y - q‖) • (y - q) := by
        dsimp only [z]
        rw [sub_smul, one_smul]
        abel
      have hcoef : 0 ≤ 1 - r / ‖y - q‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hle.le)
      rw [hyz, norm_smul, Real.norm_of_nonneg hcoef, sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']
      linarith

/-- The smooth map `M → ℝ²` associated to a parameter family `A ∈ ParamSpace ι n`. -/
private def buildMap {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {ι : Type*} [TopologicalSpace ι] (φ : SmoothBumpCovering ι (𝓡 n) M univ)
    (A : ParamSpace ι n) (x : M) : Euc 2 :=
  ∑ᶠ j : ι, A j (φ j x • extChartAt (𝓡 n) (φ.c j) x)

private lemma contMDiff_buildMap {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {ι : Type*} [TopologicalSpace ι] (φ : SmoothBumpCovering ι (𝓡 n) M univ)
    (A : ParamSpace ι n) :
    ContMDiff (𝓡 n) (𝓡 2) ∞ (buildMap φ A) := by
  refine contMDiff_finsum (fun j => ?_) ?_
  · exact (A j).contDiff.contMDiff.comp ((φ j).contMDiff_smul contMDiffOn_extChartAt)
  · refine φ.locallyFinite.subset fun j x hx => ?_
    by_contra hns
    have h0 : φ j x = 0 := by simpa [Function.mem_support] using hns
    exact hx (by simp [h0])

/-- If `f : M → ℝ²` is smooth and the derivative of `f ∘ (extChartAt (𝓡 n) c).symm` at
`extChartAt (𝓡 n) c x` is nonzero, then `mfderiv (𝓡 n) (𝓡 2) f x ≠ 0`. -/
private lemma mfderiv_ne_zero_of_fderiv_comp_symm_ne_zero {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → Euc 2} (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f)
    {c x : M} (hx : x ∈ (chartAt (Euc n) c).source)
    (hfd : fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c x) ≠ 0) :
    mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  intro hzero
  set y : Euc n := extChartAt (𝓡 n) c x
  have hx_ext : x ∈ (extChartAt (𝓡 n) c).source := by rwa [extChartAt_source]
  have hy_tgt : y ∈ (extChartAt (𝓡 n) c).target := (extChartAt (𝓡 n) c).map_source hx_ext
  have hsymm_y : (extChartAt (𝓡 n) c).symm y = x := (extChartAt (𝓡 n) c).left_inv hx_ext
  have hsymm_mdiff : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) c).symm y := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hy_tgt
    have hr : range (𝓡 n) = univ := by rw [modelWithCornersSelf_coe, Set.range_id]
    rw [hr, mdifferentiableWithinAt_univ] at h
    exact h
  have hf_mdiff : MDifferentiableAt (𝓡 n) (𝓡 2) f ((extChartAt (𝓡 n) c).symm y) :=
    hf.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hf_mdiff hsymm_mdiff
  rw [mfderiv_eq_fderiv] at hcomp
  have hzero' : mfderiv (𝓡 n) (𝓡 2) f ((extChartAt (𝓡 n) c).symm y) = 0 := by
    rw [hsymm_y]; exact hzero
  rw [hzero', ContinuousLinearMap.zero_comp] at hcomp
  exact hfd hcomp

/-- Main Baire-category argument given a fixed `SmoothBumpCovering` with countable index type `ι`. -/
private lemma exists_smooth_nonzero_mfderiv_of_covering {n : ℕ} (hn : 1 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [DecidableEq ι] [Countable ι]
    (φ : SmoothBumpCovering ι (𝓡 n) M univ) :
    ∃ f : M → Euc 2, ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧ ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  let W (i : ι) : Set (Euc n) :=
    extChartAt (𝓡 n) (φ.c i) '' interior {z : M | φ i z = 1}
  have hsub_src : ∀ i : ι, interior {z : M | φ i z = 1} ⊆ (chartAt (Euc n) (φ.c i)).source :=
    fun i z hz =>
      φ.mem_chartAt_source_of_eq_one (interior_subset hz : z ∈ {z : M | φ i z = 1})
  have hW_open : ∀ i : ι, IsOpen (W i) := fun i => by
    have heq : W i = chartAt (Euc n) (φ.c i) '' interior {z : M | φ i z = 1} := by
      simp [W]
    rw [heq]
    exact (chartAt (Euc n) (φ.c i)).isOpen_image_of_subset_source isOpen_interior (hsub_src i)
  have hW_tgt : ∀ i : ι, W i ⊆ (extChartAt (𝓡 n) (φ.c i)).target := fun i y hy => by
    rcases hy with ⟨z, hz, rfl⟩
    exact (extChartAt (𝓡 n) (φ.c i)).map_source (by rw [extChartAt_source]; exact hsub_src i hz)
  -- Countable collection of rational closed balls inside `W i`
  let qPt (q : Fin n → ℚ) : Euc n := WithLp.toLp 2 (fun b : Fin n => (q b : ℝ))
  let BallIdx := {t : ι × (Fin n → ℚ) × ℚ //
    0 < (t.2.2 : ℝ) ∧ Metric.closedBall (qPt t.2.1) (t.2.2 : ℝ) ⊆ W t.1}
  have : Countable BallIdx := inferInstance
  -- Good set for each rational closed ball
  let G (t : BallIdx) : Set (ParamSpace ι n) :=
    {A | ∀ y ∈ Metric.closedBall (qPt t.1.2.1) (t.1.2.2 : ℝ),
      fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c t.1.1)).symm) y ≠ 0}
  -- Key local representation on an enlarged open ball around each compact rational ball
  have hG_open_dense : ∀ t : BallIdx, IsOpen (G t) ∧ Dense (G t) := fun t => by
    set i : ι := t.1.1
    set q : Euc n := qPt t.1.2.1
    set r : ℝ := (t.1.2.2 : ℝ)
    have hr_pos : 0 < r := t.2.1
    have hcb_W : Metric.closedBall q r ⊆ W i := t.2.2
    obtain ⟨r', hr_lt, hcb'_W⟩ := exists_larger_closedBall_subset_open (hW_open i) hr_pos.le hcb_W
    have hcb_ball : Metric.closedBall q r ⊆ Metric.ball q r' :=
      Metric.closedBall_subset_ball hr_lt
    have hball_cb' : Metric.ball q r' ⊆ Metric.closedBall q r' := Metric.ball_subset_closedBall
    have hcb'_tgt : Metric.closedBall q r' ⊆ (extChartAt (𝓡 n) (φ.c i)).target :=
      hcb'_W.trans (hW_tgt i)
    -- Compact image `K'` in `M` meets only finitely many supports of `φ`
    have hsymm_cont : ContinuousOn (extChartAt (𝓡 n) (φ.c i)).symm (Metric.closedBall q r') := by
      have heq : ⇑(extChartAt (𝓡 n) (φ.c i)).symm = ⇑(chartAt (Euc n) (φ.c i)).symm := by
        ext y; simp
      rw [heq]
      refine (chartAt (Euc n) (φ.c i)).continuousOn_symm.mono ?_
      intro y hy
      have := hcb'_tgt hy
      simpa [extChartAt_target, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using this
    let K' : Set M := (extChartAt (𝓡 n) (φ.c i)).symm '' Metric.closedBall q r'
    have hK'_comp : IsCompact K' := (isCompact_closedBall q r').image_of_continuousOn hsymm_cont
    have hfin : {j : ι | (Function.support (φ j) ∩ K').Nonempty}.Finite :=
      φ.locallyFinite.finite_nonempty_inter_compact hK'_comp
    let S : Finset ι := insert i hfin.toFinset
    -- Fixed smooth coordinate functions `ψ j : Euc n → Euc n`
    let ψ (j : ι) (y : Euc n) : Euc n :=
      φ j ((extChartAt (𝓡 n) (φ.c i)).symm y) •
        extChartAt (𝓡 n) (φ.c j) ((extChartAt (𝓡 n) (φ.c i)).symm y)
    have hsymm_mdiff : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) (φ.c i)).symm
        (Metric.ball q r') :=
      (contMDiffOn_extChartAt_symm (φ.c i)).mono (hball_cb'.trans hcb'_tgt)
    have hψ_smooth : ∀ j : ι, ContDiffOn ℝ ∞ (ψ j) (Metric.ball q r') := fun j =>
      contMDiffOn_iff_contDiffOn.mp
        (((φ j).contMDiff_smul contMDiffOn_extChartAt).comp_contMDiffOn hsymm_mdiff)
    have hψ_diff : ∀ j : ι, ∀ y ∈ Metric.ball q r', DifferentiableAt ℝ (ψ j) y := fun j y hy =>
      (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp
        (hψ_smooth j)).1 y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    have hψ_fd_cont : ∀ j : ι, ContinuousOn (fderiv ℝ (ψ j)) (Metric.ball q r') := fun j =>
      ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp (hψ_smooth j)).2.continuousOn
    -- On `ball q r'`, `ψ i = id`
    have hψ_i_eq : ∀ y ∈ Metric.ball q r', ψ i y = y := fun y hy => by
      have hyW : y ∈ W i := hcb'_W (hball_cb' hy)
      rcases hyW with ⟨z, hz, rfl⟩
      have hz_ext : z ∈ (extChartAt (𝓡 n) (φ.c i)).source := by
        rw [extChartAt_source]; exact hsub_src i hz
      have hinv : (extChartAt (𝓡 n) (φ.c i)).symm (extChartAt (𝓡 n) (φ.c i) z) = z :=
        (extChartAt (𝓡 n) (φ.c i)).left_inv hz_ext
      have hφ1 : φ i z = 1 := (interior_subset hz : z ∈ {z : M | φ i z = 1})
      dsimp only [ψ]
      rw [hinv, hφ1, one_smul]
    have hψ_i_fd : ∀ y ∈ Metric.ball q r', fderiv ℝ (ψ i) y = ContinuousLinearMap.id ℝ (Euc n) :=
      fun y hy => by
        have hev : ψ i =ᶠ[𝓝 y] id :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Metric.ball q r', Metric.isOpen_ball.mem_nhds hy, hψ_i_eq⟩
        rw [hev.fderiv_eq, fderiv_id]
    -- On `ball q r'`, `buildMap φ A ∘ e_i.symm` equals a finite sum over `S`
    have hmap_eq : ∀ A : ParamSpace ι n, ∀ y ∈ Metric.ball q r',
        (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y = ∑ j ∈ S, A j (ψ j y) := fun A y hy => by
      change ∑ᶠ j : ι, A j (ψ j y) = ∑ j ∈ S, A j (ψ j y)
      refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
      have hφ_ne : φ j ((extChartAt (𝓡 n) (φ.c i)).symm y) ≠ 0 := by
        intro h0
        exact hj (by dsimp only [ψ]; rw [h0, zero_smul, map_zero])
      have hmem_K' : (extChartAt (𝓡 n) (φ.c i)).symm y ∈ K' := ⟨y, hball_cb' hy, rfl⟩
      exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr
        ⟨(extChartAt (𝓡 n) (φ.c i)).symm y, hφ_ne, hmem_K'⟩)
    -- Exact derivative formula on `ball q r'`
    have hfderiv_eq : ∀ A : ParamSpace ι n, ∀ y ∈ Metric.ball q r',
        fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y =
          ∑ j ∈ S, (A j).comp (fderiv ℝ (ψ j) y) := fun A y hy => by
      have hev : (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) =ᶠ[𝓝 y]
          fun z => ∑ j ∈ S, A j (ψ j z) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball q r', Metric.isOpen_ball.mem_nhds hy, hmap_eq A⟩
      rw [hev.fderiv_eq]
      have hhas : HasFDerivAt (fun z => ∑ j ∈ S, A j (ψ j z))
          (∑ j ∈ S, (A j).comp (fderiv ℝ (ψ j) y)) y :=
        HasFDerivAt.fun_sum fun j _ =>
          (A j).hasFDerivAt.comp y (hψ_diff j y hy).hasFDerivAt
      exact hhas.fderiv
    constructor
    · -- Openness of `G t`
      rw [Metric.isOpen_iff]
      intro A hA
      have hfd_cont_cb : ContinuousOn
          (fun y => ‖fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y‖)
          (Metric.closedBall q r) := by
        have hsmoothA : ContDiffOn ℝ ∞ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm)
            (Metric.ball q r') :=
          contMDiffOn_iff_contDiffOn.mp
            ((contMDiff_buildMap φ A).comp_contMDiffOn hsymm_mdiff)
        exact (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp
          hsmoothA).2.continuousOn.norm).mono hcb_ball
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
        (isCompact_closedBall q r).exists_isMinOn ⟨q, Metric.mem_closedBall_self hr_pos.le⟩
          hfd_cont_cb
      set m : ℝ := ‖fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y₀‖
      have hm_pos : 0 < m := norm_pos_iff.mpr (hA y₀ hy₀_mem)
      have hbound_j : ∀ j : ι, ∃ M : ℝ, 0 ≤ M ∧
          ∀ y ∈ Metric.closedBall q r, ‖fderiv ℝ (ψ j) y‖ ≤ M := fun j => by
        obtain ⟨M, hM⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
          ((hψ_fd_cont j).mono hcb_ball)
        exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩
      choose M hM_nonneg hM_le using hbound_j
      let sumM : ℝ := ∑ j ∈ S, M j
      have hsumM_nonneg : 0 ≤ sumM := Finset.sum_nonneg fun j _ => hM_nonneg j
      refine ⟨m / (1 + sumM), div_pos hm_pos (by linarith), fun A' hA' y hy => ?_⟩
      have hdist_lt : dist A' A < m / (1 + sumM) := by simpa [Metric.mem_ball] using hA'
      have hdiff_lt : ‖fderiv ℝ (buildMap φ A' ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y -
          fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y‖ <
          ‖fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y‖ := by
        conv_lhs => rw [hfderiv_eq A' y (hcb_ball hy), hfderiv_eq A y (hcb_ball hy)]
        have hsub_eq : (∑ j ∈ S, (A' j).comp (fderiv ℝ (ψ j) y)) -
            (∑ j ∈ S, (A j).comp (fderiv ℝ (ψ j) y)) =
            ∑ j ∈ S, (A' j - A j).comp (fderiv ℝ (ψ j) y) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ext v; simp
        rw [hsub_eq]
        calc ‖∑ j ∈ S, (A' j - A j).comp (fderiv ℝ (ψ j) y)‖
            ≤ ∑ j ∈ S, ‖(A' j - A j).comp (fderiv ℝ (ψ j) y)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ S, ‖A' j - A j‖ * ‖fderiv ℝ (ψ j) y‖ :=
              Finset.sum_le_sum fun j _ => (A' j - A j).opNorm_comp_le _
          _ ≤ ∑ j ∈ S, dist A' A * M j := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hM_le j y hy) (norm_nonneg _)
                dist_nonneg
              rw [← dist_eq_norm]
              exact BoundedContinuousFunction.dist_coe_le_dist j
          _ = dist A' A * sumM := (Finset.mul_sum _ _ _).symm
          _ ≤ dist A' A * (1 + sumM) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
          _ < (m / (1 + sumM)) * (1 + sumM) :=
              mul_lt_mul_of_pos_right hdist_lt (by linarith)
          _ = m := div_mul_cancel₀ m (by linarith)
          _ ≤ ‖fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y‖ := hy₀_min hy
      intro h0
      rw [h0, zero_sub, norm_neg] at hdiff_lt
      exact lt_irrefl _ hdiff_lt
    · -- Density of `G t`
      rw [Metric.dense_iff]
      intro A ε hε
      let g : Euc n → (Euc n →L[ℝ] Euc 2) :=
        fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm)
      have hsmoothA : ContDiffOn ℝ ∞ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm)
          (Metric.ball q r') :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiff_buildMap φ A).comp_contMDiffOn hsymm_mdiff)
      have hg_smooth : ContDiffOn ℝ ∞ g (Metric.ball q r') :=
        ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hsmoothA).2
      have hg_diff : ∀ y ∈ Metric.closedBall q r, DifferentiableAt ℝ g y := fun y hy =>
        (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp hg_smooth).1 y
          (hcb_ball hy)).differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_ball hy))
      have hdg_norm_cont : ContinuousOn (fun y => ‖fderiv ℝ g y‖) (Metric.closedBall q r) :=
        (((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp
          hg_smooth).2.continuousOn.norm).mono hcb_ball
      obtain ⟨y₁, _, hy₁_max⟩ :=
        (isCompact_closedBall q r).exists_isMaxOn ⟨q, Metric.mem_closedBall_self hr_pos.le⟩
          hdg_norm_cont
      set C₀ : ℝ := ‖fderiv ℝ g y₁‖
      have hlip : ∀ y₁' ∈ Metric.closedBall q r, ∀ y₂ ∈ Metric.closedBall q r,
          ‖g y₁' - g y₂‖ ≤ C₀ * ‖y₁' - y₂‖ := fun y₁' hy₁' y₂ hy₂ =>
        Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff
          (fun y hy => hy₁_max hy)
          (convex_closedBall q r) hy₂ hy₁'
      have hC₀_nonneg : 0 ≤ C₀ := norm_nonneg (fderiv ℝ g y₁)
      obtain ⟨B, hB_lt, hB_avoid⟩ :=
        exists_small_shift_avoiding_lipschitz hn hr_pos.le hC₀_nonneg hε hlip
      refine ⟨A + singleCLM i B, ?_, ?_⟩
      · rw [Metric.mem_ball]
        refine ((BoundedContinuousFunction.dist_le (norm_nonneg B)).mpr fun j => ?_).trans_lt hB_lt
        change dist (A j + singleCLM i B j) (A j) ≤ ‖B‖
        rw [dist_eq_norm, add_sub_cancel_left, singleCLM_apply]
        split_ifs
        · exact le_rfl
        · simp
      · intro y hy
        rw [hfderiv_eq (A + singleCLM i B) y (hcb_ball hy)]
        have hadd : ∑ j ∈ S, ((A + singleCLM i B) j).comp (fderiv ℝ (ψ j) y) =
            g y + B := by
          have hsplit : ∑ j ∈ S, ((A + singleCLM i B) j).comp (fderiv ℝ (ψ j) y) =
              (∑ j ∈ S, (A j).comp (fderiv ℝ (ψ j) y)) +
                ∑ j ∈ S, (singleCLM i B j).comp (fderiv ℝ (ψ j) y) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ext v; simp
          dsimp only [g]
          rw [hsplit, ← hfderiv_eq A y (hcb_ball hy)]
          congr 1
          rw [Finset.sum_eq_single i]
          · rw [singleCLM_apply, if_pos rfl, hψ_i_fd y (hcb_ball hy)]
            ext v; simp
          · intro j _ hji
            rw [singleCLM_apply, if_neg hji]
            ext v; simp
          · intro hi; exact (hi (Finset.mem_insert_self i _)).elim
        rw [hadd]
        exact hB_avoid y hy
  -- Apply Baire category theorem in the complete metric space `ParamSpace ι n`
  have _ : CompleteSpace (ParamSpace ι n) := inferInstance
  have _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (ParamSpace ι n) :=
    PseudoMetricSpace.toIsCompletelPseudoMetrizableSpace
  have _ : BaireSpace (ParamSpace ι n) := BaireSpace.of_completelyPseudoMetrizable
  have hdense_inter : Dense (⋂ t : BallIdx, G t) :=
    dense_iInter_of_isOpen (fun t => (hG_open_dense t).1) (fun t => (hG_open_dense t).2)
  obtain ⟨A, hA_mem⟩ := hdense_inter.nonempty
  refine ⟨buildMap φ A, contMDiff_buildMap φ A, fun x => ?_⟩
  set i : ι := φ.ind x trivial
  have hx_int : x ∈ interior {z : M | φ i z = 1} :=
    mem_interior_iff_mem_nhds.mpr (φ.eventuallyEq_one x trivial)
  set y : Euc n := extChartAt (𝓡 n) (φ.c i) x
  have hy_W : y ∈ W i := ⟨x, hx_int, rfl⟩
  obtain ⟨ρ, hρ_pos, hball_W⟩ := Metric.isOpen_iff.mp (hW_open i) y hy_W
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ρ / 3 by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hq_ex : ∀ b : Fin n, ∃ q_b : ℚ,
      y b - (r₀ : ℝ) / (n : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) < y b + (r₀ : ℝ) / (n : ℝ) := fun b =>
    exists_rat_btwn (by have : 0 < (r₀ : ℝ) / (n : ℝ) := div_pos hr₀_pos hn_pos; linarith)
  choose q_rat hq_lo hq_hi using hq_ex
  have hdist_yq : dist y (qPt q_rat) ≤ (r₀ : ℝ) := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsq : ∑ b : Fin n, ‖(y - qPt q_rat) b‖ ^ 2 ≤ (r₀ : ℝ) ^ 2 := by
      calc ∑ b : Fin n, ‖(y - qPt q_rat) b‖ ^ 2
          ≤ ∑ _b : Fin n, ((r₀ : ℝ) / (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hb : ‖(y - qPt q_rat) b‖ ≤ (r₀ : ℝ) / (n : ℝ) := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
              change -((r₀ : ℝ) / (n : ℝ)) ≤ y b - (q_rat b : ℝ) ∧
                y b - (q_rat b : ℝ) ≤ (r₀ : ℝ) / (n : ℝ)
              constructor <;> linarith [hq_lo b, hq_hi b]
            exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (n : ℝ) * ((r₀ : ℝ) / (n : ℝ)) ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
        _ = (r₀ : ℝ) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ (r₀ : ℝ) ^ 2 := div_le_self (sq_nonneg _) (by exact_mod_cast hn)
    calc √(∑ b : Fin n, ‖(y - qPt q_rat) b‖ ^ 2)
        ≤ √((r₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (r₀ : ℝ) := Real.sqrt_sq hr₀_pos.le
  have hcb_sub : Metric.closedBall (qPt q_rat) (r₀ : ℝ) ⊆ W i := fun z hz => by
    refine hball_W ?_
    rw [Metric.mem_ball]
    calc dist z y ≤ dist z (qPt q_rat) + dist (qPt q_rat) y := dist_triangle _ _ _
      _ = dist z (qPt q_rat) + dist y (qPt q_rat) := by rw [dist_comm (qPt q_rat) y]
      _ ≤ (r₀ : ℝ) + (r₀ : ℝ) := add_le_add hz hdist_yq
      _ < ρ := by linarith
  let t₀ : BallIdx := ⟨(i, q_rat, r₀), hr₀_pos, hcb_sub⟩
  have hfd_ne : fderiv ℝ (buildMap φ A ∘ (extChartAt (𝓡 n) (φ.c i)).symm) y ≠ 0 :=
    (Set.mem_iInter.mp hA_mem t₀) y (Metric.mem_closedBall.mpr hdist_yq)
  exact mfderiv_ne_zero_of_fderiv_comp_symm_ne_zero (contMDiff_buildMap φ A)
    (φ.mem_chartAt_ind_source x trivial) hfd_ne

end

end OMA.P_mo_423475

open scoped Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_423475.main := by
  intro n hn M _ _ _ _ _
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  rcases SmoothBumpCovering.exists_isSubordinate (𝓡 n) isClosed_univ fun (_ : M) _ => Filter.univ_mem
    with ⟨ι, φ, -⟩
  have : Countable ι := by
    obtain ⟨K, hKc, hKu⟩ := SigmaCompactSpace.exists_compact_covering (X := M)
    have huniv : (Set.univ : Set ι) =
        ⋃ k : ℕ, {i : ι | (Function.support (φ i) ∩ K k).Nonempty} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      obtain ⟨x, hx⟩ := (φ i).nonempty_support
      have hxU : x ∈ ⋃ k : ℕ, K k := by rw [hKu]; trivial
      rcases Set.mem_iUnion.mp hxU with ⟨k, hxk⟩
      exact ⟨k, x, hx, hxk⟩
    have hcount_univ : (Set.univ : Set ι).Countable := by
      rw [huniv]
      exact Set.countable_iUnion fun k =>
        (φ.locallyFinite.finite_nonempty_inter_compact (hKc k)).countable
    exact Set.countable_univ_iff.mp hcount_univ
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  classical
  exact OMA.P_mo_423475.exists_smooth_nonzero_mfderiv_of_covering hn φ
