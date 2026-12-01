import OMAStatements.S_mo_495930
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators

namespace OMA_mo_495930

private abbrev I01 : Type := Set.Icc (0 : ℝ) 1

private def φExt (φ : I01 → ℝ) (u : ℝ) : ℝ :=
  φ ⟨max 0 (min 1 u), by constructor <;> simp⟩

private lemma continuous_φExt {φ : I01 → ℝ} (hφ : Continuous φ) : Continuous (φExt φ) := by
  refine hφ.comp (Continuous.subtype_mk ?_ _)
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma φExt_eq {φ : I01 → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    φExt φ u = φ ⟨u, hu0, hu1⟩ := by
  simp [φExt, min_eq_right hu1, max_eq_right hu0]

private def InSpanClosure (φ : I01 → ℝ) (g : C(I01, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ h ∈ Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ), ∀ t : I01, |g t - h t| < ε

private lemma inSpanClosure_of_mem {φ : I01 → ℝ} {g : C(I01, ℝ)}
    (hg : g ∈ Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ)) :
    InSpanClosure φ g :=
  fun ε hε => ⟨g, hg, fun t => by simpa using hε⟩

private lemma inSpanClosure_zero {φ : I01 → ℝ} : InSpanClosure φ 0 :=
  inSpanClosure_of_mem (Submodule.zero_mem _)

private lemma inSpanClosure_add {φ : I01 → ℝ} {f g : C(I01, ℝ)}
    (hf : InSpanClosure φ f) (hg : InSpanClosure φ g) :
    InSpanClosure φ (f + g) := by
  intro ε hε
  obtain ⟨hf_h, hf_mem, hf_lt⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨hg_h, hg_mem, hg_lt⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨hf_h + hg_h, Submodule.add_mem _ hf_mem hg_mem, fun t => ?_⟩
  have h1 := hf_lt t
  have h2 := hg_lt t
  calc |(f + g) t - (hf_h + hg_h) t|
      = |(f t - hf_h t) + (g t - hg_h t)| := by simp; ring_nf
    _ ≤ |f t - hf_h t| + |g t - hg_h t| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma inSpanClosure_smul {φ : I01 → ℝ} (c : ℝ) {f : C(I01, ℝ)}
    (hf : InSpanClosure φ f) : InSpanClosure φ (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simpa using inSpanClosure_zero ε hε
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨h, h_mem, h_lt⟩ := hf (ε / |c|) (div_pos hε hc_pos)
    refine ⟨c • h, Submodule.smul_mem _ c h_mem, fun t => ?_⟩
    have ht := h_lt t
    calc |(c • f) t - (c • h) t|
        = |c * (f t - h t)| := by simp [mul_sub]
      _ = |c| * |f t - h t| := abs_mul _ _
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left ht hc_pos
      _ = ε := mul_div_cancel₀ ε (abs_ne_zero.mpr hc)

private lemma inSpanClosure_sum {ι : Type*} {φ : I01 → ℝ} (s : Finset ι)
    (f : ι → C(I01, ℝ)) (hf : ∀ i ∈ s, InSpanClosure φ (f i)) :
    InSpanClosure φ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpanClosure_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSpanClosure_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma inSpanClosure_of_approx {φ : I01 → ℝ} {g : C(I01, ℝ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : C(I01, ℝ), InSpanClosure φ f ∧ ∀ t : I01, |g t - f t| < ε) :
    InSpanClosure φ g := by
  intro ε hε
  obtain ⟨f, hf_in, hf_lt⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨h0, h0_mem, h0_lt⟩ := hf_in (ε / 2) (half_pos hε)
  refine ⟨h0, h0_mem, fun t => ?_⟩
  have h1 := hf_lt t
  have h2 := h0_lt t
  calc |g t - h0 t|
      = |(g t - f t) + (f t - h0 t)| := by ring_nf
    _ ≤ |g t - f t| + |f t - h0 t| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma affineFamily_mem_of_bounds {φ : I01 → ℝ} (hφ : Continuous φ)
    {δ a x : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 4)
    (ha : a ∈ Set.Icc δ (1 - δ)) (hx : |x| < δ) :
    (⟨fun t : I01 => φExt φ (a + x * (t : ℝ)), by
        refine (continuous_φExt hφ).comp ?_
        exact continuous_const.add (continuous_const.mul continuous_subtype_val)⟩ : C(I01, ℝ)) ∈
      OMA.S_mo_495930.AffineFamily φ := by
  have hx0 : -δ < x := (abs_lt.mp hx).1
  have hx1 : x < δ := (abs_lt.mp hx).2
  refine ⟨a, x, by linarith [ha.1], by linarith [ha.2], by linarith [ha.1],
    by linarith [ha.2], fun t => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h0 : 0 ≤ a + x * (t : ℝ) := by nlinarith [ha.1]
  have h1 : a + x * (t : ℝ) ≤ 1 := by nlinarith [ha.2]
  exact φExt_eq h0 h1

private lemma inSpanClosure_integral {φ : I01 → ℝ} (hφ : Continuous φ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hx : |x| < δ) :
    ∃ Φ : C(I01, ℝ),
      (∀ t : I01, Φ t = ∫ a in δ..(1 - δ), ψ a * φExt φ (a + x * (t : ℝ))) ∧
      InSpanClosure φ Φ := by
  let F : ℝ × I01 → ℝ := fun p => ψ p.1 * φExt φ (p.1 + x * (p.2 : ℝ))
  have hF_cont : Continuous F := by
    refine (hψ.comp continuous_fst).mul ((continuous_φExt hφ).comp ?_)
    exact continuous_fst.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  let K : Set (ℝ × I01) := Set.Icc δ (1 - δ) ×ˢ Set.univ
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hF_unif : UniformContinuousOn F K :=
    hK_cpt.uniformContinuousOn_of_continuous hF_cont.continuousOn
  have hL : 0 < 1 - 2 * δ := by linarith
  have hΦ_cont : Continuous (fun t : I01 => ∫ a in δ..(1 - δ), F (a, t)) := by
    rw [Metric.continuous_iff]
    intro t ε hε
    have hη : 0 < ε / (2 * (1 - 2 * δ)) := div_pos hε (by positivity)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif _ hη
    refine ⟨ρ, hρ_pos, fun t' ht' => ?_⟩
    have h_int1 : IntervalIntegrable (fun a => F (a, t')) MeasureTheory.volume δ (1 - δ) :=
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    have h_int2 : IntervalIntegrable (fun a => F (a, t)) MeasureTheory.volume δ (1 - δ) :=
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub h_int1 h_int2]
    have h_bound : ∀ a ∈ Set.uIoc δ (1 - δ), ‖F (a, t') - F (a, t)‖ ≤ ε / (2 * (1 - 2 * δ)) := by
      intro a ha
      rw [Set.uIoc_of_le (by linarith)] at ha
      have ha' : a ∈ Set.Icc δ (1 - δ) := Set.Ioc_subset_Icc_self ha
      have hdist : dist (a, t') (a, t) < ρ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact ht'
      have h1 : |F (a, t') - F (a, t)| < ε / (2 * (1 - 2 * δ)) := by
        simpa [Real.dist_eq] using hρ (a, t') ⟨ha', Set.mem_univ _⟩ (a, t) ⟨ha', Set.mem_univ _⟩ hdist
      exact le_of_lt (by simpa [Real.norm_eq_abs] using h1)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h_bound
    rw [Real.norm_eq_abs] at hnorm
    have h_pos_len : 0 < 1 - δ - δ := by linarith
    have habs : |1 - δ - δ| = 1 - 2 * δ := by
      rw [abs_of_pos h_pos_len]
      ring
    rw [habs] at hnorm
    calc |∫ a in δ..(1 - δ), (F (a, t') - F (a, t))|
        ≤ ε / (2 * (1 - 2 * δ)) * (1 - 2 * δ) := hnorm
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨⟨fun t => ∫ a in δ..(1 - δ), F (a, t), hΦ_cont⟩, fun t => rfl, ?_⟩
  intro ε hε
  have hη : 0 < ε / (2 * (1 - 2 * δ)) := div_pos hε (by positivity)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hF_unif _ hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - 2 * δ) / ρ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : 0 < (1 - 2 * δ) / ρ := div_pos hL hρ_pos
    linarith
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let Δ : ℝ := (1 - 2 * δ) / N
  have hΔ_pos : 0 < Δ := div_pos hL hNR
  have hΔ_lt : Δ < ρ := by
    rw [div_lt_iff₀ hNR]
    rw [div_lt_iff₀ hρ_pos] at hN
    linarith
  let pts : ℕ → ℝ := fun j => δ + (j : ℝ) * Δ
  have hpts_mem : ∀ j ≤ N, pts j ∈ Set.Icc δ (1 - δ) := by
    intro j hj
    have hjR : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
    constructor
    · dsimp [pts]; nlinarith [hΔ_pos]
    · dsimp [pts]
      have : (j : ℝ) * Δ ≤ (N : ℝ) * Δ := mul_le_mul_of_nonneg_right hjR hΔ_pos.le
      have hNΔ : (N : ℝ) * Δ = 1 - 2 * δ := by
        dsimp [Δ]; field_simp
      linarith
  let S_N : C(I01, ℝ) := ∑ j ∈ Finset.range N, (Δ * ψ (pts j)) •
    (⟨fun t : I01 => φExt φ (pts j + x * (t : ℝ)), by
        refine (continuous_φExt hφ).comp ?_
        exact continuous_const.add (continuous_const.mul continuous_subtype_val)⟩ : C(I01, ℝ))
  have hS_mem : S_N ∈ Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ) := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (affineFamily_mem_of_bounds hφ hδ0 hδ1
      (hpts_mem j (le_of_lt (Finset.mem_range.mp hj))) hx)
  refine ⟨S_N, hS_mem, fun t => ?_⟩
  have hF_int : ∀ a b : ℝ, IntervalIntegrable (fun u => F (u, t)) MeasureTheory.volume a b :=
    fun a b => (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
  have hsum_int :
      (∑ j ∈ Finset.range N, ∫ u in pts j..pts (j + 1), F (u, t)) =
        ∫ u in pts 0..pts N, F (u, t) :=
    intervalIntegral.sum_integral_adjacent_intervals fun j _ => hF_int _ _
  have hpts0 : pts 0 = δ := by simp [pts]
  have hptsN : pts N = 1 - δ := by
    dsimp [pts, Δ]; field_simp; ring
  rw [hpts0, hptsN] at hsum_int
  have hSN_eval : S_N t =
      ∑ j ∈ Finset.range N, ∫ u in pts j..pts (j + 1), F (pts j, t) := by
    simp only [S_N, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : pts (j + 1) - pts j = Δ := by
      dsimp [pts]; push_cast; ring
    rw [hdiff]
    dsimp [F]
    ring
  change |(∫ a in δ..(1 - δ), F (a, t)) - S_N t| < ε
  rw [← hsum_int, hSN_eval, ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ j ∈ Finset.range N,
      |(∫ u in pts j..pts (j + 1), F (u, t)) - ∫ u in pts j..pts (j + 1), F (pts j, t)| ≤
        (ε / (2 * (1 - 2 * δ))) * Δ := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hF_int _ _) intervalIntegrable_const]
    have h_bd : ∀ u ∈ Set.uIoc (pts j) (pts (j + 1)),
        ‖F (u, t) - F (pts j, t)‖ ≤ ε / (2 * (1 - 2 * δ)) := by
      intro u hu
      have hle : pts j ≤ pts (j + 1) := by dsimp [pts]; push_cast; linarith
      rw [Set.uIoc_of_le hle] at hu
      have hu_icc : u ∈ Set.Icc (pts j) (pts (j + 1)) := Set.Ioc_subset_Icc_self hu
      have hu_mem : u ∈ Set.Icc δ (1 - δ) :=
        ⟨le_trans (hpts_mem j hjN.le).1 hu_icc.1, le_trans hu_icc.2 (hpts_mem (j + 1) hjN).2⟩
      have hdist : dist (u, t) (pts j, t) < ρ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (u - pts j))]
        have hdiff : pts (j + 1) - pts j = Δ := by dsimp [pts]; push_cast; ring
        have : |u - pts j| ≤ Δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu_icc.1)]
          linarith [hu_icc.2]
        exact lt_of_le_of_lt this hΔ_lt
      have h1 := hρ (u, t) ⟨hu_mem, Set.mem_univ _⟩ (pts j, t)
        ⟨hpts_mem j hjN.le, Set.mem_univ _⟩ hdist
      rw [Real.dist_eq, ← Real.norm_eq_abs] at h1
      exact le_of_lt h1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const h_bd
    rw [Real.norm_eq_abs] at hnorm
    have hdiff : |pts (j + 1) - pts j| = Δ := by
      have : pts (j + 1) - pts j = Δ := by dsimp [pts]; push_cast; ring
      rw [this, abs_of_pos hΔ_pos]
    rwa [hdiff] at hnorm
  calc |∑ j ∈ Finset.range N,
          ((∫ u in pts j..pts (j + 1), F (u, t)) - ∫ u in pts j..pts (j + 1), F (pts j, t))|
      ≤ ∑ j ∈ Finset.range N,
          |(∫ u in pts j..pts (j + 1), F (u, t)) - ∫ u in pts j..pts (j + 1), F (pts j, t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, (ε / (2 * (1 - 2 * δ))) * Δ :=
        Finset.sum_le_sum hterm_bound
    _ = N * ((ε / (2 * (1 - 2 * δ))) * Δ) := by simp
    _ = ε / 2 := by
      dsimp [Δ]
      field_simp
    _ < ε := half_lt_self hε

private lemma vandermonde_eval_sum {k : ℕ} (w : Fin (k + 1) → ℝ) (hw : Function.Injective w)
    (Q : Polynomial ℝ) (hQ : Q.degree < (k + 1 : ℕ)) :
    (∑ j : Fin (k + 1), (∏ m ∈ Finset.univ.erase j, (w j - w m))⁻¹ * Q.eval (w j)) =
      Q.coeff k := by
  have hQ' : Q.degree < ((Finset.univ : Finset (Fin (k + 1))).card : ℕ) := by
    simpa using hQ
  have h_eq := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (k + 1))))
    (v := w) hw.injOn hQ'
  have hcoeff := congr_arg (fun p : Polynomial ℝ => p.coeff k) h_eq
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  congr 1
  have hdeg : (Lagrange.basis Finset.univ w j).natDegree = k := by
    rw [Lagrange.natDegree_basis hw.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hc_eq : (Lagrange.basis Finset.univ w j).coeff k =
      (∏ m ∈ Finset.univ.erase j, (w j - w m))⁻¹ := by
    calc (Lagrange.basis Finset.univ w j).coeff k
        = (Lagrange.basis Finset.univ w j).coeff (Lagrange.basis Finset.univ w j).natDegree := by
          rw [hdeg]
      _ = (Lagrange.basis Finset.univ w j).leadingCoeff := rfl
      _ = (∏ m ∈ Finset.univ.erase j, (w j - w m))⁻¹ :=
          Lagrange.leadingCoeff_basis hw.injOn (Finset.mem_univ j)
  exact hc_eq.symm

private lemma exists_nodes_of_nonPolynomial {φ : I01 → ℝ} (hφ : Continuous φ)
    (hnp : OMA.S_mo_495930.NonPolynomial φ) {k : ℕ} (_hk : 1 ≤ k) :
    ∃ (w : Fin (k + 1) → ℝ) (c : Fin (k + 1) → ℝ),
      (∀ j, w j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ Q : Polynomial ℝ, Q.degree < (k + 1 : ℕ) → ∑ j, c j * Q.eval (w j) = Q.coeff k) ∧
      ∑ j, c j * φExt φ (w j) ≠ 0 := by
  let u0 : Fin k → ℝ := fun i => ((i : ℝ) + 1) / ((k : ℝ) + 1)
  have hu0_inj : Function.Injective u0 := by
    intro i j hij
    dsimp [u0] at hij
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hk_pos.ne'] at hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij))
  have hu0_mem : ∀ i, u0 i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    constructor
    · dsimp [u0]; positivity
    · dsimp [u0]; rw [div_lt_one hk_pos]
      have : (i : ℕ) < k := i.isLt
      exact_mod_cast Nat.succ_lt_succ this
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ u0 (fun i => φExt φ (u0 i))
  have hP_deg : P.degree < (k : ℕ) := by
    dsimp [P]
    simpa using Lagrange.degree_interpolate_lt (fun i => φExt φ (u0 i))
      (s := (Finset.univ : Finset (Fin k))) (v := u0) hu0_inj.injOn
  have hv_ex : ∃ v ∈ Set.Ioo (0 : ℝ) 1, φExt φ v ≠ P.eval v := by
    by_contra h_all
    push Not at h_all
    obtain ⟨t0, ht0⟩ := hnp P
    have h_eq_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, φExt φ t = P.eval t := by
      have h_closed : IsClosed {t : ℝ | φExt φ t = P.eval t} :=
        isClosed_eq (continuous_φExt hφ) P.continuous
      have h_sub : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | φExt φ t = P.eval t} := h_all
      have h_cl := h_closed.closure_subset_iff.mpr h_sub
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h_cl
      exact fun t ht => h_cl ht
    have h0 := h_eq_Icc (t0 : ℝ) t0.2
    rw [φExt_eq t0.2.1 t0.2.2] at h0
    exact ht0 h0
  obtain ⟨v, hv_mem, hv_ne⟩ := hv_ex
  have hv_not_u0 : ∀ i : Fin k, u0 i ≠ v := by
    intro i hi
    have h1 : P.eval (u0 i) = φExt φ (u0 i) :=
      Lagrange.eval_interpolate_at_node (fun i => φExt φ (u0 i)) hu0_inj.injOn (Finset.mem_univ i)
    rw [hi] at h1
    exact hv_ne h1.symm
  let w : Fin (k + 1) → ℝ := Fin.snoc u0 v
  have hw_inj : Function.Injective w := by
    intro a b hab
    dsimp [w] at hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hv_not_u0 b')
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hv_not_u0 a')
      | cast b' =>
        simp only [Fin.snoc_castSucc] at hab
        rw [hu0_inj hab]
  have hw_mem : ∀ j, w j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [w] using hv_mem
    · simpa [w] using hu0_mem j'
  let c : Fin (k + 1) → ℝ := fun j => (∏ m ∈ Finset.univ.erase j, (w j - w m))⁻¹
  have hc_ne : c (Fin.last k) ≠ 0 := by
    dsimp [c]
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun m hm => ?_)
    rw [Finset.mem_erase] at hm
    exact sub_ne_zero.mpr (hw_inj.ne hm.1.symm)
  have hQ_eval : ∀ Q : Polynomial ℝ, Q.degree < (k + 1 : ℕ) → ∑ j, c j * Q.eval (w j) = Q.coeff k :=
    fun Q hQ => vandermonde_eval_sum w hw_inj Q hQ
  have hP_deg' : P.degree < (k + 1 : ℕ) :=
    lt_trans hP_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hP_coeff : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt hP_deg
  have hP_sum : ∑ j, c j * P.eval (w j) = 0 := by
    rw [hQ_eval P hP_deg', hP_coeff]
  refine ⟨w, c, hw_mem, hQ_eval, ?_⟩
  intro h_zero
  have hdiff : ∑ j : Fin (k + 1), c j * (φExt φ (w j) - P.eval (w j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h_zero, hP_sum, sub_zero]
  rw [Fin.sum_univ_castSucc] at hdiff
  have hfirst : ∑ i : Fin k, c i.castSucc * (φExt φ (w i.castSucc) - P.eval (w i.castSucc)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : w i.castSucc = u0 i := by simp [w]
    have hPi : P.eval (u0 i) = φExt φ (u0 i) :=
      Lagrange.eval_interpolate_at_node (fun i => φExt φ (u0 i)) hu0_inj.injOn (Finset.mem_univ i)
    rw [hi, hPi, sub_self, mul_zero]
  rw [hfirst, zero_add] at hdiff
  have hlast : w (Fin.last k) = v := by simp [w]
  rw [hlast] at hdiff
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hc_ne h1
  · exact hv_ne (sub_eq_zero.mp h2)

private noncomputable def tent (ε y : ℝ) : ℝ := max 0 (1 - |y| / ε) / ε

private lemma continuous_tent {ε : ℝ} : Continuous (tent ε) :=
  ((continuous_const.max (continuous_const.sub (continuous_abs.div_const ε))).div_const ε)

private lemma tent_nonneg {ε y : ℝ} (hε : 0 < ε) : 0 ≤ tent ε y :=
  div_nonneg (le_max_left _ _) hε.le

private lemma tent_eq_zero_of_abs_ge {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) :
    tent ε y = 0 := by
  dsimp [tent]
  have h1 : 1 ≤ |y| / ε := (one_le_div hε).mpr hy
  rw [max_eq_left (sub_nonpos.mpr h1), zero_div]

private lemma integral_tent {ε : ℝ} (hε : 0 < ε) : ∫ y in (-ε)..ε, tent ε y = 1 := by
  have hcont : Continuous (tent ε) := continuous_tent
  have hint1 : IntervalIntegrable (tent ε) MeasureTheory.volume (-ε) 0 :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (tent ε) MeasureTheory.volume 0 ε :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ y in (-ε)..0, tent ε y = 1 / 2 := by
    have hcongr : Set.EqOn (tent ε) (fun y => (1 + y / ε) / ε) (Set.uIcc (-ε) 0) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have habs : |y| = -y := abs_of_nonpos hy.2
      have hnonneg : 0 ≤ 1 + y / ε := by
        have : -1 ≤ y / ε := (le_div_iff₀ hε).mpr (by linarith [hy.1])
        linarith
      dsimp [tent]
      rw [habs, neg_div, sub_neg_eq_add, max_eq_right hnonneg]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ y ∈ Set.uIcc (-ε) 0,
        HasDerivAt (fun y => (y + y ^ 2 / (2 * ε)) / ε) ((1 + y / ε) / ε) y := by
      intro y _
      have h1 := ((hasDerivAt_id' y).add ((hasDerivAt_pow 2 y).div_const (2 * ε))).div_const ε
      have h2 : (1 + 2 * y / (2 * ε)) / ε = (1 + y / ε) / ε := by
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp
      simpa [h2] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add (continuous_id.div_const ε)).div_const ε |>.intervalIntegrable _ _)]
    field_simp; ring
  have hright : ∫ y in 0..ε, tent ε y = 1 / 2 := by
    have hcongr : Set.EqOn (tent ε) (fun y => (1 - y / ε) / ε) (Set.uIcc 0 ε) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have habs : |y| = y := abs_of_nonneg hy.1
      have hnonneg : 0 ≤ 1 - y / ε := by
        have : y / ε ≤ 1 := (div_le_one hε).mpr hy.2
        linarith
      dsimp [tent]
      rw [habs, max_eq_right hnonneg]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ y ∈ Set.uIcc 0 ε,
        HasDerivAt (fun y => (y - y ^ 2 / (2 * ε)) / ε) ((1 - y / ε) / ε) y := by
      intro y _
      have h1 := ((hasDerivAt_id' y).sub ((hasDerivAt_pow 2 y).div_const (2 * ε))).div_const ε
      have h2 : (1 - 2 * y / (2 * ε)) / ε = (1 - y / ε) / ε := by
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp
      simpa [h2] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_id.div_const ε)).div_const ε |>.intervalIntegrable _ _)]
    field_simp; ring
  rw [hleft, hright]; norm_num

private noncomputable def iterInt (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => g x
  | m + 1, x => ∫ t in (-1 : ℝ)..x, iterInt g m t

private lemma iterInt_cont_and_deriv {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ m, Continuous (iterInt g m) ∧ ∀ x, HasDerivAt (iterInt g (m + 1)) (iterInt g m x) x := by
  intro m
  induction m with
  | zero =>
    refine ⟨hg, fun x => ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  | succ m ih =>
    have hcont : Continuous (iterInt g (m + 1)) :=
      continuous_iff_continuousAt.mpr fun x => (ih.2 x).continuousAt
    refine ⟨hcont, fun x => ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma iterInt_tent_eq_zero_left {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ m x, x ≤ -ε → iterInt (tent ε) m x = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx
    apply tent_eq_zero_of_abs_ge hε0
    rw [abs_of_nonpos (by linarith)]
    linarith
  | succ m ih =>
    intro x hx
    change ∫ t in (-1 : ℝ)..x, iterInt (tent ε) m t = 0
    have hcongr : Set.EqOn (iterInt (tent ε) m) (fun _ => (0 : ℝ)) (Set.uIcc (-1) x) := by
      intro t ht
      rcases le_total (-1 : ℝ) x with h1x | hx1
      · rw [Set.uIcc_of_le h1x] at ht
        exact ih t (le_trans ht.2 hx)
      · rw [Set.uIcc_of_ge hx1] at ht
        exact ih t (le_trans ht.2 (by linarith))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma iterInt_tent_poly_right {ε : ℝ} (hε0 : 0 < ε) :
    ∀ m : ℕ, ∃ Q : Polynomial ℝ, Q.degree < (m : ℕ) ∧ ∀ x, ε ≤ x → iterInt (tent ε) m x = Q.eval x := by
  intro m
  induction m with
  | zero =>
    refine ⟨0, by simp, fun x hx => ?_⟩
    dsimp [iterInt]
    simp only [Polynomial.eval_zero]
    apply tent_eq_zero_of_abs_ge hε0
    rw [abs_of_nonneg (by linarith)]
    exact hx
  | succ m ih =>
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := ih
    have hm_cont : Continuous (iterInt (tent ε) m) := (iterInt_cont_and_deriv continuous_tent m).1
    let c0 : ℝ := ∫ t in (-1 : ℝ)..ε, iterInt (tent ε) m t
    let P_ant : Polynomial ℝ :=
      ∑ r ∈ Finset.range m, Polynomial.C (Q.coeff r / ((r : ℝ) + 1)) * Polynomial.X ^ (r + 1)
    let Q' : Polynomial ℝ := Polynomial.C c0 + P_ant - Polynomial.C (P_ant.eval ε)
    have hP_deg : P_ant.degree ≤ m := by
      refine (Polynomial.degree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro r hr
      have hr' : r < m := Finset.mem_range.mp hr
      calc (Polynomial.C (Q.coeff r / ((r : ℝ) + 1)) * Polynomial.X ^ (r + 1)).degree
          ≤ (Polynomial.C (Q.coeff r / ((r : ℝ) + 1))).degree +
              (Polynomial.X ^ (r + 1) : Polynomial ℝ).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (r + 1 : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le _
        _ ≤ (m : ℕ) := by exact_mod_cast (by omega : 0 + (r + 1) ≤ m)
    have hQ'_deg : Q'.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      have h1 : (Polynomial.C c0 + P_ant).degree ≤ m :=
        (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_le.trans (by simp)) hP_deg)
      have h2 : Q'.degree ≤ m :=
        (Polynomial.degree_sub_le _ _).trans (max_le h1 (Polynomial.degree_C_le.trans (by simp)))
      exact lt_of_le_of_lt h2 (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    refine ⟨Q', hQ'_deg, fun x hx => ?_⟩
    change ∫ t in (-1 : ℝ)..x, iterInt (tent ε) m t = Q'.eval x
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm_cont.intervalIntegrable (-1) ε) (hm_cont.intervalIntegrable ε x)]
    have h_eq : Set.EqOn (iterInt (tent ε) m) (fun t => Q.eval t) (Set.uIcc ε x) := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hQ_eq t ht.1
    rw [intervalIntegral.integral_congr h_eq]
    have h_deriv : ∀ t ∈ Set.uIcc ε x, HasDerivAt (fun t => P_ant.eval t) (Q.eval t) t := by
      intro t _
      have hsum_deriv : HasDerivAt (fun t => ∑ r ∈ Finset.range m,
          (Q.coeff r / ((r : ℝ) + 1)) * t ^ (r + 1))
          (∑ r ∈ Finset.range m, Q.coeff r * t ^ r) t := by
        refine HasDerivAt.fun_sum fun r _ => ?_
        have h1 := (hasDerivAt_pow (r + 1) t).const_mul (Q.coeff r / ((r : ℝ) + 1))
        have h2 : (Q.coeff r / ((r : ℝ) + 1)) * (((r + 1 : ℕ) : ℝ) * t ^ (r + 1 - 1)) =
            Q.coeff r * t ^ r := by
          simp only [Nat.add_sub_cancel]
          push_cast
          have hne : (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        simpa only [h2] using h1
      have hP_eval : (fun t => P_ant.eval t) =
          fun t => ∑ r ∈ Finset.range m, (Q.coeff r / ((r : ℝ) + 1)) * t ^ (r + 1) := by
        ext t
        simp [P_ant, Polynomial.eval_finsetSum]
      have hQ_eval : Q.eval t = ∑ r ∈ Finset.range m, Q.coeff r * t ^ r := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · have hnd : Q.natDegree < m := by
            rw [Polynomial.degree_eq_natDegree hQ0] at hQ_deg
            exact WithBot.coe_lt_coe.mp hQ_deg
          rw [Polynomial.eval_eq_sum_range' hnd]
      rw [hP_eval, hQ_eval]
      exact hsum_deriv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (Q.continuous.intervalIntegrable ε x)]
    simp only [Q', Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    dsimp [c0]
    ring

private def HasDerivSeq (D : ℕ → ℝ → ℝ) (k : ℕ) : Prop :=
  (∀ m < k, ∀ x, HasDerivAt (D m) (D (m + 1) x) x) ∧ Continuous (D k)

private noncomputable def iterBoxInt : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k + 1, f => iterBoxInt k (fun θ => ∫ t in (0 : ℝ)..1, f (θ + t))

private lemma iterBoxInt_const (k : ℕ) (c : ℝ) :
    iterBoxInt k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [iterBoxInt]
    simp_rw [intervalIntegral.integral_const, sub_zero, one_smul]
    exact ih

private lemma iterBoxInt_const_mul {k : ℕ} (c : ℝ) (f : ℝ → ℝ) :
    iterBoxInt k (fun θ => c * f θ) = c * iterBoxInt k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    dsimp [iterBoxInt]
    simp_rw [intervalIntegral.integral_const_mul]
    exact ih (fun θ => ∫ t in (0 : ℝ)..1, f (θ + t))

private lemma continuous_shift_integral {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun y => ∫ t in (0 : ℝ)..1, f (y + t)) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hcont : Continuous (fun p : ℝ × ℝ => f (p.1 + p.2)) :=
    hf.comp (continuous_fst.add continuous_snd)
  have hK : IsCompact (Set.Icc (y - 1) (y + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif := hK.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hunif _ (half_pos hε)
  refine ⟨min 1 ρ, lt_min zero_lt_one hρ_pos, fun y' hy' => ?_⟩
  have hy'_mem : y' ∈ Set.Icc (y - 1) (y + 1) := by
    rw [Real.dist_eq] at hy'
    have := lt_of_lt_of_le hy' (min_le_left _ _)
    constructor <;> linarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
  have hy_mem : y ∈ Set.Icc (y - 1) (y + 1) := ⟨by linarith, by linarith⟩
  have hi1 : IntervalIntegrable (fun t => f (y' + t)) MeasureTheory.volume 0 1 :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f (y + t)) MeasureTheory.volume 0 1 :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f (y' + t) - f (y + t)‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hdist : dist (y', t) (y, t) < ρ := by
      simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hy' (min_le_right _ _)
    have h1 := hρ (y', t) ⟨hy'_mem, ht'⟩ (y, t) ⟨hy_mem, ht'⟩ hdist
    rw [Real.dist_eq, ← Real.norm_eq_abs] at h1
    exact le_of_lt h1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hnorm
  norm_num at hnorm
  linarith

private lemma iterBoxInt_continuous {k : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun y => iterBoxInt k (fun θ => f (y + θ))) := by
  induction k generalizing f with
  | zero => simpa [iterBoxInt] using hf
  | succ k ih =>
    dsimp [iterBoxInt]
    have h_eq : (fun y => iterBoxInt k fun θ => ∫ t in (0 : ℝ)..1, f (y + (θ + t))) =
        fun y => iterBoxInt k fun θ => (fun z => ∫ t in (0 : ℝ)..1, f (z + t)) (y + θ) := by
      ext y; congr 1; ext θ; congr 1; ext t; ring_nf
    rw [h_eq]
    exact ih (continuous_shift_integral hf)

private lemma iterBoxInt_sub {k : ℕ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    iterBoxInt k (fun θ => f θ - g θ) = iterBoxInt k f - iterBoxInt k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    dsimp [iterBoxInt]
    have hsub : (fun θ : ℝ => ∫ t in (0 : ℝ)..1, (f (θ + t) - g (θ + t))) =
        fun θ => (∫ t in (0 : ℝ)..1, f (θ + t)) - ∫ t in (0 : ℝ)..1, g (θ + t) := by
      ext θ
      exact intervalIntegral.integral_sub
        ((hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1)
        ((hg.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1)
    rw [hsub]
    exact ih (continuous_shift_integral hf) (continuous_shift_integral hg)

private lemma iterBoxInt_bound {k : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (M : ℝ) (_hM : 0 ≤ M)
    (hfM : ∀ θ : ℝ, 0 ≤ θ → θ ≤ (k : ℝ) → |f θ| ≤ M) :
    |iterBoxInt k f| ≤ M := by
  induction k generalizing f with
  | zero =>
    dsimp [iterBoxInt]
    exact hfM 0 le_rfl (by positivity)
  | succ k ih =>
    dsimp [iterBoxInt]
    refine ih (continuous_shift_integral hf) fun θ hθ0 hθk => ?_
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f (θ + t)‖ ≤ M := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      apply hfM (θ + t) (by linarith [ht.1])
      push_cast
      linarith [ht.2]
    have hnorm : |∫ t in (0 : ℝ)..1, f (θ + t)| ≤ M * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_one, mul_one] at hnorm
    exact hnorm

private lemma finDiff_pascal (k : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ (k + 1 - m) * ((k + 1).choose m : ℝ) * f m) =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * (f (m + 1) - f m) := by
  have hS1 : (∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f (m + 1)) =
      ∑ j ∈ Finset.range (k + 2),
        (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k + 1 - j) * (k.choose (j - 1) : ℝ) * f j) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp
  have hS2 : -(∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m) =
      ∑ j ∈ Finset.range (k + 2),
        (if j = k + 1 then (0 : ℝ) else (-1 : ℝ) ^ (k + 1 - j) * (k.choose j : ℝ) * f j) := by
    rw [Finset.sum_range_succ _ (k + 1), if_pos rfl, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    rw [if_neg (by omega), show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg, hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < k + 2 := Finset.mem_range.mp hj
  rcases j with _ | j
  · simp
  · by_cases hjk : j + 1 = k + 1
    · have hjk' : j = k := by omega
      subst hjk'
      simp
    · rw [if_neg (Nat.succ_ne_zero j), if_neg hjk]
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
      ring

private lemma finDiff_eq_iterBoxInt : ∀ (k : ℕ) (D : ℕ → ℝ → ℝ), HasDerivSeq D k →
    ∀ y s : ℝ,
      (∑ m ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * D 0 (y + (m : ℝ) * s)) =
        s ^ k * iterBoxInt k (fun θ => D k (y + θ * s)) := by
  intro k
  induction k with
  | zero =>
    intro D _ y s
    simp [iterBoxInt]
  | succ k ih =>
    intro D hD y s
    have h_pascal := finDiff_pascal k (fun m => D 0 (y + (m : ℝ) * s))
    rw [h_pascal]
    let D' : ℕ → ℝ → ℝ := fun m x => D m (x + s) - D m x
    have hD' : HasDerivSeq D' k := by
      refine ⟨fun m hm x => ?_, ?_⟩
      · have h1 := hD.1 m (Nat.lt_succ_of_lt hm) (x + s)
        have h2 := hD.1 m (Nat.lt_succ_of_lt hm) x
        have hcomp : HasDerivAt (fun x => D m (x + s)) (D (m + 1) (x + s)) x := by
          have hcomp0 : HasDerivAt (D m ∘ fun x => x + s) (D (m + 1) (x + s) * 1) x :=
            h1.comp x ((hasDerivAt_id' x).add_const s)
          rw [mul_one] at hcomp0
          exact hcomp0
        exact hcomp.sub h2
      · have hDk_cont : Continuous (D k) :=
          continuous_iff_continuousAt.mpr fun x => (hD.1 k (Nat.lt_succ_self k) x).continuousAt
        dsimp [D']
        exact (hDk_cont.comp (continuous_id.add continuous_const)).sub hDk_cont
    have h_rewrite : (∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) *
          (D 0 (y + ((m + 1 : ℕ) : ℝ) * s) - D 0 (y + (m : ℝ) * s))) =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * D' 0 (y + (m : ℝ) * s) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [D']
      push_cast
      ring_nf
    rw [h_rewrite, ih D' hD' y s]
    have h_ftc : ∀ θ : ℝ,
        D' k (y + θ * s) = s * ∫ t in (0 : ℝ)..1, D (k + 1) (y + (θ + t) * s) := by
      intro θ
      dsimp [D']
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => D k (y + (θ + t) * s)) (s * D (k + 1) (y + (θ + t) * s)) t := by
        intro t _
        have hd := hD.1 k (Nat.lt_succ_self k) (y + (θ + t) * s)
        have hlin : HasDerivAt (fun t => y + (θ + t) * s) s t := by
          have hlin0 : HasDerivAt (fun t => y + (θ + t) * s) (0 + (0 + 1) * s) t :=
            (hasDerivAt_const t y).add (((hasDerivAt_const t θ).add (hasDerivAt_id' t)).mul_const s)
          simpa using hlin0
        have hcomp0 : HasDerivAt (D k ∘ fun t => y + (θ + t) * s)
            (D (k + 1) (y + (θ + t) * s) * s) t := hd.comp t hlin
        rw [mul_comm] at hcomp0
        exact hcomp0
      have hint : IntervalIntegrable (fun t => s * D (k + 1) (y + (θ + t) * s))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul (hD.2.comp
          (continuous_const.add ((continuous_const.add continuous_id).mul continuous_const)))).intervalIntegrable 0 1
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [intervalIntegral.integral_const_mul] at hsub
      have heq1 : y + (θ + 1) * s = y + θ * s + s := by ring
      have heq0 : y + (θ + 0) * s = y + θ * s := by ring
      rw [heq1, heq0] at hsub
      exact hsub.symm
    have h_box : iterBoxInt k (fun θ => D' k (y + θ * s)) =
        s * iterBoxInt (k + 1) (fun θ => D (k + 1) (y + θ * s)) := by
      simp_rw [h_ftc]
      rw [iterBoxInt_const_mul]
      rfl
    rw [h_box]
    ring

private lemma inSpanClosure_monomial {φ : I01 → ℝ} (hφ : Continuous φ)
    (hnp : OMA.S_mo_495930.NonPolynomial φ) (k : ℕ) :
    InSpanClosure φ ⟨fun t : I01 => (t : ℝ) ^ k, continuous_subtype_val.pow k⟩ := by
  by_cases hk : k = 0
  · subst hk
    have hex : ∃ a0 : I01, φ a0 ≠ 0 := by
      by_contra h0
      push Not at h0
      obtain ⟨t0, ht0⟩ := hnp 0
      exact ht0 (by simpa using h0 t0)
    obtain ⟨a0, ha0⟩ := hex
    let g0 : C(I01, ℝ) := ⟨fun _ => φ a0, continuous_const⟩
    have hg0 : g0 ∈ OMA.S_mo_495930.AffineFamily φ :=
      ⟨(a0 : ℝ), 0, a0.2.1, a0.2.2, by linarith [a0.2.1], by linarith [a0.2.2], fun t => by
        simp [g0]⟩
    have h1 : (⟨fun t : I01 => (t : ℝ) ^ 0, continuous_subtype_val.pow 0⟩ : C(I01, ℝ)) =
        (φ a0)⁻¹ • g0 := by
      ext t
      simp [g0, inv_mul_cancel₀ ha0]
    rw [h1]
    exact inSpanClosure_smul _ (inSpanClosure_of_mem (Submodule.subset_span hg0))
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    obtain ⟨w, c, hw_mem, hQ_eval, h_nonzero⟩ := exists_nodes_of_nonPolynomial hφ hnp hk1
    let dmin : ℝ := (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty
      (fun j => min (w j) (1 - w j))
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact lt_min (hw_mem j).1 (sub_pos.mpr (hw_mem j).2)
    let δ : ℝ := min (1 / 8) (dmin / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hw_bounds : ∀ j : Fin (k + 1), 4 * δ ≤ w j ∧ w j ≤ 1 - 4 * δ := by
      intro j
      have h1 : dmin ≤ min (w j) (1 - w j) := Finset.inf'_le _ (Finset.mem_univ j)
      have h2 : 4 * δ ≤ dmin := by
        have : δ ≤ dmin / 4 := min_le_right _ _
        linarith
      constructor <;> linarith [le_trans h2 h1, min_le_left (w j) (1 - w j),
        min_le_right (w j) (1 - w j)]
    have h_abs_c : ∀ j, ∃ δj > 0, ∀ u, |u - w j| ≤ δj →
        |φExt φ u - φExt φ (w j)| ≤
          |∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1)) := by
      intro j
      have hcont := (continuous_φExt hφ).continuousAt (x := w j)
      have hη : 0 < |∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1)) := by
        have hpos1 : 0 < |∑ i, c i * φExt φ (w i)| := abs_pos.mpr h_nonzero
        have hpos2 : 0 < 2 * (∑ i, |c i| + 1) := by
          have : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        exact div_pos hpos1 hpos2
      obtain ⟨δj, hδj_pos, hδj⟩ := Metric.continuousAt_iff.mp hcont _ hη
      refine ⟨δj / 2, half_pos hδj_pos, fun u hu => ?_⟩
      have hdist : dist u (w j) < δj := by
        rw [Real.dist_eq]
        linarith
      exact le_of_lt (by simpa [Real.dist_eq] using hδj hdist)
    choose δj hδj_pos hδj_bd using h_abs_c
    let δmin : ℝ := (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty δj
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun j _ => hδj_pos j
    let ε : ℝ := min δ δmin
    have hε_pos : 0 < ε := lt_min hδ_pos hδmin_pos
    have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let D : ℕ → ℝ → ℝ := fun m u =>
      if m ≤ k then ∑ j : Fin (k + 1), c j * iterInt (tent ε) (k - m) (u - w j) else 0
    let ψ : ℝ → ℝ := D 0
    have hD_seq : HasDerivSeq D k := by
      refine ⟨fun m hm x => ?_, ?_⟩
      · have hm_le : m ≤ k := le_of_lt hm
        have hm1_le : m + 1 ≤ k := hm
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        have h_eq : D m = fun u => ∑ j : Fin (k + 1), c j * iterInt (tent ε) (k - m) (u - w j) := by
          ext u; simp [D, hm_le]
        have h_eq1 : D (m + 1) x =
            ∑ j : Fin (k + 1), c j * iterInt (tent ε) (k - (m + 1)) (x - w j) := by
          simp [D, hm1_le]
        rw [h_eq, h_eq1]
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hd := (iterInt_cont_and_deriv (g := tent ε) continuous_tent (k - (m + 1))).2 (x - w j)
        rw [← hsub] at hd
        have hd_shift : HasDerivAt (fun u => iterInt (tent ε) (k - m) (u - w j))
            (iterInt (tent ε) (k - (m + 1)) (x - w j)) x := by
          have hd0 : HasDerivAt (iterInt (tent ε) (k - m) ∘ fun u => u - w j)
              (iterInt (tent ε) (k - (m + 1)) (x - w j) * 1) x :=
            hd.comp x ((hasDerivAt_id' x).sub_const (w j))
          rw [mul_one] at hd0
          exact hd0
        exact hd_shift.const_mul (c j)
      · have h_eqk : D k = fun u => ∑ j : Fin (k + 1), c j * tent ε (u - w j) := by
          ext u; simp [D, iterInt]
        rw [h_eqk]
        exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_tent.comp (continuous_id.sub continuous_const))
    have hψ_cont : Continuous ψ := by
      simpa [ψ, D] using continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((iterInt_cont_and_deriv continuous_tent k).1.comp
          (continuous_id.sub continuous_const))
    have hψ_supp_left : ∀ u, u ≤ 2 * δ → ψ u = 0 := by
      intro u hu
      simp only [ψ, D, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hle : u - w j ≤ -ε := by
        have := (hw_bounds j).1
        have : ε ≤ δ := min_le_left _ _
        linarith
      rw [iterInt_tent_eq_zero_left hε_pos hε_lt_half k (u - w j) hle, mul_zero]
    have hψ_supp_right : ∀ u, 1 - 2 * δ ≤ u → ψ u = 0 := by
      intro u hu
      simp only [ψ, D, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      obtain ⟨Q, hQ_deg, hQ_eq⟩ := iterInt_tent_poly_right hε_pos k
      have h_eq_poly : (∑ j : Fin (k + 1), c j * iterInt (tent ε) k (u - w j)) =
          ∑ j : Fin (k + 1), c j * (Q.comp (Polynomial.C u - Polynomial.X)).eval (w j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hge : ε ≤ u - w j := by
          have := (hw_bounds j).2
          have : ε ≤ δ := min_le_left _ _
          linarith
        rw [hQ_eq (u - w j) hge, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [h_eq_poly]
      have hcomp_nd : (Q.comp (Polynomial.C u - Polynomial.X)).natDegree < k := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]; exact hk1
        · have hndQ : Q.natDegree < k := by
            rw [Polynomial.degree_eq_natDegree hQ0] at hQ_deg
            exact WithBot.coe_lt_coe.mp hQ_deg
          have hdeg_lin : (Polynomial.C u - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          calc (Q.comp (Polynomial.C u - Polynomial.X)).natDegree
              ≤ Q.natDegree * (Polynomial.C u - Polynomial.X : Polynomial ℝ).natDegree :=
                Polynomial.natDegree_comp_le
            _ ≤ Q.natDegree * 1 := Nat.mul_le_mul_left _ hdeg_lin
            _ < k := by simpa using hndQ
      have hcomp_deg : (Q.comp (Polynomial.C u - Polynomial.X)).degree < (k + 1 : ℕ) :=
        lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (lt_trans hcomp_nd (Nat.lt_succ_self k)))
      rw [hQ_eval _ hcomp_deg, Polynomial.coeff_eq_zero_of_natDegree_lt hcomp_nd]
    let I0 : ℝ := ∫ u in (0 : ℝ)..1, D k u * φExt φ u
    have hI0_ne : I0 ≠ 0 := by
      have hDk_eq : ∀ u, D k u = ∑ j : Fin (k + 1), c j * tent ε (u - w j) := by
        intro u; simp [D, iterInt]
      have hI0_sum : I0 = ∑ j : Fin (k + 1), c j * ∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u := by
        dsimp [I0]
        simp_rw [hDk_eq, Finset.sum_mul]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [mul_assoc]
          rw [intervalIntegral.integral_const_mul]
        · intro j _
          exact ((continuous_const.mul (continuous_tent.comp
            (continuous_id.sub continuous_const))).mul (continuous_φExt hφ)).intervalIntegrable 0 1
      have h_each : ∀ j : Fin (k + 1),
          |(∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u) - φExt φ (w j)| ≤
            |∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1)) := by
        intro j
        have hcont_j : Continuous (fun u => tent ε (u - w j) * φExt φ u) :=
          (continuous_tent.comp (continuous_id.sub continuous_const)).mul (continuous_φExt hφ)
        have hle1 : 0 ≤ w j - ε := by
          have := (hw_bounds j).1
          have : ε ≤ δ := min_le_left _ _
          linarith
        have hle2 : w j - ε ≤ w j + ε := by linarith
        have hle3 : w j + ε ≤ 1 := by
          have := (hw_bounds j).2
          have : ε ≤ δ := min_le_left _ _
          linarith
        have hsplit : (∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u) =
            (∫ u in (0 : ℝ)..(w j - ε), tent ε (u - w j) * φExt φ u) +
            (∫ u in (w j - ε)..(w j + ε), tent ε (u - w j) * φExt φ u) +
            (∫ u in (w j + ε)..1, tent ε (u - w j) * φExt φ u) := by
          have h12 := (intervalIntegral.integral_add_adjacent_intervals
            (hcont_j.intervalIntegrable (μ := MeasureTheory.volume) 0 (w j - ε))
            (hcont_j.intervalIntegrable (μ := MeasureTheory.volume) (w j - ε) (w j + ε))).symm
          have h123 := (intervalIntegral.integral_add_adjacent_intervals
            (hcont_j.intervalIntegrable (μ := MeasureTheory.volume) 0 (w j + ε))
            (hcont_j.intervalIntegrable (μ := MeasureTheory.volume) (w j + ε) 1)).symm
          rw [h123, h12]
        have hzero1 : ∫ u in (0 : ℝ)..(w j - ε), tent ε (u - w j) * φExt φ u = 0 := by
          have heq0 : Set.EqOn (fun u => tent ε (u - w j) * φExt φ u) (fun _ => (0 : ℝ))
              (Set.uIcc 0 (w j - ε)) := by
            intro u hu
            rw [Set.uIcc_of_le hle1] at hu
            have habs : ε ≤ |u - w j| := by
              rw [abs_of_nonpos (by linarith [hu.2])]
              linarith [hu.2]
            simp [tent_eq_zero_of_abs_ge hε_pos habs]
          rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
        have hzero2 : ∫ u in (w j + ε)..1, tent ε (u - w j) * φExt φ u = 0 := by
          have heq0 : Set.EqOn (fun u => tent ε (u - w j) * φExt φ u) (fun _ => (0 : ℝ))
              (Set.uIcc (w j + ε) 1) := by
            intro u hu
            rw [Set.uIcc_of_le hle3] at hu
            have habs : ε ≤ |u - w j| := by
              rw [abs_of_nonneg (by linarith [hu.1])]
              linarith [hu.1]
            simp [tent_eq_zero_of_abs_ge hε_pos habs]
          rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
        rw [hsplit, hzero1, zero_add, hzero2, add_zero]
        have hconst_int : ∫ u in (w j - ε)..(w j + ε), tent ε (u - w j) * φExt φ (w j) = φExt φ (w j) := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right (tent ε)]
          have h1 : w j - ε - w j = -ε := by ring
          have h2 : w j + ε - w j = ε := by ring
          rw [h1, h2, integral_tent hε_pos, one_mul]
        nth_rw 1 [← hconst_int]
        have h_int_w : IntervalIntegrable (fun u => tent ε (u - w j) * φExt φ (w j))
            MeasureTheory.volume (w j - ε) (w j + ε) :=
          ((continuous_tent.comp (continuous_id.sub continuous_const)).mul
            continuous_const).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub (hcont_j.intervalIntegrable _ _) h_int_w]
        have hsub_eq : (fun u => tent ε (u - w j) * φExt φ u - tent ε (u - w j) * φExt φ (w j)) =
            fun u => tent ε (u - w j) * (φExt φ u - φExt φ (w j)) := by
          ext u; ring
        rw [hsub_eq]
        let B := |∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1))
        have hbd : ∀ u ∈ Set.uIcc (w j - ε) (w j + ε),
            |tent ε (u - w j) * (φExt φ u - φExt φ (w j))| ≤ B * tent ε (u - w j) := by
          intro u hu
          rw [Set.uIcc_of_le hle2] at hu
          rw [abs_mul, abs_of_nonneg (tent_nonneg hε_pos)]
          have hu_dist : |u - w j| ≤ δj j := by
            have hle_ε : |u - w j| ≤ ε := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have : ε ≤ δmin := min_le_right _ _
            have : δmin ≤ δj j := Finset.inf'_le _ (Finset.mem_univ j)
            linarith
          have hleB := hδj_bd j u hu_dist
          calc tent ε (u - w j) * |φExt φ u - φExt φ (w j)|
              ≤ tent ε (u - w j) * B := mul_le_mul_of_nonneg_left hleB (tent_nonneg hε_pos)
            _ = B * tent ε (u - w j) := mul_comm _ _
        have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
          (f := fun u => tent ε (u - w j) * (φExt φ u - φExt φ (w j))) hle2
        have hint_le : ∫ u in (w j - ε)..(w j + ε), |tent ε (u - w j) * (φExt φ u - φExt φ (w j))| ≤
            ∫ u in (w j - ε)..(w j + ε), B * tent ε (u - w j) := by
          refine intervalIntegral.integral_mono_on hle2 ?_ ?_ (fun u hu => hbd u (Set.uIcc_of_le hle2 ▸ hu))
          · exact ((continuous_tent.comp (continuous_id.sub continuous_const)).mul
              ((continuous_φExt hφ).sub continuous_const)).abs.intervalIntegrable _ _
          · exact (continuous_const.mul (continuous_tent.comp
              (continuous_id.sub continuous_const))).intervalIntegrable _ _
        have hR : ∫ u in (w j - ε)..(w j + ε), B * tent ε (u - w j) = B := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (tent ε)]
          have h1 : w j - ε - w j = -ε := by ring
          have h2 : w j + ε - w j = ε := by ring
          rw [h1, h2, integral_tent hε_pos, mul_one]
        exact le_trans hnorm (le_trans hint_le hR.le)
      have hdiff_I0 : |I0 - ∑ j, c j * φExt φ (w j)| ≤ |∑ i, c i * φExt φ (w i)| / 2 := by
        rw [hI0_sum, ← Finset.sum_sub_distrib]
        calc |∑ j, (c j * (∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u) - c j * φExt φ (w j))|
            ≤ ∑ j, |c j * (∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u) - c j * φExt φ (w j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |c j| * |(∫ u in (0 : ℝ)..1, tent ε (u - w j) * φExt φ u) - φExt φ (w j)| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_sub, abs_mul]
          _ ≤ ∑ j, |c j| * (|∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1))) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_each j) (abs_nonneg _)
          _ = (∑ j, |c j|) * (|∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1))) := by
              rw [← Finset.sum_mul]
          _ ≤ (∑ i, |c i| + 1) * (|∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1))) := by
              have hnonneg : 0 ≤ |∑ i, c i * φExt φ (w i)| / (2 * (∑ i, |c i| + 1)) := by
                positivity
              exact mul_le_mul_of_nonneg_right (by linarith) hnonneg
          _ = |∑ i, c i * φExt φ (w i)| / 2 := by
              have hpos : ∑ i, |c i| + 1 ≠ 0 := by
                have : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
                linarith
              field_simp
      intro hI0_0
      rw [hI0_0, zero_sub, abs_neg] at hdiff_I0
      have : 0 < |∑ i, c i * φExt φ (w i)| := abs_pos.mpr h_nonzero
      linarith
    have hcov : ∀ {x : ℝ} (hx : |x| < δ) (t : I01),
        (∫ a in δ..(1 - δ), ψ a * φExt φ (a + x * (t : ℝ))) =
          ∫ u in (0 : ℝ)..1, ψ (u - x * (t : ℝ)) * φExt φ u := by
      intro x hx t
      let s := x * (t : ℝ)
      have hs_abs : |s| < δ := by
        rw [abs_mul]
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        rw [abs_of_nonneg ht0]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ht1) hx
      have hs0 : -δ < s := (abs_lt.mp hs_abs).1
      have hs1 : s < δ := (abs_lt.mp hs_abs).2
      have htrans : (∫ a in δ..(1 - δ), ψ a * φExt φ (a + s)) =
          ∫ u in (δ + s)..(1 - δ + s), ψ (u - s) * φExt φ u := by
        rw [← intervalIntegral.integral_comp_add_right (fun u => ψ (u - s) * φExt φ u) s]
        refine intervalIntegral.integral_congr fun a _ => ?_
        simp
      rw [htrans]
      have hcont_u : Continuous (fun u => ψ (u - s) * φExt φ u) :=
        (hψ_cont.comp (continuous_id.sub continuous_const)).mul (continuous_φExt hφ)
      have hsplit : (∫ u in (0 : ℝ)..1, ψ (u - s) * φExt φ u) =
          (∫ u in (0 : ℝ)..(δ + s), ψ (u - s) * φExt φ u) +
          (∫ u in (δ + s)..(1 - δ + s), ψ (u - s) * φExt φ u) +
          (∫ u in (1 - δ + s)..1, ψ (u - s) * φExt φ u) := by
        have h12 := (intervalIntegral.integral_add_adjacent_intervals
          (hcont_u.intervalIntegrable (μ := MeasureTheory.volume) 0 (δ + s))
          (hcont_u.intervalIntegrable (μ := MeasureTheory.volume) (δ + s) (1 - δ + s))).symm
        have h123 := (intervalIntegral.integral_add_adjacent_intervals
          (hcont_u.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - δ + s))
          (hcont_u.intervalIntegrable (μ := MeasureTheory.volume) (1 - δ + s) 1)).symm
        rw [h123, h12]
      have hleft : ∫ u in (0 : ℝ)..(δ + s), ψ (u - s) * φExt φ u = 0 := by
        have heq0 : Set.EqOn (fun u => ψ (u - s) * φExt φ u) (fun _ => (0 : ℝ))
            (Set.uIcc 0 (δ + s)) := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          have : u - s ≤ 2 * δ := by linarith [hu.2]
          simp [hψ_supp_left _ this]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
      have hright : ∫ u in (1 - δ + s)..1, ψ (u - s) * φExt φ u = 0 := by
        have heq0 : Set.EqOn (fun u => ψ (u - s) * φExt φ u) (fun _ => (0 : ℝ))
            (Set.uIcc (1 - δ + s) 1) := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith)] at hu
          have : 1 - 2 * δ ≤ u - s := by linarith [hu.1]
          simp [hψ_supp_right _ this]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
      rw [hsplit, hleft, zero_add, hright, add_zero]
    refine inSpanClosure_of_approx fun η hη => ?_
    obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_φExt hφ).continuousOn : ContinuousOn (φExt φ) (Set.Icc 0 1))
    let M : ℝ := max 1 M_raw
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |φExt φ u| ≤ M := by
      intro u hu
      exact le_trans (by simpa [Real.norm_eq_abs] using hM_raw u hu) (le_max_right _ _)
    have hDk_unif : UniformContinuousOn (D k) (Set.Icc (-1 : ℝ) 2) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hD_seq.2.continuousOn
    have h_tol : 0 < η * |I0| / (2 * M) := by
      have : 0 < |I0| := abs_pos.mpr hI0_ne
      positivity
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hDk_unif _ h_tol
    let B_step : ℝ := min (min (δ / 2) 1) (ρ / 2)
    have hB_pos : 0 < B_step := lt_min (lt_min (half_pos hδ_pos) zero_lt_one) (half_pos hρ_pos)
    let h : ℝ := B_step / (k : ℝ)
    have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hh_pos : 0 < h := div_pos hB_pos hkR_pos
    have hkh_le : (k : ℝ) * h ≤ B_step := by
      dsimp [h]; field_simp; rfl
    have hh_bounds : ∀ m ∈ Finset.range (k + 1), |(m : ℝ) * h| < δ := by
      intro m hm
      have hm_le : (m : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)]
      have h1 : (m : ℝ) * h ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right hm_le hh_pos.le
      have h2 : B_step ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hΦ_ex : ∀ m : Fin (k + 1), ∃ Φ : C(I01, ℝ),
        (∀ t : I01, Φ t = ∫ a in δ..(1 - δ), ψ a * φExt φ (a + ((m : ℝ) * h) * (t : ℝ))) ∧
        InSpanClosure φ Φ := fun m =>
      inSpanClosure_integral hφ hψ_cont hδ_pos hδ_lt (hh_bounds m (Finset.mem_range.mpr m.isLt))
    choose Φ hΦ_eq hΦ_in using hΦ_ex
    let scale : ℝ := (-1 : ℝ) ^ k / I0 * (h⁻¹) ^ k
    let g_h : C(I01, ℝ) := scale • ∑ m : Fin (k + 1),
      ((-1 : ℝ) ^ (k - (m : ℕ)) * (k.choose (m : ℕ) : ℝ)) • Φ m
    have hg_h_in : InSpanClosure φ g_h := by
      refine inSpanClosure_smul _ (inSpanClosure_sum Finset.univ _ fun m _ => ?_)
      exact inSpanClosure_smul _ (hΦ_in m)
    refine ⟨g_h, hg_h_in, fun t => ?_⟩
    have h_gh_eval : g_h t = scale * ∫ u in (0 : ℝ)..1,
        (∑ m ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * ψ (u - (m : ℝ) * h * (t : ℝ))) * φExt φ u := by
      simp only [g_h, ContinuousMap.coe_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      have h_eq1 : (∑ x : Fin (k + 1), (-1 : ℝ) ^ (k - (x : ℕ)) * (k.choose (x : ℕ) : ℝ) * Φ x t) =
          ∑ m ∈ Finset.range (k + 1),
            ∫ u in (0 : ℝ)..1,
              ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * ψ (u - (m : ℝ) * h * (t : ℝ))) * φExt φ u := by
        rw [← Fin.sum_univ_eq_sum_range (fun m =>
          ∫ u in (0 : ℝ)..1,
            ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * ψ (u - (m : ℝ) * h * (t : ℝ))) * φExt φ u)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hΦ_eq m t, hcov (hh_bounds m (Finset.mem_range.mpr m.isLt)) t]
        simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      rw [h_eq1, ← intervalIntegral.integral_finsetSum]
      · simp_rw [Finset.sum_mul]
      · intro m _
        exact ((continuous_const.mul (hψ_cont.comp
          (continuous_id.sub continuous_const))).mul (continuous_φExt hφ)).intervalIntegrable 0 1
    have h_fd : ∀ u : ℝ,
        (∑ m ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * ψ (u - (m : ℝ) * h * (t : ℝ))) =
          (-h * (t : ℝ)) ^ k * iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ)))) := by
      intro u
      have := finDiff_eq_iterBoxInt k D hD_seq u (-h * (t : ℝ))
      convert this using 2 with m
      dsimp [ψ]
      ring_nf
    have h_diff_t : |(t : ℝ) ^ k - g_h t| < η := by
      rw [h_gh_eval]
      simp_rw [h_fd]
      have h_pull : ∫ u in (0 : ℝ)..1,
          ((-h * (t : ℝ)) ^ k * iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ))))) * φExt φ u =
          (-h * (t : ℝ)) ^ k * ∫ u in (0 : ℝ)..1,
            iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ)))) * φExt φ u := by
        simp_rw [mul_assoc]
        exact intervalIntegral.integral_const_mul _ _
      rw [h_pull]
      have h_coeff_eq : scale * (-h * (t : ℝ)) ^ k = (t : ℝ) ^ k / I0 := by
        dsimp [scale]
        rw [show (-h * (t : ℝ)) = (-1 : ℝ) * h * (t : ℝ) by ring, mul_pow, mul_pow]
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ k / I0 * (h⁻¹) ^ k * ((-1 : ℝ) ^ k * h ^ k * (t : ℝ) ^ k)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((h⁻¹) ^ k * h ^ k) * ((t : ℝ) ^ k / I0) := by ring
          _ = 1 * (h⁻¹ * h) ^ k * ((t : ℝ) ^ k / I0) := by rw [this, ← mul_pow]
          _ = (t : ℝ) ^ k / I0 := by rw [inv_mul_cancel₀ hh_ne, one_pow, one_mul, one_mul]
      have h_box_cont : Continuous (fun u => iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ))))) := by
        by_cases hs : (-h * (t : ℝ)) = 0
        · simp [hs, iterBoxInt_const]
          exact hD_seq.2
        · have h_eq : (fun u => iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ))))) =
              fun u => iterBoxInt k (fun θ => (fun z => D k ((-h * (t : ℝ)) * z)) (u / (-h * (t : ℝ)) + θ)) := by
            ext u
            congr 1
            ext θ
            congr 1
            have ht_ne : (t : ℝ) ≠ 0 := right_ne_zero_of_mul hs
            field_simp [hs, ht_ne]
            ring
          rw [h_eq]
          exact (iterBoxInt_continuous (hD_seq.2.comp (continuous_const.mul continuous_id))).comp
            (continuous_id.div_const _)
      have hint1 : IntervalIntegrable (fun u => D k u * φExt φ u) MeasureTheory.volume 0 1 :=
        (hD_seq.2.mul (continuous_φExt hφ)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun u => iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ)))) * φExt φ u)
          MeasureTheory.volume 0 1 :=
        (h_box_cont.mul (continuous_φExt hφ)).intervalIntegrable 0 1
      have h_t_eq : (t : ℝ) ^ k = ((t : ℝ) ^ k / I0) * ∫ u in (0 : ℝ)..1, D k u * φExt φ u := by
        change (t : ℝ) ^ k = ((t : ℝ) ^ k / I0) * I0
        field_simp
      rw [← mul_assoc, h_coeff_eq]
      nth_rw 1 [h_t_eq]
      rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
      have hsub_u : ∀ u,
          D k u * φExt φ u - iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ)))) * φExt φ u =
          (iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))) * φExt φ u := by
        intro u
        have hc1 : Continuous (fun _ : ℝ => D k u) := continuous_const
        have hc2 : Continuous (fun θ : ℝ => D k (u + θ * (-h * (t : ℝ)))) :=
          hD_seq.2.comp (continuous_const.add (continuous_id.mul continuous_const))
        rw [iterBoxInt_sub hc1 hc2, iterBoxInt_const, sub_mul]
      have h_int_eq :
          (∫ u in (0 : ℝ)..1,
            (D k u * φExt φ u - iterBoxInt k (fun θ => D k (u + θ * (-h * (t : ℝ)))) * φExt φ u)) =
          ∫ u in (0 : ℝ)..1,
            (iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))) * φExt φ u :=
        intervalIntegral.integral_congr fun u _ => hsub_u u
      rw [h_int_eq]
      have h_bd_int : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
          ‖(iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))) * φExt φ u‖ ≤
            (η * |I0| / (2 * M)) * M := by
        intro u hu
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
        rw [Real.norm_eq_abs, abs_mul]
        have h_box_bd : |iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))| ≤
            η * |I0| / (2 * M) := by
          refine iterBoxInt_bound
            ((continuous_const.sub (hD_seq.2.comp (continuous_const.add
              (continuous_id.mul continuous_const)))))
            (η * |I0| / (2 * M)) h_tol.le fun θ hθ0 hθk => ?_
          have ht0 : (0 : ℝ) ≤ t := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have h_step : θ * h * (t : ℝ) ≤ (k : ℝ) * h := by
            calc θ * h * (t : ℝ)
                ≤ θ * h * 1 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hθ0 hh_pos.le)
              _ = θ * h := mul_one _
              _ ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right hθk hh_pos.le
          have h_step_nonneg : 0 ≤ θ * h * (t : ℝ) :=
            mul_nonneg (mul_nonneg hθ0 hh_pos.le) ht0
          have h_step_le1 : θ * h * (t : ℝ) ≤ 1 := by
            have : B_step ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
            linarith
          have hu_mem : u ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩
          have huv_mem : u + θ * (-h * (t : ℝ)) ∈ Set.Icc (-1 : ℝ) 2 := by
            constructor <;> linarith [hu_icc.1, hu_icc.2]
          have hdist : dist u (u + θ * (-h * (t : ℝ))) < ρ := by
            rw [Real.dist_eq]
            have h_eq_d : u - (u + θ * (-h * (t : ℝ))) = θ * h * (t : ℝ) := by ring
            rw [h_eq_d, abs_of_nonneg h_step_nonneg]
            have : B_step ≤ ρ / 2 := min_le_right _ _
            linarith
          have h1 := hρ u hu_mem (u + θ * (-h * (t : ℝ))) huv_mem hdist
          rw [Real.dist_eq] at h1
          exact le_of_lt h1
        exact mul_le_mul h_box_bd (hM_bd u hu_icc) (abs_nonneg _) h_tol.le
      have h_int_norm :
          |∫ u in (0 : ℝ)..1,
            (iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))) * φExt φ u| ≤
            (η * |I0| / (2 * M)) * M * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const h_bd_int
      rw [sub_zero, abs_one, mul_one] at h_int_norm
      rw [abs_mul, abs_div]
      have ht_pow_le : |(t : ℝ) ^ k| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg t.2.1]
        exact pow_le_one₀ t.2.1 t.2.2
      have hI0_pos : 0 < |I0| := abs_pos.mpr hI0_ne
      calc |(t : ℝ) ^ k| / |I0| *
              |∫ u in (0 : ℝ)..1,
                (iterBoxInt k (fun θ => D k u - D k (u + θ * (-h * (t : ℝ))))) * φExt φ u|
          ≤ (1 / |I0|) * ((η * |I0| / (2 * M)) * M) := by
            gcongr
        _ = η / 2 := by
            have hM_ne : M ≠ 0 := hM_pos.ne'
            have hI0_ne' : |I0| ≠ 0 := hI0_pos.ne'
            field_simp
        _ < η := half_lt_self hη
    exact h_diff_t

private lemma inSpanClosure_poly {φ : I01 → ℝ} (hφ : Continuous φ)
    (hnp : OMA.S_mo_495930.NonPolynomial φ) (P : Polynomial ℝ) :
    InSpanClosure φ (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1) P) := by
  have h_eq : Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1) P =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i) • (⟨fun t : I01 => (t : ℝ) ^ i, continuous_subtype_val.pow i⟩ : C(I01, ℝ)) := by
    ext t
    simp only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk]
    rw [Polynomial.eval_eq_sum_range]
  rw [h_eq]
  refine inSpanClosure_sum _ _ fun i _ => ?_
  exact inSpanClosure_smul _ (inSpanClosure_monomial hφ hnp i)

end OMA_mo_495930

theorem OMA.solution : type_of% @OMA.S_mo_495930.main := by
  intro φ hφ _hmono hnp g ε hε
  have hg_mem : g ∈ (polynomialFunctions (Set.Icc (0 : ℝ) 1)).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure]
    trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at hg_mem
  have hg_in : OMA_mo_495930.InSpanClosure φ g := by
    refine OMA_mo_495930.inSpanClosure_of_approx fun η hη => ?_
    obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp hg_mem η hη
    obtain ⟨P, -, rfl⟩ := hq_mem
    refine ⟨Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1) P,
      OMA_mo_495930.inSpanClosure_poly hφ hnp P, fun t => ?_⟩
    have h_pw := (ContinuousMap.dist_lt_iff hη).mp (by simpa [dist_comm] using hq_dist) t
    rwa [Real.dist_eq] at h_pw
  exact hg_in ε hε
