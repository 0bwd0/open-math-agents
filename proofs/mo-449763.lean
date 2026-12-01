import OMAStatements.S_mo_449763

/-!
Proof of MathOverflow 449763 (`OMA.S_mo_449763.main`).

We construct a `1`-periodic function `g ∈ L^1([0,1]) \ L^∞([0,1])` supported on `[1/2, 3/4) + ℤ`
with value `3^n` on `J n = [1/2 + 4^{-(n+2)}, 1/2 + 4^{-(n+1)})`, and an `L^1(ℝ)` function `f`
supported on `(0, 1)` with value `4^k` on `I k = 2^{-k} * J k`.
For any fixed `λ > 0`, `g(λ t) = 0` for `t ∈ (0, 1/(2λ))`, so only finitely many intervals `I k`
contribute to `f(t) g(λ t)`, making `t ↦ f(t) g(λ t)` integrable on `ℝ`.
However, at `λ_k = 2^k → ∞`, `∫_0^∞ f(t) g(2^k t) dt ≥ ∫_{I k} 4^k * 3^k dt = (3/16) * (3/2)^k → ∞`,
so `lim_{λ → ∞} halfLineDilationIntegral f g λ` cannot exist as a real number.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.Proof_mo_449763

noncomputable def J (n : ℕ) : Set ℝ :=
  Ico (1 / 2 + (1 / 4 : ℝ) ^ (n + 2)) (1 / 2 + (1 / 4 : ℝ) ^ (n + 1))

noncomputable def g0E (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (J n).indicator (fun _ => (3 : ℝ≥0∞) ^ n) x

noncomputable def g0 (x : ℝ) : ℝ :=
  (g0E x).toReal

noncomputable def g (x : ℝ) : ℝ :=
  g0 (Int.fract x)

noncomputable def I (k : ℕ) : Set ℝ :=
  Ico ((1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 2))
      ((1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 1))

noncomputable def fE (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (I k).indicator (fun _ => (4 : ℝ≥0∞) ^ k) t

noncomputable def f (t : ℝ) : ℝ :=
  (fE t).toReal

lemma J_subset (n : ℕ) : J n ⊆ Ico (1 / 2 : ℝ) (3 / 4) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n + 2) := by positivity
    linarith [hx.1]
  · have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hx.2]

lemma J_subset_Ico01 (n : ℕ) : J n ⊆ Ico (0 : ℝ) 1 :=
  (J_subset n).trans (fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma J_subset_Icc01 (n : ℕ) : J n ⊆ Icc (0 : ℝ) 1 :=
  (J_subset_Ico01 n).trans Ico_subset_Icc_self

lemma J_pairwise_disjoint : Pairwise (fun m n => Disjoint (J m) (J n)) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 : (1 / 4 : ℝ) ^ (b + 1) ≤ (1 / 4 : ℝ) ^ (a + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hxa.1, hxb.2]
  intro m n hmn
  rcases lt_trichotomy m n with h | rfl | h
  · exact key h
  · exact (hmn rfl).elim
  · exact (key h).symm

lemma I_subset_Ioo01 (k : ℕ) : I k ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 2) := by positivity
  have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h4 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h5 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega : 1 ≤ k + 1)
  have h6 : (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 1) ≤ 1 * (1 / 4) :=
    mul_le_mul h4 h5 (by positivity) (by positivity)
  refine ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma I_subset_Icc01 (k : ℕ) : I k ⊆ Icc (0 : ℝ) 1 :=
  (I_subset_Ioo01 k).trans Ioo_subset_Icc_self

lemma I_upper_bound {k : ℕ} {t : ℝ} (ht : t ∈ I k) : t < (1 / 2 : ℝ) ^ k := by
  unfold I at ht
  have h1 : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega : 1 ≤ k + 1)
  have h2 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := by ring
  have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith [ht.2]

lemma I_pairwise_disjoint : Pairwise (fun m n => Disjoint (I m) (I n)) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (I a) (I b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro t hta htb
    have h1 : t < (1 / 2 : ℝ) ^ b := I_upper_bound htb
    have h2 : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (a + 2) := by positivity
    linarith [hta.1]
  intro m n hmn
  rcases lt_trichotomy m n with h | rfl | h
  · exact key h
  · exact (hmn rfl).elim
  · exact (key h).symm

lemma g0E_eq_on_J {n : ℕ} {x : ℝ} (hx : x ∈ J n) : g0E x = (3 : ℝ≥0∞) ^ n := by
  unfold g0E
  rw [tsum_eq_single n]
  · simp [hx]
  · intro m hm
    have hnot : x ∉ J m := fun h => Set.disjoint_left.mp (J_pairwise_disjoint hm) h hx
    simp [hnot]

lemma g0_eq_on_J {n : ℕ} {x : ℝ} (hx : x ∈ J n) : g0 x = (3 : ℝ) ^ n := by
  simp [g0, g0E_eq_on_J hx]

lemma g0_eq_zero_of_lt_half {x : ℝ} (hx : x < 1 / 2) : g0 x = 0 := by
  have hE : g0E x = 0 := by
    unfold g0E
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    have hnot : x ∉ J n := fun h => by linarith [(J_subset n h).1]
    simp [hnot]
  simp [g0, hE]

lemma fE_eq_on_I {k : ℕ} {t : ℝ} (ht : t ∈ I k) : fE t = (4 : ℝ≥0∞) ^ k := by
  unfold fE
  rw [tsum_eq_single k]
  · simp [ht]
  · intro m hm
    have hnot : t ∉ I m := fun h => Set.disjoint_left.mp (I_pairwise_disjoint hm) h ht
    simp [hnot]

lemma f_eq_on_I {k : ℕ} {t : ℝ} (ht : t ∈ I k) : f t = (4 : ℝ) ^ k := by
  simp [f, fE_eq_on_I ht]

lemma f_eq_zero_of_forall_not_mem {t : ℝ} (ht : ∀ k, t ∉ I k) : f t = 0 := by
  have hE : fE t = 0 := ENNReal.tsum_eq_zero.mpr fun k => by simp [ht k]
  simp [f, hE]

lemma measurableSet_J (n : ℕ) : MeasurableSet (J n) := measurableSet_Ico
lemma measurableSet_I (k : ℕ) : MeasurableSet (I k) := measurableSet_Ico

lemma measurable_g0E : Measurable g0E := by
  unfold g0E
  exact Measurable.tsum fun n => Measurable.indicator measurable_const (measurableSet_J n)

lemma measurable_g0 : Measurable g0 :=
  measurable_g0E.ennreal_toReal

lemma measurable_g : Measurable g :=
  measurable_g0.comp measurable_fract

lemma measurable_fE : Measurable fE := by
  unfold fE
  exact Measurable.tsum fun k => Measurable.indicator measurable_const (measurableSet_I k)

lemma measurable_f : Measurable f :=
  measurable_fE.ennreal_toReal

lemma g_nonneg (x : ℝ) : 0 ≤ g x := ENNReal.toReal_nonneg
lemma f_nonneg (t : ℝ) : 0 ≤ f t := ENNReal.toReal_nonneg

lemma g_periodic : Function.Periodic g 1 := by
  intro x
  simp [g, Int.fract_add_one]

lemma g_eq_g0_of_Ico01 {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : g x = g0 x := by
  simp [g, Int.fract_eq_self.mpr hx]

lemma g0E_lt_top (x : ℝ) : g0E x < ⊤ := by
  by_cases h : ∃ n, x ∈ J n
  · rcases h with ⟨n, hn⟩
    rw [g0E_eq_on_J hn]
    exact ENNReal.pow_lt_top (by norm_num)
  · push Not at h
    have h0 : g0E x = 0 := ENNReal.tsum_eq_zero.mpr fun n => by simp [h n]
    simp [h0]

lemma fE_lt_top (t : ℝ) : fE t < ⊤ := by
  by_cases h : ∃ k, t ∈ I k
  · rcases h with ⟨k, hk⟩
    rw [fE_eq_on_I hk]
    exact ENNReal.pow_lt_top (by norm_num)
  · push Not at h
    have h0 : fE t = 0 := ENNReal.tsum_eq_zero.mpr fun k => by simp [h k]
    simp [h0]

lemma enorm_g0_eq (x : ℝ) : ‖g0 x‖ₑ = g0E x := by
  rw [g0, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (g0E_lt_top x).ne]

lemma enorm_f_eq (t : ℝ) : ‖f t‖ₑ = fE t := by
  rw [f, Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (fE_lt_top t).ne]

lemma volume_J (n : ℕ) : volume (J n) = ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
  rw [J, Real.volume_Ico]
  congr 1
  ring

lemma volume_I (k : ℕ) : volume (I k) = ENNReal.ofReal ((3 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) := by
  rw [I, Real.volume_Ico]
  congr 1
  have h1 : (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [h1]
  ring

lemma integrableOn_g_Icc01 : IntegrableOn g (Icc (0 : ℝ) 1) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ico]
  refine ⟨measurable_g.aestronglyMeasurable, ?_⟩
  have h_ae : (fun x => ‖g x‖ₑ) =ᵐ[volume.restrict (Ico 0 1)] g0E := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [g_eq_g0_of_Ico01 hx, enorm_g0_eq]
  rw [hasFiniteIntegral_def, lintegral_congr_ae h_ae]
  unfold g0E
  rw [lintegral_tsum (fun n => (Measurable.indicator measurable_const (measurableSet_J n)).aemeasurable)]
  have h_term : ∀ n : ℕ,
      (∫⁻ x in Ico (0 : ℝ) 1, (J n).indicator (fun _ => (3 : ℝ≥0∞) ^ n) x) ≤
        (ENNReal.ofReal (3 / 4)) ^ n := by
    intro n
    rw [lintegral_indicator (measurableSet_J n), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    calc
      (3 : ℝ≥0∞) ^ n * (volume.restrict (Ico 0 1)) (J n)
          ≤ (3 : ℝ≥0∞) ^ n * volume (J n) := by
        gcongr
        exact Measure.restrict_le_self
      _ = (3 : ℝ≥0∞) ^ n * ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
        rw [volume_J]
      _ ≤ (3 : ℝ≥0∞) ^ n * ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
        gcongr
        have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
        nlinarith [show (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n by ring]
      _ = (ENNReal.ofReal 3) ^ n * (ENNReal.ofReal (1 / 4)) ^ n := by
        rw [ENNReal.ofReal_pow (by positivity)]
        norm_num
      _ = (ENNReal.ofReal (3 / 4)) ^ n := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  calc
    ∑' n : ℕ, ∫⁻ x in Ico (0 : ℝ) 1, (J n).indicator (fun _ => (3 : ℝ≥0∞) ^ n) x
        ≤ ∑' n : ℕ, (ENNReal.ofReal (3 / 4)) ^ n := ENNReal.tsum_le_tsum h_term
    _ = (1 - ENNReal.ofReal (3 / 4))⁻¹ := ENNReal.tsum_geometric _
    _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num)))

lemma integrable_f : Integrable f volume := by
  refine ⟨measurable_f.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have h_eq : (fun t => ‖f t‖ₑ) = fE := funext enorm_f_eq
  rw [h_eq]
  unfold fE
  rw [lintegral_tsum (fun k => (Measurable.indicator measurable_const (measurableSet_I k)).aemeasurable)]
  have h_term : ∀ k : ℕ,
      (∫⁻ t, (I k).indicator (fun _ => (4 : ℝ≥0∞) ^ k) t) ≤ (ENNReal.ofReal (1 / 2)) ^ k := by
    intro k
    rw [lintegral_indicator (measurableSet_I k), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_I]
    calc
      (4 : ℝ≥0∞) ^ k * ENNReal.ofReal ((3 / 16 : ℝ) * (1 / 8 : ℝ) ^ k)
          ≤ (4 : ℝ≥0∞) ^ k * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := by
        gcongr
        have hpos : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ k := by positivity
        linarith
      _ = (ENNReal.ofReal 4) ^ k * (ENNReal.ofReal (1 / 8)) ^ k := by
        rw [ENNReal.ofReal_pow (by positivity)]
        norm_num
      _ = (ENNReal.ofReal (1 / 2)) ^ k := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  calc
    ∑' k : ℕ, ∫⁻ t, (I k).indicator (fun _ => (4 : ℝ≥0∞) ^ k) t
        ≤ ∑' k : ℕ, (ENNReal.ofReal (1 / 2)) ^ k := ENNReal.tsum_le_tsum h_term
    _ = (1 - ENNReal.ofReal (1 / 2))⁻¹ := ENNReal.tsum_geometric _
    _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num)))

lemma not_memLp_g : ¬ MemLp g ⊤ (volume.restrict (Icc (0 : ℝ) 1)) := by
  intro h
  have hlt : eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1)) < ⊤ := h.eLpNorm_lt_top
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1))).toReal < (3 : ℝ) ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  have hnE : eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1)) < (3 : ℝ≥0∞) ^ n := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    calc
      ENNReal.ofReal (eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1))).toReal
          < ENNReal.ofReal ((3 : ℝ) ^ n) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hn
      _ = (3 : ℝ≥0∞) ^ n := by rw [ENNReal.ofReal_pow (by positivity)]; norm_num
  have h_ae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ‖g x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1)) := by
    simpa [eLpNorm_exponent_top] using ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Icc 0 1))
  have hpos : 0 < (volume.restrict (Icc (0 : ℝ) 1)) (J n) := by
    rw [Measure.restrict_apply (measurableSet_J n), inter_eq_left.mpr (J_subset_Icc01 n), volume_J]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have h_ex : ∃ x ∈ J n, ‖g x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1)) := by
    by_contra h_all
    push Not at h_all
    have h_sub : J n ⊆ {x | ¬ ‖g x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict (Icc (0 : ℝ) 1))} :=
      fun x hx => not_le.mpr (h_all x hx)
    have h_zero : (volume.restrict (Icc (0 : ℝ) 1)) (J n) = 0 :=
      measure_mono_null h_sub (ae_iff.mp h_ae)
    exact hpos.ne' h_zero
  rcases h_ex with ⟨x, hxJ, hxle⟩
  have hgx : g x = (3 : ℝ) ^ n := by
    rw [g_eq_g0_of_Ico01 (J_subset_Ico01 n hxJ), g0_eq_on_J hxJ]
  have h_enorm : ‖g x‖ₑ = (3 : ℝ≥0∞) ^ n := by
    rw [hgx, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]
    norm_num
  exact hnE.not_ge (h_enorm ▸ hxle)

lemma g_add_nat (m : ℕ) (x : ℝ) : g (x + m) = g x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [← add_assoc, g_periodic, ih]

lemma integrableOn_g_Icc0N (N : ℕ) : IntegrableOn g (Icc (0 : ℝ) N) volume := by
  have h_ind' : Integrable ((Icc (0 : ℝ) 1).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr integrableOn_g_Icc01
  let F : ℝ → ℝ := fun x => ∑ m ∈ Finset.range (N + 1), ((Icc (0 : ℝ) 1).indicator g) (x - m)
  have hF : Integrable F volume := by
    refine integrable_finsetSum _ fun m _ => ?_
    simpa [sub_eq_add_neg] using h_ind'.comp_add_right (-(m : ℝ))
  refine hF.integrableOn.mono' measurable_g.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hg_le : ‖g x‖ ≤ F x := by
    rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
      have h_sub : (N : ℝ) - (N : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      have h_eq : ((Icc (0 : ℝ) 1).indicator g) ((N : ℝ) - (N : ℝ)) = g (N : ℝ) := by
        rw [indicator_of_mem h_sub, sub_self]
        simpa using (g_add_nat N 0).symm
      rw [Real.norm_of_nonneg (g_nonneg _), ← h_eq]
      exact Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun m : ℕ => ((Icc (0 : ℝ) 1).indicator g) ((N : ℝ) - (m : ℝ)))
        (fun m _ => indicator_nonneg (fun _ _ => g_nonneg _) _) hmem
    · let m := Nat.floor x
      have hm_lt : m < N + 1 := by
        have h1 : (m : ℝ) ≤ x := Nat.floor_le hx.1
        have h2 : (m : ℝ) < N := lt_of_le_of_lt h1 hxlt
        exact Nat.lt_succ_of_lt (by exact_mod_cast h2)
      have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr hm_lt
      have h_sub : x - (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
        have h1 : (m : ℝ) ≤ x := Nat.floor_le hx.1
        have h2 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
        exact ⟨by linarith, by linarith⟩
      have h_per : g (x - (m : ℝ)) = g x := by
        simpa [sub_add_cancel] using (g_add_nat m (x - (m : ℝ))).symm
      have h_eq : ((Icc (0 : ℝ) 1).indicator g) (x - (m : ℝ)) = g x := by
        rw [indicator_of_mem h_sub, h_per]
      rw [Real.norm_of_nonneg (g_nonneg _), ← h_eq]
      exact Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun k : ℕ => ((Icc (0 : ℝ) 1).indicator g) (x - (k : ℝ)))
        (fun k _ => indicator_nonneg (fun _ _ => g_nonneg _) _) hm_mem
  exact hg_le

lemma integrable_f_mul_g {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t => f t * g (lam * t)) volume := by
  obtain ⟨N, hN⟩ := exists_nat_ge lam
  have hg_N : Integrable ((Icc (0 : ℝ) N).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_g_Icc0N N)
  have hg_scaled : Integrable (fun t => ((Icc (0 : ℝ) N).indicator g) (lam * t)) volume :=
    hg_N.comp_mul_left' hlam.ne'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < 1 / (2 * lam) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hbound : ∀ t : ℝ, ‖f t * g (lam * t)‖ ≤
      (4 : ℝ) ^ K * ‖((Icc (0 : ℝ) N).indicator g) (lam * t)‖ := by
    intro t
    by_cases hmem : ∃ k, t ∈ I k
    · rcases hmem with ⟨k, hk⟩
      have ht01 : t ∈ Icc (0 : ℝ) 1 := I_subset_Icc01 k hk
      have hlamt_mem : lam * t ∈ Icc (0 : ℝ) N := by
        refine ⟨by nlinarith [ht01.1], by nlinarith [ht01.2]⟩
      have hind : ((Icc (0 : ℝ) N).indicator g) (lam * t) = g (lam * t) :=
        indicator_of_mem hlamt_mem g
      by_cases hklt : k < K
      · have hft : f t = (4 : ℝ) ^ k := f_eq_on_I hk
        have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) hklt.le
        rw [hind, Real.norm_of_nonneg (mul_nonneg (f_nonneg t) (g_nonneg _)),
            Real.norm_of_nonneg (g_nonneg _), hft]
        exact mul_le_mul_of_nonneg_right h4 (g_nonneg _)
      · have hkge : K ≤ k := not_lt.mp hklt
        have ht_lt : t < (1 / 2 : ℝ) ^ k := I_upper_bound hk
        have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hkge
        have hlamt_pos : 0 < lam * t := by nlinarith [(I_subset_Ioo01 k hk).1]
        have hlamt_half : lam * t < 1 / 2 := by
          have hlt1 : t < 1 / (2 * lam) := lt_of_lt_of_le ht_lt (hpow.trans hK.le)
          calc
            lam * t < lam * (1 / (2 * lam)) := by gcongr
            _ = 1 / 2 := by field_simp
        have hg0 : g (lam * t) = 0 := by
          rw [g_eq_g0_of_Ico01 ⟨hlamt_pos.le, by linarith⟩, g0_eq_zero_of_lt_half hlamt_half]
        simp [hg0]
    · push Not at hmem
      have hft0 : f t = 0 := f_eq_zero_of_forall_not_mem hmem
      simp [hft0]
  refine (hg_scaled.norm.const_mul ((4 : ℝ) ^ K)).mono'
    ((measurable_f.mul (measurable_g.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall hbound)

end OMA.Proof_mo_449763

theorem OMA.solution : type_of% @OMA.S_mo_449763.main := by
  classical
  refine ⟨OMA.Proof_mo_449763.g, OMA.Proof_mo_449763.f,
    OMA.Proof_mo_449763.measurable_g.nullMeasurable,
    OMA.Proof_mo_449763.measurable_f.nullMeasurable,
    OMA.Proof_mo_449763.g_periodic,
    OMA.Proof_mo_449763.integrableOn_g_Icc01,
    OMA.Proof_mo_449763.not_memLp_g,
    OMA.Proof_mo_449763.integrable_f,
    fun lam hlam => OMA.Proof_mo_449763.integrable_f_mul_g hlam,
    Or.inl ?_⟩
  rintro ⟨L, hL⟩
  have h_lam_tendsto : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hL_seq : Tendsto (fun k : ℕ =>
      OMA.S_mo_449763.halfLineDilationIntegral OMA.Proof_mo_449763.f OMA.Proof_mo_449763.g ((2 : ℝ) ^ k))
      atTop (𝓝 L) :=
    hL.comp h_lam_tendsto
  have h_lower : ∀ k : ℕ,
      (3 / 16 : ℝ) * (3 / 2 : ℝ) ^ k ≤
        OMA.S_mo_449763.halfLineDilationIntegral OMA.Proof_mo_449763.f OMA.Proof_mo_449763.g ((2 : ℝ) ^ k) := by
    intro k
    have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hint : IntegrableOn (fun t => OMA.Proof_mo_449763.f t * OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t))
        (Set.Ioi 0) volume :=
      (OMA.Proof_mo_449763.integrable_f_mul_g hlam_pos).integrableOn
    have hI_sub : OMA.Proof_mo_449763.I k ⊆ Set.Ioi (0 : ℝ) :=
      (OMA.Proof_mo_449763.I_subset_Ioo01 k).trans Set.Ioo_subset_Ioi_self
    have hnonneg : ∀ t, 0 ≤ OMA.Proof_mo_449763.f t * OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t) :=
      fun t => mul_nonneg (OMA.Proof_mo_449763.f_nonneg t) (OMA.Proof_mo_449763.g_nonneg _)
    have hmono : ∫ t in OMA.Proof_mo_449763.I k,
        OMA.Proof_mo_449763.f t * OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t) ≤
        OMA.S_mo_449763.halfLineDilationIntegral OMA.Proof_mo_449763.f OMA.Proof_mo_449763.g ((2 : ℝ) ^ k) := by
      rw [OMA.S_mo_449763.halfLineDilationIntegral]
      exact MeasureTheory.setIntegral_mono_set hint (Filter.Eventually.of_forall hnonneg)
        (Filter.Eventually.of_forall hI_sub)
    have h_eq : ∫ t in OMA.Proof_mo_449763.I k,
        OMA.Proof_mo_449763.f t * OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t) =
        (3 / 16 : ℝ) * (3 / 2 : ℝ) ^ k := by
      have h_on_Ik : Set.EqOn
          (fun t => OMA.Proof_mo_449763.f t * OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t))
          (fun _ => (4 : ℝ) ^ k * (3 : ℝ) ^ k) (OMA.Proof_mo_449763.I k) := by
        intro t ht
        have hft : OMA.Proof_mo_449763.f t = (4 : ℝ) ^ k := OMA.Proof_mo_449763.f_eq_on_I ht
        have h_scaled : (2 : ℝ) ^ k * t ∈ OMA.Proof_mo_449763.J k := by
          have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          have h3 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 := by
            rw [pow_succ, ← mul_assoc, h2]; ring
          refine ⟨?_, ?_⟩
          · have hlt := mul_le_mul_of_nonneg_left ht.1 hlam_pos.le
            calc
              1 / 2 + (1 / 4 : ℝ) ^ (k + 2)
                  = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 2)) := by
                rw [mul_add, h3, ← mul_assoc, h2, one_mul]
              _ ≤ (2 : ℝ) ^ k * t := hlt
          · have hrt := mul_lt_mul_of_pos_left ht.2 hlam_pos
            calc
              (2 : ℝ) ^ k * t
                  < (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 1)) := hrt
              _ = 1 / 2 + (1 / 4 : ℝ) ^ (k + 1) := by
                rw [mul_add, h3, ← mul_assoc, h2, one_mul]
        have hgt : OMA.Proof_mo_449763.g ((2 : ℝ) ^ k * t) = (3 : ℝ) ^ k := by
          rw [OMA.Proof_mo_449763.g_eq_g0_of_Ico01 (OMA.Proof_mo_449763.J_subset_Ico01 k h_scaled),
              OMA.Proof_mo_449763.g0_eq_on_J h_scaled]
        dsimp only
        rw [hft, hgt]
      have hmeasI : MeasurableSet (OMA.Proof_mo_449763.I k) := measurableSet_Ico
      rw [MeasureTheory.setIntegral_congr_fun hmeasI h_on_Ik,
          MeasureTheory.setIntegral_const, Measure.real_def, OMA.Proof_mo_449763.volume_I,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hpow : ((3 / 16 : ℝ) * (1 / 8 : ℝ) ^ k) * ((4 : ℝ) ^ k * (3 : ℝ) ^ k) =
          (3 / 16 : ℝ) * ((1 / 8 : ℝ) * 4 * 3) ^ k := by
        rw [mul_pow, mul_pow]; ring
      rw [hpow]
      norm_num
    linarith [hmono, h_eq]
  have h_div : Tendsto (fun k : ℕ => (3 / 16 : ℝ) * (3 / 2 : ℝ) ^ k) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h_seq_top : Tendsto (fun k : ℕ =>
      OMA.S_mo_449763.halfLineDilationIntegral OMA.Proof_mo_449763.f OMA.Proof_mo_449763.g ((2 : ℝ) ^ k))
      atTop atTop :=
    Filter.tendsto_atTop_mono h_lower h_div
  exact not_tendsto_atTop_of_tendsto_nhds hL_seq h_seq_top
