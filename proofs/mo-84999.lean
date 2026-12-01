import OMAStatements.S_mo_84999
import Mathlib

open OMA.S_mo_84999
open Filter Topology

private lemma klDiv_pos {X : Type*} [Fintype X] (P Q : X → ℝ)
    (hP_pos : ∀ x, 0 < P x) (hP_sum : ∑ x, P x = 1)
    (hQ_pos : ∀ x, 0 < Q x) (hQ_sum : ∑ x, Q x = 1)
    (hne : P ≠ Q) : 0 < klDiv P Q := by
  have hne_pt : ∃ x₀ : X, P x₀ ≠ Q x₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨x₀, hx₀⟩ := hne_pt
  have hle : ∀ x ∈ (Finset.univ : Finset X),
      P x * Real.log (Q x / P x) ≤ Q x - P x := by
    intro x _
    have hdiv_pos : 0 < Q x / P x := div_pos (hQ_pos x) (hP_pos x)
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hP_pos x))
    have hsimp : P x * (Q x / P x - 1) = Q x - P x := by
      field_simp [ne_of_gt (hP_pos x)]
    linarith
  have hlt : P x₀ * Real.log (Q x₀ / P x₀) < Q x₀ - P x₀ := by
    have hdiv_pos : 0 < Q x₀ / P x₀ := div_pos (hQ_pos x₀) (hP_pos x₀)
    have hdiv_ne : Q x₀ / P x₀ ≠ 1 := by
      intro h1
      have : Q x₀ = P x₀ := (div_eq_one_iff_eq (ne_of_gt (hP_pos x₀))).mp h1
      exact hx₀ this.symm
    have hlog := Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlog (hP_pos x₀)
    have hsimp : P x₀ * (Q x₀ / P x₀ - 1) = Q x₀ - P x₀ := by
      field_simp [ne_of_gt (hP_pos x₀)]
    linarith
  have hsum_lt : ∑ x : X, P x * Real.log (Q x / P x) < ∑ x : X, (Q x - P x) :=
    Finset.sum_lt_sum hle ⟨x₀, Finset.mem_univ x₀, hlt⟩
  have hzero : ∑ x : X, (Q x - P x) = 0 := by
    rw [Finset.sum_sub_distrib, hQ_sum, hP_sum, sub_self]
  have hneg : ∑ x : X, P x * Real.log (Q x / P x) = -klDiv P Q := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.log_div (ne_of_gt (hQ_pos x)) (ne_of_gt (hP_pos x)),
        Real.log_div (ne_of_gt (hP_pos x)) (ne_of_gt (hQ_pos x))]
    ring
  linarith

private lemma rpow_term_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ t * b ^ (1 - t) = b * (a / b) ^ t := by
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hb), Real.rpow_sub hb, Real.rpow_one]
  have hb_ne : b ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb t)
  field_simp [hb_ne]

private lemma Z_hasDerivAt {X : Type*} [Fintype X] (P₁ P₂ : X → ℝ)
    (hP₁_pos : ∀ x, 0 < P₁ x) (hP₂_pos : ∀ x, 0 < P₂ x) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ x : X, (P₁ x) ^ s * (P₂ x) ^ (1 - s))
      (∑ x : X, (P₁ x) ^ t * (P₂ x) ^ (1 - t) * Real.log (P₁ x / P₂ x)) t := by
  have hterm : ∀ x ∈ (Finset.univ : Finset X),
      HasDerivAt (fun s : ℝ => (P₁ x) ^ s * (P₂ x) ^ (1 - s))
        ((P₁ x) ^ t * (P₂ x) ^ (1 - t) * Real.log (P₁ x / P₂ x)) t := by
    intro x _
    have heq : (fun s : ℝ => (P₁ x) ^ s * (P₂ x) ^ (1 - s)) =
        (fun s : ℝ => P₂ x * (P₁ x / P₂ x) ^ s) := by
      ext s
      exact rpow_term_eq (hP₁_pos x) (hP₂_pos x)
    rw [heq]
    have hdiv : 0 < P₁ x / P₂ x := div_pos (hP₁_pos x) (hP₂_pos x)
    have hd := (hasDerivAt_id t).const_rpow hdiv
    have hd2 := hd.const_mul (P₂ x)
    refine hd2.congr_deriv ?_
    simp only [id_eq]
    rw [rpow_term_eq (hP₁_pos x) (hP₂_pos x)]
    ring
  exact HasDerivAt.fun_sum hterm

private lemma exists_chernoff_minimizer {X : Type*} [Fintype X] (P₁ P₂ : X → ℝ)
    (hP₁_pos : ∀ x, 0 < P₁ x) (hP₁_sum : ∑ x, P₁ x = 1)
    (hP₂_pos : ∀ x, 0 < P₂ x) (hP₂_sum : ∑ x, P₂ x = 1)
    (hne : P₁ ≠ P₂) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      let Z := fun t : ℝ => ∑ x : X, (P₁ x) ^ t * (P₂ x) ^ (1 - t)
      0 < Z t₀ ∧ Z t₀ < 1 ∧
      chernoffInfo P₁ P₂ = -Real.log (Z t₀) ∧
      (∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) * Real.log (P₁ x / P₂ x) = 0) := by
  let Z : ℝ → ℝ := fun t => ∑ x : X, (P₁ x) ^ t * (P₂ x) ^ (1 - t)
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z
      (∑ x : X, (P₁ x) ^ t * (P₂ x) ^ (1 - t) * Real.log (P₁ x / P₂ x)) t :=
    Z_hasDerivAt P₁ P₂ hP₁_pos hP₂_pos
  have hZ_cont : Continuous Z :=
    continuous_iff_continuousAt.mpr fun t => (hZ_deriv t).continuousAt
  have hZ0 : Z 0 = 1 := by
    simp [Z, hP₂_sum]
  have hZ1 : Z 1 = 1 := by
    simp [Z, hP₁_sum]
  have hZ0' : HasDerivAt Z (-klDiv P₂ P₁) 0 := by
    convert hZ_deriv 0 using 1
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
    rw [Real.log_div (ne_of_gt (hP₁_pos x)) (ne_of_gt (hP₂_pos x)),
        Real.log_div (ne_of_gt (hP₂_pos x)) (ne_of_gt (hP₁_pos x))]
    ring
  have hZ1' : HasDerivAt Z (klDiv P₁ P₂) 1 := by
    convert hZ_deriv 1 using 1
    unfold klDiv
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  have hKL12 : 0 < klDiv P₁ P₂ := klDiv_pos P₁ P₂ hP₁_pos hP₁_sum hP₂_pos hP₂_sum hne
  have hKL21 : 0 < klDiv P₂ P₁ := klDiv_pos P₂ P₁ hP₂_pos hP₂_sum hP₁_pos hP₁_sum hne.symm
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hZ_cont.continuousOn
  have hlt1 : ∃ t ∈ Set.Icc (0 : ℝ) 1, Z t < 1 := by
    have hslope := hZ0'.tendsto_slope_zero_right
    have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (Z (0 + s) - Z 0) < 0 :=
      hslope.eventually (gt_mem_nhds (neg_lt_zero.mpr hKL21))
    have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
    have hev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨s, ⟨le_of_lt hs3, le_of_lt hs2⟩, ?_⟩
    simp only [smul_eq_mul, zero_add, hZ0] at hs1
    have hinv : 0 < s⁻¹ := inv_pos.mpr hs3
    nlinarith
  obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := hlt1
  have hZt₀_lt1 : Z t₀ < 1 := lt_of_le_of_lt (ht₀_min ht₁_mem) ht₁_lt
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0
    rw [h0, hZ0] at hZt₀_lt1
    exact lt_irrefl 1 hZt₀_lt1
  have ht₀_ne1 : t₀ ≠ 1 := by
    intro h1
    rw [h1, hZ1] at hZt₀_lt1
    exact lt_irrefl 1 hZt₀_lt1
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  have hloc : IsLocalMin Z t₀ :=
    ht₀_min.isLocalMin (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
  have hderiv0 : deriv Z t₀ = 0 := hloc.deriv_eq_zero
  have hsum0 : ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) * Real.log (P₁ x / P₂ x) = 0 := by
    rw [← (hZ_deriv t₀).deriv]
    exact hderiv0
  have hX_ne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (funext fun x => isEmptyElim x)
  have hZt₀_pos : 0 < Z t₀ := by
    obtain ⟨x₀⟩ := hX_ne
    exact Finset.sum_pos (fun x _ => mul_pos (Real.rpow_pos_of_pos (hP₁_pos x) _)
      (Real.rpow_pos_of_pos (hP₂_pos x) _)) ⟨x₀, Finset.mem_univ x₀⟩
  have hsInf : sInf (Z '' Set.Icc 0 1) = Z t₀ := by
    apply le_antisymm
    · refine csInf_le ?_ ⟨t₀, ht₀_mem, rfl⟩
      exact ⟨Z t₀, by rintro _ ⟨t, ht, rfl⟩; exact ht₀_min ht⟩
    · refine le_csInf ⟨Z t₀, t₀, ht₀_mem, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ht₀_min ht
  refine ⟨t₀, ht₀_Ioo, hZt₀_pos, hZt₀_lt1, ?_, hsum0⟩
  unfold chernoffInfo
  rw [hsInf]

private lemma chernoff_lt_min_kl {X : Type*} [Fintype X] (P₁ P₂ : X → ℝ)
    (hP₁_pos : ∀ x, 0 < P₁ x) (hP₁_sum : ∑ x, P₁ x = 1)
    (hP₂_pos : ∀ x, 0 < P₂ x) (hP₂_sum : ∑ x, P₂ x = 1)
    (hne : P₁ ≠ P₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hZt₀_pos : 0 < ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀))
    (hC : chernoffInfo P₁ P₂ = -Real.log (∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀))) :
    chernoffInfo P₁ P₂ < min (klDiv P₁ P₂) (klDiv P₂ P₁) := by
  set Z0 := ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)
  have hKL12 : 0 < klDiv P₁ P₂ := klDiv_pos P₁ P₂ hP₁_pos hP₁_sum hP₂_pos hP₂_sum hne
  have hKL21 : 0 < klDiv P₂ P₁ := klDiv_pos P₂ P₁ hP₂_pos hP₂_sum hP₁_pos hP₁_sum hne.symm
  have hlt1 : chernoffInfo P₁ P₂ < klDiv P₁ P₂ := by
    have hstep : ∀ x : X,
        P₁ x * ((1 - t₀) * Real.log (P₂ x / P₁ x) - Real.log Z0) ≤
        ((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₁ x := by
      intro x
      have hf_pos : 0 < (P₂ x / P₁ x) ^ (1 - t₀) :=
        Real.rpow_pos_of_pos (div_pos (hP₂_pos x) (hP₁_pos x)) _
      have hlog := Real.log_le_sub_one_of_pos (div_pos hf_pos hZt₀_pos)
      rw [Real.log_div (ne_of_gt hf_pos) (ne_of_gt hZt₀_pos),
          Real.log_rpow (div_pos (hP₂_pos x) (hP₁_pos x))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hP₁_pos x))
      have hterm : P₁ x * (P₂ x / P₁ x) ^ (1 - t₀) = (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) := by
        rw [Real.div_rpow (le_of_lt (hP₂_pos x)) (le_of_lt (hP₁_pos x)),
            Real.rpow_sub (hP₁_pos x), Real.rpow_one]
        have h1 : (P₁ x) ^ t₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP₁_pos x) t₀)
        have h2 : P₁ x ≠ 0 := ne_of_gt (hP₁_pos x)
        field_simp [h1, h2]
      calc P₁ x * ((1 - t₀) * Real.log (P₂ x / P₁ x) - Real.log Z0)
          ≤ P₁ x * ((P₂ x / P₁ x) ^ (1 - t₀) / Z0 - 1) := hmul
        _ = (P₁ x * (P₂ x / P₁ x) ^ (1 - t₀)) / Z0 - P₁ x := by ring
        _ = ((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₁ x := by rw [hterm]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep x
    have hrhs : ∑ x : X, (((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₁ x) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self (ne_of_gt hZt₀_pos), hP₁_sum, sub_self]
    have hlhs : ∑ x : X, P₁ x * ((1 - t₀) * Real.log (P₂ x / P₁ x) - Real.log Z0) =
        -(1 - t₀) * klDiv P₁ P₂ - Real.log Z0 := by
      have h1 : ∀ x : X, P₁ x * ((1 - t₀) * Real.log (P₂ x / P₁ x) - Real.log Z0) =
          -(1 - t₀) * (P₁ x * Real.log (P₁ x / P₂ x)) - Real.log Z0 * P₁ x := by
        intro x
        rw [Real.log_div (ne_of_gt (hP₂_pos x)) (ne_of_gt (hP₁_pos x)),
            Real.log_div (ne_of_gt (hP₁_pos x)) (ne_of_gt (hP₂_pos x))]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hP₁_sum, mul_one]
      rfl
    rw [hlhs, hrhs] at hsum
    rw [hC]
    nlinarith [ht₀.1]
  have hlt2 : chernoffInfo P₁ P₂ < klDiv P₂ P₁ := by
    have hstep : ∀ x : X,
        P₂ x * (t₀ * Real.log (P₁ x / P₂ x) - Real.log Z0) ≤
        ((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₂ x := by
      intro x
      have hf_pos : 0 < (P₁ x / P₂ x) ^ t₀ :=
        Real.rpow_pos_of_pos (div_pos (hP₁_pos x) (hP₂_pos x)) _
      have hlog := Real.log_le_sub_one_of_pos (div_pos hf_pos hZt₀_pos)
      rw [Real.log_div (ne_of_gt hf_pos) (ne_of_gt hZt₀_pos),
          Real.log_rpow (div_pos (hP₁_pos x) (hP₂_pos x))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hP₂_pos x))
      have hterm : P₂ x * (P₁ x / P₂ x) ^ t₀ = (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) :=
        (rpow_term_eq (hP₁_pos x) (hP₂_pos x)).symm
      calc P₂ x * (t₀ * Real.log (P₁ x / P₂ x) - Real.log Z0)
          ≤ P₂ x * ((P₁ x / P₂ x) ^ t₀ / Z0 - 1) := hmul
        _ = (P₂ x * (P₁ x / P₂ x) ^ t₀) / Z0 - P₂ x := by ring
        _ = ((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₂ x := by rw [hterm]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep x
    have hrhs : ∑ x : X, (((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0 - P₂ x) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self (ne_of_gt hZt₀_pos), hP₂_sum, sub_self]
    have hlhs : ∑ x : X, P₂ x * (t₀ * Real.log (P₁ x / P₂ x) - Real.log Z0) =
        -t₀ * klDiv P₂ P₁ - Real.log Z0 := by
      have h1 : ∀ x : X, P₂ x * (t₀ * Real.log (P₁ x / P₂ x) - Real.log Z0) =
          -t₀ * (P₂ x * Real.log (P₂ x / P₁ x)) - Real.log Z0 * P₂ x := by
        intro x
        rw [Real.log_div (ne_of_gt (hP₁_pos x)) (ne_of_gt (hP₂_pos x)),
            Real.log_div (ne_of_gt (hP₂_pos x)) (ne_of_gt (hP₁_pos x))]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hP₂_sum, mul_one]
      rfl
    rw [hlhs, hrhs] at hsum
    rw [hC]
    nlinarith [ht₀.2]
  exact lt_min hlt1 hlt2

private lemma prodProb_pos {X : Type*} (P : X → ℝ) (hP : ∀ x, 0 < P x) {n : ℕ}
    (ω : Fin n → X) : 0 < prodProb P ω :=
  Finset.prod_pos fun i _ => hP (ω i)

private lemma sum_prodProb {X : Type*} [Fintype X] (P : X → ℝ) (hP_sum : ∑ x, P x = 1) (n : ℕ) :
    ∑ ω : Fin n → X, prodProb P ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => P x)]
  simp [hP_sum]

private lemma bayesError_pos {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (P₁ P₂ : X → ℝ) (hP₁ : ∀ x, 0 < P₁ x) (hP₂ : ∀ x, 0 < P₂ x)
    (π₁ π₂ : ℝ) (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂) {n : ℕ} (A : Finset (Fin n → X)) :
    0 < bayesError P₁ P₂ π₁ π₂ A := by
  unfold bayesError typeIError typeIIError
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ω₀ : Fin n → X := fun _ => x₀
  by_cases h : ω₀ ∈ A
  · have h1 : 0 ≤ π₁ * ∑ ω ∈ Aᶜ, prodProb P₁ ω :=
      mul_nonneg (le_of_lt hπ₁) (Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₁ hP₁ ω))
    have h2 : 0 < π₂ * ∑ ω ∈ A, prodProb P₂ ω :=
      mul_pos hπ₂ (Finset.sum_pos (fun ω _ => prodProb_pos P₂ hP₂ ω) ⟨ω₀, h⟩)
    linarith
  · have h1 : 0 < π₁ * ∑ ω ∈ Aᶜ, prodProb P₁ ω :=
      mul_pos hπ₁ (Finset.sum_pos (fun ω _ => prodProb_pos P₁ hP₁ ω)
        ⟨ω₀, Finset.mem_compl.mpr h⟩)
    have h2 : 0 ≤ π₂ * ∑ ω ∈ A, prodProb P₂ ω :=
      mul_nonneg (le_of_lt hπ₂) (Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₂ hP₂ ω))
    linarith

private lemma second_moment_prod {X : Type*} [Fintype X] (Q L : X → ℝ)
    (hQ_sum : ∑ x, Q x = 1) (hmean : ∑ x, Q x * L x = 0) (n : ℕ) :
    ∑ ω : Fin n → X, prodProb Q ω * (∑ i : Fin n, L (ω i)) ^ 2 =
      (n : ℝ) * ∑ x : X, Q x * (L x) ^ 2 := by
  have hexp : ∀ ω : Fin n → X,
      prodProb Q ω * (∑ i : Fin n, L (ω i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, prodProb Q ω * (L (ω i) * L (ω j)) := by
    intro ω
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin n,
      ∑ ω : Fin n → X, ∑ j : Fin n, prodProb Q ω * (L (ω i) * L (ω j)) =
      ∑ j : Fin n, ∑ ω : Fin n → X, prodProb Q ω * (L (ω i) * L (ω j)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  have hterm : ∀ i j : Fin n,
      ∑ ω : Fin n → X, prodProb Q ω * (L (ω i) * L (ω j)) =
      if i = j then ∑ x : X, Q x * (L x) ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hprod : ∀ ω : Fin n → X,
          prodProb Q ω * (L (ω i) * L (ω i)) =
          ∏ k : Fin n, (if k = i then Q (ω k) * (L (ω k)) ^ 2 else Q (ω k)) := by
        intro ω
        unfold prodProb
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have herase : ∏ k ∈ Finset.univ.erase i, (if k = i then Q (ω k) * (L (ω k)) ^ 2 else Q (ω k)) =
            ∏ k ∈ Finset.univ.erase i, Q (ω k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [if_neg (Finset.ne_of_mem_erase hk)]
        rw [herase]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (k : Fin n) (x : X) =>
        if k = i then Q x * (L x) ^ 2 else Q x)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true]
      have herase : ∏ k ∈ Finset.univ.erase i, ∑ x : X, (if k = i then Q x * (L x) ^ 2 else Q x) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk, hQ_sum]
      rw [herase, mul_one]
    · simp only [hij, ite_false]
      have hprod : ∀ ω : Fin n → X,
          prodProb Q ω * (L (ω i) * L (ω j)) =
          ∏ k : Fin n, (if k = i then Q (ω k) * L (ω k)
            else if k = j then Q (ω k) * L (ω k) else Q (ω k)) := by
        intro ω
        unfold prodProb
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_mem]
        rw [← Finset.mul_prod_erase _ _ hj_mem]
        simp only [Ne.symm hij, ite_false, ite_true]
        have herase : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then Q (ω k) * L (ω k) else if k = j then Q (ω k) * L (ω k) else Q (ω k)) =
            ∏ k ∈ (Finset.univ.erase i).erase j, Q (ω k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        rw [herase]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (k : Fin n) (x : X) =>
        if k = i then Q x * L x else if k = j then Q x * L x else Q x)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hmean])
  simp_rw [hterm]
  simp

private lemma chernoff_converse {X : Type*} [Fintype X] [DecidableEq X]
    (P₁ P₂ : X → ℝ)
    (hP₁_pos : ∀ x, 0 < P₁ x)
    (hP₂_pos : ∀ x, 0 < P₂ x)
    (π₁ π₂ : ℝ) (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hZt₀_pos : 0 < ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀))
    (hC : chernoffInfo P₁ P₂ = -Real.log (∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)))
    (hsum0 : ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) * Real.log (P₁ x / P₂ x) = 0)
    (A : ∀ n : ℕ, Finset (Fin n → X))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) ≤ chernoffInfo P₁ P₂ + ε := by
  set Z0 := ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)
  let Q : X → ℝ := fun x => ((P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)) / Z0
  let L : X → ℝ := fun x => Real.log (P₁ x / P₂ x)
  have hQ_pos : ∀ x, 0 < Q x := fun x =>
    div_pos (mul_pos (Real.rpow_pos_of_pos (hP₁_pos x) _) (Real.rpow_pos_of_pos (hP₂_pos x) _))
      hZt₀_pos
  have hQ_sum : ∑ x : X, Q x = 1 := by
    simp only [Q, ← Finset.sum_div]
    exact div_self (ne_of_gt hZt₀_pos)
  have hmean : ∑ x : X, Q x * L x = 0 := by
    have : ∑ x : X, Q x * L x =
        (∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀) * Real.log (P₁ x / P₂ x)) / Z0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Q, L]
      ring
    rw [this, hsum0, zero_div]
  set σ2 : ℝ := ∑ x : X, Q x * (L x) ^ 2
  have hσ2_nonneg : 0 ≤ σ2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (le_of_lt (hQ_pos x)) (sq_nonneg _)
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set m : ℝ := min π₁ π₂ / 2
  have hm : 0 < m := div_pos (lt_min hπ₁ hπ₂) (by norm_num)
  have hev_cheb : ∀ᶠ n : ℕ in atTop, σ2 / ((n : ℝ) * δ ^ 2) ≤ 1 / 2 := by
    have htend : Tendsto (fun n : ℕ => (σ2 / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (σ2 / δ ^ 2)
    have h1 := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1] with n hn
    have heq : σ2 / ((n : ℝ) * δ ^ 2) = (σ2 / δ ^ 2) / (n : ℝ) := by ring
    rw [heq]
    exact le_of_lt hn
  have hev_log : ∀ᶠ n : ℕ in atTop, -(Real.log m) / (n : ℝ) ≤ δ := by
    have htend : Tendsto (fun n : ℕ => -(Real.log m) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (-(Real.log m))
    filter_upwards [htend.eventually (gt_mem_nhds hδ)] with n hn
    exact le_of_lt hn
  have hev_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.cast_pos.mpr (by omega)
  filter_upwards [hev_cheb, hev_log, hev_pos] with n hcheb hlogm hn_pos
  let T : Finset (Fin n → X) :=
    Finset.univ.filter (fun ω : Fin n → X => |∑ i : Fin n, L (ω i)| ≤ (n : ℝ) * δ)
  have hTc_bound : ∑ ω ∈ Tᶜ, prodProb Q ω ≤ 1 / 2 := by
    have h1 : ((n : ℝ) * δ) ^ 2 * ∑ ω ∈ Tᶜ, prodProb Q ω ≤
        ∑ ω ∈ Tᶜ, prodProb Q ω * (∑ i : Fin n, L (ω i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hnot : ¬ |∑ i : Fin n, L (ω i)| ≤ (n : ℝ) * δ := by
        simpa [T] using hω
      push Not at hnot
      have hsq : ((n : ℝ) * δ) ^ 2 ≤ (∑ i : Fin n, L (ω i)) ^ 2 := by
        rw [← sq_abs (∑ i : Fin n, L (ω i))]
        exact sq_le_sq' (by linarith [mul_pos hn_pos hδ]) (le_of_lt hnot)
      have hqp := le_of_lt (prodProb_pos Q hQ_pos ω)
      nlinarith
    have h2 : ∑ ω ∈ Tᶜ, prodProb Q ω * (∑ i : Fin n, L (ω i)) ^ 2 ≤
        ∑ ω : Fin n → X, prodProb Q ω * (∑ i : Fin n, L (ω i)) ^ 2 := by
      refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
      exact mul_nonneg (le_of_lt (prodProb_pos Q hQ_pos ω)) (sq_nonneg _)
    have h3 := second_moment_prod Q L hQ_sum hmean n
    have hnd_pos : 0 < ((n : ℝ) * δ) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hδ)
    have h4 : ∑ ω ∈ Tᶜ, prodProb Q ω ≤ ((n : ℝ) * σ2) / ((n : ℝ) * δ) ^ 2 := by
      rw [le_div_iff₀ hnd_pos]
      linarith
    have h5 : ((n : ℝ) * σ2) / ((n : ℝ) * δ) ^ 2 = σ2 / ((n : ℝ) * δ ^ 2) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hδ]
    linarith
  have hT_ge : 1 / 2 ≤ ∑ ω ∈ T, prodProb Q ω := by
    have htot := sum_prodProb Q hQ_sum n
    have hadd := Finset.sum_add_sum_compl T (fun ω => prodProb Q ω)
    linarith
  have hpt : ∀ ω ∈ T,
      prodProb Q ω * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) ≤
        min (prodProb P₁ ω) (prodProb P₂ ω) := by
    intro ω hω
    have habs : |∑ i : Fin n, L (ω i)| ≤ (n : ℝ) * δ := (Finset.mem_filter.mp hω).2
    have hbounds := abs_le.mp habs
    have hQprod : prodProb Q ω * Z0 ^ n =
        ∏ i : Fin n, ((P₁ (ω i)) ^ t₀ * (P₂ (ω i)) ^ (1 - t₀)) := by
      unfold prodProb
      simp only [Q, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact div_mul_cancel₀ _ (ne_of_gt (pow_pos hZt₀_pos n))
    have hP1_eq : prodProb P₁ ω =
        prodProb Q ω * Z0 ^ n * Real.exp ((1 - t₀) * ∑ i : Fin n, L (ω i)) := by
      rw [hQprod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      unfold prodProb
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : Real.exp ((1 - t₀) * L (ω i)) = (P₁ (ω i) / P₂ (ω i)) ^ (1 - t₀) := by
        simp only [L]
        rw [Real.rpow_def_of_pos (div_pos (hP₁_pos (ω i)) (hP₂_pos (ω i))), mul_comm]
      rw [h1, Real.div_rpow (le_of_lt (hP₁_pos (ω i))) (le_of_lt (hP₂_pos (ω i))),
          Real.rpow_sub (hP₁_pos (ω i)), Real.rpow_one]
      have ha : (P₁ (ω i)) ^ t₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP₁_pos (ω i)) _)
      have hb : (P₂ (ω i)) ^ (1 - t₀) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP₂_pos (ω i)) _)
      field_simp [ha, hb]
    have hP2_eq : prodProb P₂ ω =
        prodProb Q ω * Z0 ^ n * Real.exp (-t₀ * ∑ i : Fin n, L (ω i)) := by
      rw [hQprod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      unfold prodProb
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : Real.exp (-t₀ * L (ω i)) = (P₂ (ω i) / P₁ (ω i)) ^ t₀ := by
        simp only [L]
        rw [Real.rpow_def_of_pos (div_pos (hP₂_pos (ω i)) (hP₁_pos (ω i))),
            Real.log_div (ne_of_gt (hP₂_pos (ω i))) (ne_of_gt (hP₁_pos (ω i))),
            Real.log_div (ne_of_gt (hP₁_pos (ω i))) (ne_of_gt (hP₂_pos (ω i)))]
        congr 1
        ring
      rw [h1, Real.div_rpow (le_of_lt (hP₂_pos (ω i))) (le_of_lt (hP₁_pos (ω i))),
          Real.rpow_sub (hP₂_pos (ω i)), Real.rpow_one]
      have ha : (P₁ (ω i)) ^ t₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP₁_pos (ω i)) _)
      have hb : (P₂ (ω i)) ^ t₀ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP₂_pos (ω i)) _)
      field_simp [ha, hb]
    have hcoeff_pos : 0 ≤ prodProb Q ω * Z0 ^ n :=
      mul_nonneg (le_of_lt (prodProb_pos Q hQ_pos ω)) (pow_nonneg (le_of_lt hZt₀_pos) n)
    refine le_min ?_ ?_
    · rw [hP1_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_pos
      nlinarith [ht₀.1, ht₀.2, hbounds.1, hbounds.2, mul_pos hn_pos hδ]
    · rw [hP2_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_pos
      nlinarith [ht₀.1, ht₀.2, hbounds.1, hbounds.2, mul_pos hn_pos hδ]
  have herr_lb : m * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) ≤ bayesError P₁ P₂ π₁ π₂ (A n) := by
    have h1 : ∑ ω ∈ T, min (prodProb P₁ ω) (prodProb P₂ ω) ≤
        typeIError P₁ (A n) + typeIIError P₂ (A n) := by
      have hsplit : ∑ ω ∈ T, min (prodProb P₁ ω) (prodProb P₂ ω) ≤
          ∑ ω : Fin n → X, min (prodProb P₁ ω) (prodProb P₂ ω) :=
        Finset.sum_le_univ_sum_of_nonneg fun ω =>
          le_min (le_of_lt (prodProb_pos P₁ hP₁_pos ω)) (le_of_lt (prodProb_pos P₂ hP₂_pos ω))
      have hcomp : ∑ ω : Fin n → X, min (prodProb P₁ ω) (prodProb P₂ ω) =
          (∑ ω ∈ A n, min (prodProb P₁ ω) (prodProb P₂ ω)) +
          (∑ ω ∈ (A n)ᶜ, min (prodProb P₁ ω) (prodProb P₂ ω)) :=
        (Finset.sum_add_sum_compl (A n) _).symm
      have hA : ∑ ω ∈ A n, min (prodProb P₁ ω) (prodProb P₂ ω) ≤ typeIIError P₂ (A n) :=
        Finset.sum_le_sum fun ω _ => min_le_right _ _
      have hAc : ∑ ω ∈ (A n)ᶜ, min (prodProb P₁ ω) (prodProb P₂ ω) ≤ typeIError P₁ (A n) :=
        Finset.sum_le_sum fun ω _ => min_le_left _ _
      linarith
    have h2 : min π₁ π₂ * (typeIError P₁ (A n) + typeIIError P₂ (A n)) ≤
        bayesError P₁ P₂ π₁ π₂ (A n) := by
      unfold bayesError typeIError typeIIError
      have hα : 0 ≤ ∑ ω ∈ (A n)ᶜ, prodProb P₁ ω :=
        Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₁ hP₁_pos ω)
      have hβ : 0 ≤ ∑ ω ∈ A n, prodProb P₂ ω :=
        Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₂ hP₂_pos ω)
      nlinarith [min_le_left π₁ π₂, min_le_right π₁ π₂]
    have h3 : (∑ ω ∈ T, prodProb Q ω) * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) ≤
        ∑ ω ∈ T, min (prodProb P₁ ω) (prodProb P₂ ω) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum hpt
    have h4 : (1 / 2) * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) ≤
        (∑ ω ∈ T, prodProb Q ω) * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) := by
      have hpos : 0 ≤ Z0 ^ n * Real.exp (-((n : ℝ) * δ)) :=
        mul_nonneg (pow_nonneg (le_of_lt hZt₀_pos) n) (le_of_lt (Real.exp_pos _))
      nlinarith
    have hmin_pos : 0 < min π₁ π₂ := lt_min hπ₁ hπ₂
    have hm_eq : m * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) =
        min π₁ π₂ * ((1 / 2) * Z0 ^ n * Real.exp (-((n : ℝ) * δ))) := by
      simp only [m]
      ring
    rw [hm_eq]
    nlinarith
  have hlb_pos : 0 < m * Z0 ^ n * Real.exp (-((n : ℝ) * δ)) :=
    mul_pos (mul_pos hm (pow_pos hZt₀_pos n)) (Real.exp_pos _)
  have hlog_le := Real.log_le_log hlb_pos herr_lb
  rw [Real.log_mul (ne_of_gt (mul_pos hm (pow_pos hZt₀_pos n))) (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt hm) (ne_of_gt (pow_pos hZt₀_pos n)),
      Real.log_pow, Real.log_exp] at hlog_le
  have hdiv : -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) ≤
      -(Real.log m + (n : ℝ) * Real.log Z0 + -((n : ℝ) * δ)) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right (neg_le_neg hlog_le) (le_of_lt hn_pos)
  have hsimp : -(Real.log m + (n : ℝ) * Real.log Z0 + -((n : ℝ) * δ)) / (n : ℝ) =
      -Real.log Z0 + δ + -(Real.log m) / (n : ℝ) := by
    field_simp [ne_of_gt hn_pos]
    ring
  rw [hsimp] at hdiv
  rw [hC]
  have hδ_eq : δ = ε / 2 := rfl
  linarith

private lemma chernoff_achievability {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (P₁ P₂ : X → ℝ)
    (hP₁_pos : ∀ x, 0 < P₁ x) (hP₂_pos : ∀ x, 0 < P₂ x)
    (π₁ π₂ : ℝ) (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hZt₀_pos : 0 < ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀))
    (hC : chernoffInfo P₁ P₂ = -Real.log (∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)))
    (hconv : ∀ A : ∀ n : ℕ, Finset (Fin n → X), ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) ≤ chernoffInfo P₁ P₂ + ε) :
    ∃ A : ∀ n : ℕ, Finset (Fin n → X),
      Tendsto (fun n : ℕ => -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ))
        atTop (𝓝 (chernoffInfo P₁ P₂)) := by
  set Z0 := ∑ x : X, (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀)
  let A_opt : ∀ n : ℕ, Finset (Fin n → X) := fun n =>
    Finset.univ.filter (fun ω : Fin n → X => π₂ * prodProb P₂ ω ≤ π₁ * prodProb P₁ ω)
  refine ⟨A_opt, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := hconv A_opt (ε / 2) (by linarith)
  set K : ℝ := π₁ ^ t₀ * π₂ ^ (1 - t₀)
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos hπ₁ _) (Real.rpow_pos_of_pos hπ₂ _)
  have hK_tend : Tendsto (fun n : ℕ => -(Real.log K) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (-(Real.log K))
  have hlo_ev : ∀ᶠ n : ℕ in atTop, -(ε / 2) < -(Real.log K) / (n : ℝ) :=
    hK_tend.eventually (lt_mem_nhds (by linarith))
  have hpos_ev : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.cast_pos.mpr (by omega)
  have hcomb : ∀ᶠ n : ℕ in atTop,
      dist (-(Real.log (bayesError P₁ P₂ π₁ π₂ (A_opt n))) / (n : ℝ)) (chernoffInfo P₁ P₂) < ε := by
    filter_upwards [hup, hlo_ev, hpos_ev] with n hn_up hn_lo hn_pos
    have herr_ub : bayesError P₁ P₂ π₁ π₂ (A_opt n) ≤ K * Z0 ^ n := by
      have h1 : ∀ ω ∈ A_opt n,
          π₂ * prodProb P₂ ω ≤ (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
        intro ω hω
        have hle : π₂ * prodProb P₂ ω ≤ π₁ * prodProb P₁ ω := (Finset.mem_filter.mp hω).2
        have hp2 : 0 < π₂ * prodProb P₂ ω := mul_pos hπ₂ (prodProb_pos P₂ hP₂_pos ω)
        calc π₂ * prodProb P₂ ω
            = (π₂ * prodProb P₂ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
              rw [← Real.rpow_add hp2]; norm_num
          _ ≤ (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
              refine mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (le_of_lt hp2) hle (le_of_lt ht₀.1))
                (le_of_lt (Real.rpow_pos_of_pos hp2 _))
      have h2 : ∀ ω ∈ (A_opt n)ᶜ,
          π₁ * prodProb P₁ ω ≤ (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
        intro ω hω
        have hlt : π₁ * prodProb P₁ ω < π₂ * prodProb P₂ ω := by
          have : ¬ (π₂ * prodProb P₂ ω ≤ π₁ * prodProb P₁ ω) := by
            simpa [A_opt] using hω
          linarith
        have hp1 : 0 < π₁ * prodProb P₁ ω := mul_pos hπ₁ (prodProb_pos P₁ hP₁_pos ω)
        calc π₁ * prodProb P₁ ω
            = (π₁ * prodProb P₁ ω) ^ t₀ * (π₁ * prodProb P₁ ω) ^ (1 - t₀) := by
              rw [← Real.rpow_add hp1]; norm_num
          _ ≤ (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_of_lt hp1) (le_of_lt hlt) (by linarith [ht₀.2]))
                (le_of_lt (Real.rpow_pos_of_pos hp1 _))
      have hsum : bayesError P₁ P₂ π₁ π₂ (A_opt n) ≤
          ∑ ω : Fin n → X, (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) := by
        unfold bayesError typeIError typeIIError
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_add_sum_compl (A_opt n)
          (fun ω => (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀))]
        linarith [Finset.sum_le_sum h1, Finset.sum_le_sum h2]
      have heq : ∑ ω : Fin n → X, (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) =
          K * Z0 ^ n := by
        have hterm : ∀ ω : Fin n → X,
            (π₁ * prodProb P₁ ω) ^ t₀ * (π₂ * prodProb P₂ ω) ^ (1 - t₀) =
            K * ∏ i : Fin n, ((P₁ (ω i)) ^ t₀ * (P₂ (ω i)) ^ (1 - t₀)) := by
          intro ω
          rw [Real.mul_rpow (le_of_lt hπ₁) (le_of_lt (prodProb_pos P₁ hP₁_pos ω)),
              Real.mul_rpow (le_of_lt hπ₂) (le_of_lt (prodProb_pos P₂ hP₂_pos ω))]
          unfold prodProb
          rw [← Real.finsetProd_rpow _ _ (fun i _ => le_of_lt (hP₁_pos (ω i))),
              ← Real.finsetProd_rpow _ _ (fun i _ => le_of_lt (hP₂_pos (ω i))),
              Finset.prod_mul_distrib]
          simp only [K]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => (P₁ x) ^ t₀ * (P₂ x) ^ (1 - t₀))]
        simp [Z0]
      linarith
    have herr_pos := bayesError_pos P₁ P₂ hP₁_pos hP₂_pos π₁ π₂ hπ₁ hπ₂ (A_opt n)
    have hlog := Real.log_le_log herr_pos herr_ub
    rw [Real.log_mul (ne_of_gt hK_pos) (ne_of_gt (pow_pos hZt₀_pos n)), Real.log_pow] at hlog
    have hlo : -(Real.log K) / (n : ℝ) - Real.log Z0 ≤
        -(Real.log (bayesError P₁ P₂ π₁ π₂ (A_opt n))) / (n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog) (le_of_lt hn_pos)
      have hsimp : -(Real.log K + (n : ℝ) * Real.log Z0) / (n : ℝ) =
          -(Real.log K) / (n : ℝ) - Real.log Z0 := by
        field_simp [ne_of_gt hn_pos]
        ring
      linarith
    rw [Real.dist_eq, abs_lt]
    rw [hC] at hn_up ⊢
    constructor <;> linarith
  exact eventually_atTop.mp hcomb

theorem OMA.solution : type_of% @OMA.S_mo_84999.main := by
  intro X _ _ P₁ P₂ hP₁_pos hP₁_sum hP₂_pos hP₂_sum hne π₁ π₂ hπ₁ hπ₂ hπ_sum
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (funext fun x => isEmptyElim x)
  obtain ⟨t₀, ht₀, hZt₀_pos, hZt₀_lt1, hC, hsum0⟩ :=
    exists_chernoff_minimizer P₁ P₂ hP₁_pos hP₁_sum hP₂_pos hP₂_sum hne
  have hstrict : chernoffInfo P₁ P₂ < min (klDiv P₁ P₂) (klDiv P₂ P₁) :=
    chernoff_lt_min_kl P₁ P₂ hP₁_pos hP₁_sum hP₂_pos hP₂_sum hne ht₀ hZt₀_pos hC
  have hconv : ∀ A : ∀ n : ℕ, Finset (Fin n → X), ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) ≤ chernoffInfo P₁ P₂ + ε :=
    chernoff_converse P₁ P₂ hP₁_pos hP₂_pos π₁ π₂ hπ₁ hπ₂ ht₀ hZt₀_pos hC hsum0
  have hach : ∃ A : ∀ n : ℕ, Finset (Fin n → X),
      Tendsto (fun n : ℕ => -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ))
        atTop (𝓝 (chernoffInfo P₁ P₂)) :=
    chernoff_achievability P₁ P₂ hP₁_pos hP₂_pos π₁ π₂ hπ₁ hπ₂ ht₀ hZt₀_pos hC hconv
  have htrade : ∀ (A : ∀ n : ℕ, Finset (Fin n → X)) (L₁ L₂ : ℝ),
      Tendsto (fun n : ℕ => -(Real.log (typeIError P₁ (A n))) / (n : ℝ)) atTop (𝓝 L₁) →
      Tendsto (fun n : ℕ => -(Real.log (typeIIError P₂ (A n))) / (n : ℝ)) atTop (𝓝 L₂) →
      min L₁ L₂ ≤ chernoffInfo P₁ P₂ := by
    intro A L₁ L₂ hL₁ hL₂
    by_contra hgt
    push Not at hgt
    set δ : ℝ := (min L₁ L₂ - chernoffInfo P₁ P₂) / 3
    have hδ_eq : δ = (min L₁ L₂ - chernoffInfo P₁ P₂) / 3 := rfl
    have hδ : 0 < δ := by linarith
    have hC_pos : 0 < chernoffInfo P₁ P₂ := by
      rw [hC]
      exact neg_pos.mpr (Real.log_neg hZt₀_pos hZt₀_lt1)
    have h1 : ∀ᶠ n : ℕ in atTop,
        min L₁ L₂ - δ < -(Real.log (typeIError P₁ (A n))) / (n : ℝ) :=
      hL₁.eventually (lt_mem_nhds (lt_of_lt_of_le (by linarith) (min_le_left L₁ L₂)))
    have h2 : ∀ᶠ n : ℕ in atTop,
        min L₁ L₂ - δ < -(Real.log (typeIIError P₂ (A n))) / (n : ℝ) :=
      hL₂.eventually (lt_mem_nhds (lt_of_lt_of_le (by linarith) (min_le_right L₁ L₂)))
    have h3 := hconv A δ hδ
    have h4 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Nat.cast_pos.mpr (by omega)
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
    have hm_pos : 0 < min L₁ L₂ - δ := by linarith
    have hα_pos : 0 < typeIError P₁ (A n) := by
      have hnn : 0 ≤ typeIError P₁ (A n) :=
        Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₁ hP₁_pos ω)
      refine lt_of_le_of_ne hnn ?_
      intro heq
      rw [← heq, Real.log_zero, neg_zero, zero_div] at hn1
      linarith
    have hβ_pos : 0 < typeIIError P₂ (A n) := by
      have hnn : 0 ≤ typeIIError P₂ (A n) :=
        Finset.sum_nonneg fun ω _ => le_of_lt (prodProb_pos P₂ hP₂_pos ω)
      refine lt_of_le_of_ne hnn ?_
      intro heq
      rw [← heq, Real.log_zero, neg_zero, zero_div] at hn2
      linarith
    have hα_le : typeIError P₁ (A n) ≤ Real.exp (-((n : ℝ) * (min L₁ L₂ - δ))) := by
      have hlog : Real.log (typeIError P₁ (A n)) ≤ -((n : ℝ) * (min L₁ L₂ - δ)) := by
        have := (lt_div_iff₀ hn4).mp hn1
        linarith
      calc typeIError P₁ (A n)
          = Real.exp (Real.log (typeIError P₁ (A n))) := (Real.exp_log hα_pos).symm
        _ ≤ Real.exp (-((n : ℝ) * (min L₁ L₂ - δ))) := Real.exp_le_exp.mpr hlog
    have hβ_le : typeIIError P₂ (A n) ≤ Real.exp (-((n : ℝ) * (min L₁ L₂ - δ))) := by
      have hlog : Real.log (typeIIError P₂ (A n)) ≤ -((n : ℝ) * (min L₁ L₂ - δ)) := by
        have := (lt_div_iff₀ hn4).mp hn2
        linarith
      calc typeIIError P₂ (A n)
          = Real.exp (Real.log (typeIIError P₂ (A n))) := (Real.exp_log hβ_pos).symm
        _ ≤ Real.exp (-((n : ℝ) * (min L₁ L₂ - δ))) := Real.exp_le_exp.mpr hlog
    have he_le : bayesError P₁ P₂ π₁ π₂ (A n) ≤ Real.exp (-((n : ℝ) * (min L₁ L₂ - δ))) := by
      unfold bayesError
      nlinarith
    have he_pos := bayesError_pos P₁ P₂ hP₁_pos hP₂_pos π₁ π₂ hπ₁ hπ₂ (A n)
    have hlog_e := Real.log_le_log he_pos he_le
    rw [Real.log_exp] at hlog_e
    have hge : min L₁ L₂ - δ ≤ -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) := by
      rw [le_div_iff₀ hn4]
      linarith
    linarith
  have hno_stein : ¬ ∃ A : ∀ n : ℕ, Finset (Fin n → X),
      Tendsto (fun n : ℕ => -(Real.log (typeIError P₁ (A n))) / (n : ℝ))
        atTop (𝓝 (klDiv P₂ P₁)) ∧
      Tendsto (fun n : ℕ => -(Real.log (typeIIError P₂ (A n))) / (n : ℝ))
        atTop (𝓝 (klDiv P₁ P₂)) := by
    rintro ⟨A, hA1, hA2⟩
    have hle := htrade A (klDiv P₂ P₁) (klDiv P₁ P₂) hA1 hA2
    rw [min_comm] at hle
    linarith
  exact ⟨hstrict, hach, hconv, htrade, hno_stein⟩
