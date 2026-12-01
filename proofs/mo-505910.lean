import OMAStatements.S_mo_505910
import Mathlib

open OMA.S_mo_505910
open scoped Topology

private lemma partialDeriv_zero (v : ℂ × ℂ) : partialDeriv v 0 = 0 := by
  apply Subtype.ext
  change (↑(fun p : ℂ × ℂ => fderiv ℂ (fun _ => (0 : ℂ)) p v) :
      Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = ↑(fun _ : ℂ × ℂ => (0 : ℂ))
  rw [Filter.Germ.coe_eq]
  filter_upwards with p
  simp

private lemma partialDeriv_add (v : ℂ × ℂ) (a b : ConvPowerSeries2) :
    partialDeriv v (a + b) = partialDeriv v a + partialDeriv v b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  refine Filter.Germ.inductionOn₂ a b (fun f g hf hg => ?_) ha hb
  apply Subtype.ext
  change (↑(fun p : ℂ × ℂ => fderiv ℂ (f + g) p v) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
    ↑(fun p : ℂ × ℂ => fderiv ℂ f p v + fderiv ℂ g p v)
  rw [Filter.Germ.coe_eq]
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with p hfp hgp
  rw [fderiv_add hfp.differentiableAt hgp.differentiableAt]
  rfl

private lemma partialDeriv_mul (v : ℂ × ℂ) (a b : ConvPowerSeries2) :
    partialDeriv v (a * b) = a * partialDeriv v b + b * partialDeriv v a := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  refine Filter.Germ.inductionOn₂ a b (fun f g hf hg => ?_) ha hb
  apply Subtype.ext
  change (↑(fun p : ℂ × ℂ => fderiv ℂ (f * g) p v) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
    ↑(fun p : ℂ × ℂ => f p * fderiv ℂ g p v + g p * fderiv ℂ f p v)
  rw [Filter.Germ.coe_eq]
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with p hfp hgp
  rw [fderiv_mul hfp.differentiableAt hgp.differentiableAt]
  simp [smul_eq_mul]

private noncomputable def coordX : ConvPowerSeries2 :=
  ⟨(↑(fun p : ℂ × ℂ => p.1) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ),
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)⟩

private noncomputable def coordY : ConvPowerSeries2 :=
  ⟨(↑(fun p : ℂ × ℂ => p.2) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ),
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)⟩

private lemma partialDeriv_coordX (v : ℂ × ℂ) :
    partialDeriv v coordX =
      ⟨(↑(fun _ : ℂ × ℂ => v.1) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ), analyticAt_const⟩ := by
  apply Subtype.ext
  change (↑(fun p : ℂ × ℂ => fderiv ℂ Prod.fst p v) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
    ↑(fun _ : ℂ × ℂ => v.1)
  rw [Filter.Germ.coe_eq]
  filter_upwards with p
  rw [(hasFDerivAt_fst (𝕜 := ℂ) (p := p)).fderiv]
  rfl

private lemma partialDeriv_coordY (v : ℂ × ℂ) :
    partialDeriv v coordY =
      ⟨(↑(fun _ : ℂ × ℂ => v.2) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ), analyticAt_const⟩ := by
  apply Subtype.ext
  change (↑(fun p : ℂ × ℂ => fderiv ℂ Prod.snd p v) : Filter.Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
    ↑(fun _ : ℂ × ℂ => v.2)
  rw [Filter.Germ.coe_eq]
  filter_upwards with p
  rw [(hasFDerivAt_snd (𝕜 := ℂ) (p := p)).fderiv]
  rfl

private lemma partialDeriv_x_coordX : partialDeriv (1, 0) coordX = 1 := by
  rw [partialDeriv_coordX]
  rfl

private lemma partialDeriv_y_coordX : partialDeriv (0, 1) coordX = 0 := by
  rw [partialDeriv_coordX]
  rfl

private lemma partialDeriv_x_coordY : partialDeriv (1, 0) coordY = 0 := by
  rw [partialDeriv_coordY]
  rfl

private lemma partialDeriv_y_coordY : partialDeriv (0, 1) coordY = 1 := by
  rw [partialDeriv_coordY]
  rfl

private lemma jacDet_self (a : ConvPowerSeries2) : jacDet a a = 0 := by
  unfold jacDet
  ring

private lemma jacDet_swap (a b : ConvPowerSeries2) : jacDet b a = -jacDet a b := by
  unfold jacDet
  ring

private lemma jacDet_zero_left (a : ConvPowerSeries2) : jacDet 0 a = 0 := by
  unfold jacDet
  rw [partialDeriv_zero, partialDeriv_zero]
  ring

private lemma jacDet_zero_right (a : ConvPowerSeries2) : jacDet a 0 = 0 := by
  unfold jacDet
  rw [partialDeriv_zero, partialDeriv_zero]
  ring

private lemma jacDet_add_left (a b c : ConvPowerSeries2) :
    jacDet (a + b) c = jacDet a c + jacDet b c := by
  unfold jacDet
  rw [partialDeriv_add, partialDeriv_add]
  ring

private lemma jacDet_add_right (a b c : ConvPowerSeries2) :
    jacDet a (b + c) = jacDet a b + jacDet a c := by
  unfold jacDet
  rw [partialDeriv_add, partialDeriv_add]
  ring

private lemma jacDet_mul_left (c a b : ConvPowerSeries2) :
    jacDet (c * a) b = c * jacDet a b + a * jacDet c b := by
  unfold jacDet
  rw [partialDeriv_mul, partialDeriv_mul]
  ring

private lemma jacDet_mul_right (a c b : ConvPowerSeries2) :
    jacDet a (c * b) = c * jacDet a b + b * jacDet a c := by
  unfold jacDet
  rw [partialDeriv_mul, partialDeriv_mul]
  ring

private lemma jacDet_coordX_left (a : ConvPowerSeries2) :
    jacDet coordX a = partialDeriv (0, 1) a := by
  unfold jacDet
  rw [partialDeriv_x_coordX, partialDeriv_y_coordX]
  ring

private lemma jacDet_coordY_right (a : ConvPowerSeries2) :
    jacDet a coordY = partialDeriv (1, 0) a := by
  unfold jacDet
  rw [partialDeriv_x_coordY, partialDeriv_y_coordY]
  ring

private lemma jacDet_coordX_coordY : jacDet coordX coordY = 1 := by
  rw [jacDet_coordX_left, partialDeriv_y_coordY]

private lemma jacDet_mem_jacIdeal {k : ℕ} (f : Fin k → ConvPowerSeries2) (i j : Fin k) :
    jacDet (f i) (f j) ∈ jacIdeal f := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Ideal.subset_span ⟨i, j, hij, rfl⟩
  · rw [jacDet_self]
    exact Ideal.zero_mem _
  · rw [← neg_neg (jacDet (f i) (f j)), ← jacDet_swap]
    exact Submodule.neg_mem _ (Ideal.subset_span ⟨j, i, hji, rfl⟩)

private lemma mul_mem_of_hcond {k : ℕ} {f : Fin k → ConvPowerSeries2}
    (hmul : ∀ i j : Fin k, f i * f j ∈ jacIdeal f)
    {a b : ConvPowerSeries2}
    (ha : a ∈ Ideal.span (Set.range f)) (hb : b ∈ Ideal.span (Set.range f)) :
    a * b ∈ jacIdeal f := by
  refine Submodule.span_induction
    (p := fun x _ => x * b ∈ jacIdeal f) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => f i * y ∈ jacIdeal f) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨j, rfl⟩
      exact hmul i j
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Ideal.add_mem _ hx hy
    · intro c x _ hx
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ c hx
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Ideal.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ c hx

private lemma mul_partialDeriv_mem_of_hcond {k : ℕ} {f : Fin k → ConvPowerSeries2} {v : ℂ × ℂ}
    (hmul : ∀ i j : Fin k, f i * f j ∈ jacIdeal f)
    (hd : ∀ i j : Fin k, f i * partialDeriv v (f j) ∈ jacIdeal f)
    {a b : ConvPowerSeries2}
    (ha : a ∈ Ideal.span (Set.range f)) (hb : b ∈ Ideal.span (Set.range f)) :
    a * partialDeriv v b ∈ jacIdeal f := by
  refine Submodule.span_induction
    (p := fun y _ => a * partialDeriv v y ∈ jacIdeal f) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨j, rfl⟩
    refine Submodule.span_induction
      (p := fun x _ => x * partialDeriv v (f j) ∈ jacIdeal f) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact hd i j
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact Ideal.add_mem _ hx hy
    · intro c x _ hx
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ c hx
  · rw [partialDeriv_zero, mul_zero]
    exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [partialDeriv_add, mul_add]
    exact Ideal.add_mem _ hx hy
  · intro c x hx hrec
    rw [smul_eq_mul, partialDeriv_mul, mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_left_comm]
      exact Ideal.mul_mem_left _ c hrec
    · have hax : a * x ∈ jacIdeal f := mul_mem_of_hcond hmul ha hx
      have heq : a * (x * partialDeriv v c) = partialDeriv v c * (a * x) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ hax

private lemma jacDet_mem_of_hcond {k : ℕ} {f : Fin k → ConvPowerSeries2}
    (hmul : ∀ i j : Fin k, f i * f j ∈ jacIdeal f)
    (hdx : ∀ i j : Fin k, f i * partialDeriv (1, 0) (f j) ∈ jacIdeal f)
    (hdy : ∀ i j : Fin k, f i * partialDeriv (0, 1) (f j) ∈ jacIdeal f)
    {a b : ConvPowerSeries2}
    (ha : a ∈ Ideal.span (Set.range f)) (hb : b ∈ Ideal.span (Set.range f)) :
    jacDet a b ∈ jacIdeal f := by
  refine Submodule.span_induction
    (p := fun x _ => ∀ y ∈ Ideal.span (Set.range f), jacDet x y ∈ jacIdeal f) ?_ ?_ ?_ ?_ ha b hb
  · rintro _ ⟨i, rfl⟩ y hy
    refine Submodule.span_induction
      (p := fun z _ => jacDet (f i) z ∈ jacIdeal f) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      exact jacDet_mem_jacIdeal f i j
    · rw [jacDet_zero_right]
      exact Ideal.zero_mem _
    · intro z₁ z₂ _ _ hz₁ hz₂
      rw [jacDet_add_right]
      exact Ideal.add_mem _ hz₁ hz₂
    · intro c z hz hrec
      rw [smul_eq_mul, jacDet_mul_right]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ c hrec) ?_
      have h1 : z * partialDeriv (1, 0) (f i) ∈ jacIdeal f :=
        mul_partialDeriv_mem_of_hcond hmul hdx hz (Ideal.subset_span ⟨i, rfl⟩)
      have h2 : z * partialDeriv (0, 1) (f i) ∈ jacIdeal f :=
        mul_partialDeriv_mem_of_hcond hmul hdy hz (Ideal.subset_span ⟨i, rfl⟩)
      have heq : z * jacDet (f i) c =
          partialDeriv (0, 1) c * (z * partialDeriv (1, 0) (f i)) -
          partialDeriv (1, 0) c * (z * partialDeriv (0, 1) (f i)) := by
        unfold jacDet
        ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  · intro y _
    rw [jacDet_zero_left]
    exact Ideal.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂ y hy
    rw [jacDet_add_left]
    exact Ideal.add_mem _ (hx₁ y hy) (hx₂ y hy)
  · intro c x hx hrec y hy
    rw [smul_eq_mul, jacDet_mul_left]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ c (hrec y hy)) ?_
    have h1 : x * partialDeriv (0, 1) y ∈ jacIdeal f :=
      mul_partialDeriv_mem_of_hcond hmul hdy hx hy
    have h2 : x * partialDeriv (1, 0) y ∈ jacIdeal f :=
      mul_partialDeriv_mem_of_hcond hmul hdx hx hy
    have heq : x * jacDet c y =
        partialDeriv (1, 0) c * (x * partialDeriv (0, 1) y) -
        partialDeriv (0, 1) c * (x * partialDeriv (1, 0) y) := by
      unfold jacDet
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  intro k f
  constructor
  · intro hmax
    let g : Fin (3 * k) → ConvPowerSeries2 := fun r =>
      if h1 : r.val < k then f ⟨r.val, h1⟩
      else if h2 : r.val < 2 * k then coordX * f ⟨r.val - k, by omega⟩
      else coordY * f ⟨r.val - 2 * k, by omega⟩
    have hg0 : ∀ i : Fin k, g ⟨i.val, by omega⟩ = f i := by
      intro i
      simp [g, i.isLt]
    have hg1 : ∀ i : Fin k, g ⟨k + i.val, by omega⟩ = coordX * f i := by
      intro i
      have h1 : ¬ (k + i.val < k) := by omega
      have h2 : k + i.val < 2 * k := by omega
      simp [g, h1, h2]
    have hg2 : ∀ i : Fin k, g ⟨2 * k + i.val, by omega⟩ = coordY * f i := by
      intro i
      have h1 : ¬ (2 * k + i.val < k) := by omega
      have h2 : ¬ (2 * k + i.val < 2 * k) := by omega
      simp [g, h1, h2]
    have hspan : Ideal.span (Set.range g) = Ideal.span (Set.range f) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨r, rfl⟩
        dsimp only [g]
        split_ifs with h1 h2
        · exact Ideal.subset_span ⟨⟨r.val, h1⟩, rfl⟩
        · exact Ideal.mul_mem_left _ coordX (Ideal.subset_span ⟨⟨r.val - k, by omega⟩, rfl⟩)
        · exact Ideal.mul_mem_left _ coordY (Ideal.subset_span ⟨⟨r.val - 2 * k, by omega⟩, rfl⟩)
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨⟨i.val, by omega⟩, hg0 i⟩
    have hle : jacIdeal f ≤ jacIdeal g := by
      rw [jacIdeal, Ideal.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      rw [← hg0 i, ← hg0 j]
      exact jacDet_mem_jacIdeal g ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have heq : jacIdeal f = jacIdeal g := hmax (3 * k) g hspan hle
    have hdy : ∀ i j : Fin k, f i * partialDeriv (0, 1) (f j) ∈ jacIdeal f := by
      intro i j
      have hmem : jacDet (coordX * f i) (f j) ∈ jacIdeal f := by
        rw [heq, ← hg1 i, ← hg0 j]
        exact jacDet_mem_jacIdeal g ⟨k + i.val, by omega⟩ ⟨j.val, by omega⟩
      have hcalc : jacDet (coordX * f i) (f j) =
          coordX * jacDet (f i) (f j) + f i * partialDeriv (0, 1) (f j) := by
        rw [jacDet_mul_left, jacDet_coordX_left]
      have hsub : f i * partialDeriv (0, 1) (f j) =
          jacDet (coordX * f i) (f j) - coordX * jacDet (f i) (f j) := by
        rw [hcalc]
        ring
      rw [hsub]
      exact Ideal.sub_mem _ hmem (Ideal.mul_mem_left _ coordX (jacDet_mem_jacIdeal f i j))
    have hdx : ∀ i j : Fin k, f i * partialDeriv (1, 0) (f j) ∈ jacIdeal f := by
      intro i j
      have hmem : jacDet (f j) (coordY * f i) ∈ jacIdeal f := by
        rw [heq, ← hg0 j, ← hg2 i]
        exact jacDet_mem_jacIdeal g ⟨j.val, by omega⟩ ⟨2 * k + i.val, by omega⟩
      have hcalc : jacDet (f j) (coordY * f i) =
          coordY * jacDet (f j) (f i) + f i * partialDeriv (1, 0) (f j) := by
        rw [jacDet_mul_right, jacDet_coordY_right]
      have hsub : f i * partialDeriv (1, 0) (f j) =
          jacDet (f j) (coordY * f i) - coordY * jacDet (f j) (f i) := by
        rw [hcalc]
        ring
      rw [hsub]
      exact Ideal.sub_mem _ hmem (Ideal.mul_mem_left _ coordY (jacDet_mem_jacIdeal f j i))
    have hmul : ∀ i j : Fin k, f i * f j ∈ jacIdeal f := by
      intro i j
      have hmem : jacDet (coordX * f i) (coordY * f j) ∈ jacIdeal f := by
        rw [heq, ← hg1 i, ← hg2 j]
        exact jacDet_mem_jacIdeal g ⟨k + i.val, by omega⟩ ⟨2 * k + j.val, by omega⟩
      have hcalc : jacDet (coordX * f i) (coordY * f j) =
          coordX * coordY * jacDet (f i) (f j) +
          coordX * (f j * partialDeriv (1, 0) (f i)) +
          coordY * (f i * partialDeriv (0, 1) (f j)) +
          f i * f j := by
        rw [jacDet_mul_left, jacDet_mul_right, jacDet_mul_right,
          jacDet_coordY_right, jacDet_coordX_left, jacDet_coordX_coordY]
        ring
      have hsub : f i * f j =
          jacDet (coordX * f i) (coordY * f j) -
          coordX * coordY * jacDet (f i) (f j) -
          coordX * (f j * partialDeriv (1, 0) (f i)) -
          coordY * (f i * partialDeriv (0, 1) (f j)) := by
        rw [hcalc]
        ring
      rw [hsub]
      refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ hmem ?_) ?_) ?_
      · exact Ideal.mul_mem_left _ (coordX * coordY) (jacDet_mem_jacIdeal f i j)
      · exact Ideal.mul_mem_left _ coordX (hdx j i)
      · exact Ideal.mul_mem_left _ coordY (hdy i j)
    intro i j
    exact ⟨hmul i j, hdx i j, hdy i j⟩
  · intro hcond m g hspan hle
    apply le_antisymm hle
    rw [jacIdeal, Ideal.span_le]
    rintro _ ⟨i, j, _, rfl⟩
    have hi : g i ∈ Ideal.span (Set.range f) := by
      rw [← hspan]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hj : g j ∈ Ideal.span (Set.range f) := by
      rw [← hspan]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact jacDet_mem_of_hcond
      (fun a b => (hcond a b).1)
      (fun a b => (hcond a b).2.1)
      (fun a b => (hcond a b).2.2)
      hi hj
