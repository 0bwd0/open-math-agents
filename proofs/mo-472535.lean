import OMAStatements.S_mo_472535

open Finset OMA.S_mo_472535
open scoped BigOperators

namespace VarianceMatchingProof

noncomputable section

private theorem deviation_sum {E : Type*} (w : E → ℝ) (s : Finset E) (hs : s.Nonempty) :
    ∑ e ∈ s, (w e - centerMean w s) = 0 := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (card_pos.mpr hs)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, centerMean]
  field_simp
  ring

private theorem centerCost_eq {E : Type*} (w : E → ℝ) (s : Finset E) (hs : s.Nonempty) (c : ℝ) :
    centerCost w s c = varianceSum w s + s.card * (c - centerMean w s) ^ 2 := by
  unfold centerCost varianceSum
  let m := centerMean w s
  change ∑ e ∈ s, (w e - c)^2 = ∑ e ∈ s, (w e - m)^2 + (s.card : ℝ) * (c - m)^2
  calc
    _ = ∑ e ∈ s, ((w e - m)^2 + (2 * (m - c)) * (w e - m) + (c - m)^2) := by
          apply sum_congr rfl
          intro e _
          ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, deviation_sum w s hs,
        mul_zero, add_zero, sum_const, nsmul_eq_mul]

private theorem variance_le_center {E : Type*} (w : E → ℝ) (s : Finset E) (hs : s.Nonempty)
    (c : ℝ) : varianceSum w s ≤ centerCost w s c := by
  rw [centerCost_eq w s hs]
  have pos : 0 ≤ (s.card : ℝ) * (c - centerMean w s)^2 := by positivity
  linarith

private theorem gap_variance {E : Type*} (w : E → ℝ) (s : Finset E) (hs : s.Nonempty)
    (a b : ℝ) (outside : ∀ e ∈ s, w e ≤ a ∨ b ≤ w e) (hab : a ≤ b) :
    s.card * (centerMean w s - a) * (b - centerMean w s) ≤ varianceSum w s := by
  have positive : 0 ≤ ∑ e ∈ s, (w e - a) * (w e - b) := by
    apply sum_nonneg
    intro e he
    rcases outside e he with low | high
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr low) (sub_nonpos.mpr (low.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (hab.trans high)) (sub_nonneg.mpr high)
  let m := centerMean w s
  have expand : ∑ e ∈ s, (w e - a) * (w e - b) =
      centerCost w s m - (s.card : ℝ) * (m - a) * (b - m) := by
    calc
      _ = ∑ e ∈ s, ((w e - m)^2 + (2 * m - a - b) * (w e - m) - (m - a) * (b - m)) := by
            apply sum_congr rfl
            intro e _
            ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, deviation_sum w s hs,
          mul_zero, add_zero, sum_const, nsmul_eq_mul, mul_assoc]
        rfl
  rw [expand] at positive
  exact sub_nonneg.mp positive

private theorem round_lower_half (r : ℕ) (hr : 0 < r) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    ∃ j : ℕ, j ≤ r ∧ (x - pointOnHalf r j)^2 ≤ (4 / (r : ℝ)^2) * (x * (1-x)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let u := Real.sqrt (2*x)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have husq : u^2 = 2*x := Real.sq_sqrt (by positivity)
  have hu1 : u ≤ 1 := by nlinarith
  let j := ⌊(r : ℝ) * u⌋₊
  have hj : j ≤ r := Nat.floor_le_of_le (by nlinarith)
  refine ⟨j, hj, ?_⟩
  let z : ℝ := (j : ℝ) / (r : ℝ)
  have hz0 : 0 ≤ z := by positivity
  have hzu : z ≤ u := (div_le_iff₀ hr').2 (by
    have := Nat.floor_le (show 0 ≤ (r : ℝ) * u by positivity)
    simpa [j, mul_comm] using this)
  have hround : u - z ≤ 1 / (r : ℝ) := by
    apply (le_div_iff₀ hr').2
    have h := (Nat.lt_floor_add_one ((r : ℝ)*u)).le
    have hz : z * (r : ℝ) = j := div_mul_cancel₀ _ hr'.ne'
    calc
      (u-z) * (r : ℝ) = (r : ℝ) * u - j := by rw [sub_mul,hz,mul_comm]
      _ ≤ 1 := by linarith [show (r : ℝ) * u ≤ (j : ℝ) + 1 from h]
  have sumBound : u + z ≤ 2*u := by linarith
  have p := mul_le_mul hround sumBound (by positivity : 0 ≤ u + z)
    (by positivity : 0 ≤ 1 / (r : ℝ))
  have lo : 0 ≤ x - z^2/2 := by
    have := mul_nonneg (sub_nonneg.mpr hzu) (add_nonneg hu0 hz0)
    nlinarith
  have hi : x - z^2/2 ≤ u / (r : ℝ) := by
    have related : 1 / (r : ℝ) * (2*u) = 2 * (u / (r : ℝ)) := by ring
    rw [related] at p
    nlinarith
  have reserve : 2*x ≤ 4 * (x*(1-x)) := by
    nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - 2*x by linarith)]
  change (x - z^2/2)^2 ≤ (4 / (r : ℝ)^2) * (x*(1-x))
  calc
    _ ≤ (u / (r : ℝ))^2 := pow_le_pow_left₀ lo hi 2
    _ = (2*x) / (r : ℝ)^2 := by rw [div_pow, husq]
    _ ≤ _ := by
      calc
        _ ≤ (4 * (x*(1-x))) / (r : ℝ)^2 :=
          div_le_div_of_nonneg_right reserve (by positivity)
        _ = _ := by ring

private theorem grid_close (r : ℕ) (hr : 0 < r) (a b m : ℝ) (ab : a < b)
    (am : a ≤ m) (mb : m ≤ b) :
    ∃ c ∈ gapGrid r a b, (c - m)^2 ≤ (4 / (r : ℝ)^2) * ((m-a)*(b-m)) := by
  classical
  have dpos : 0 < b-a := sub_pos.mpr ab
  let x := (m-a)/(b-a)
  have x0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr am) dpos.le
  have x1 : x ≤ 1 := (div_le_iff₀ dpos).2 (by linarith)
  have xm : (b-a)*x = m-a := mul_div_cancel₀ _ dpos.ne'
  have bx : (b-a)*(1-x) = b-m := by rw [mul_sub, mul_one, xm]; ring
  have lift (y : ℝ) (near : (x-y)^2 ≤ (4 / (r : ℝ)^2) * (x*(1-x))) :
      (a+(b-a)*y-m)^2 ≤ (4 / (r : ℝ)^2) * ((m-a)*(b-m)) := by
    have increased := mul_le_mul_of_nonneg_left near (sq_nonneg (b-a))
    calc
      _ = (b-a)^2 * (x-y)^2 := by
        have eq : a+(b-a)*y-m = -((b-a)*(x-y)) := by linarith [xm]
        rw [eq]
        ring
      _ ≤ _ := increased
      _ = _ := by
        rw [← xm, ← bx]
        ring
  by_cases hx : x ≤ 1/2
  · obtain ⟨j, hj, close⟩ := round_lower_half r hr x x0 hx
    refine ⟨gapPoint r j false a b, ?_, ?_⟩
    · exact mem_image.mpr ⟨(j, false), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩, rfl⟩
    · simpa only [gapPoint, Bool.false_eq_true, ↓reduceIte] using lift (pointOnHalf r j) close
  · obtain ⟨j, hj, close⟩ := round_lower_half r hr (1-x) (by linarith) (by linarith)
    refine ⟨gapPoint r j true a b, ?_, ?_⟩
    · exact mem_image.mpr ⟨(j, true), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩, rfl⟩
    · have symmetry : (x-(1-pointOnHalf r j))^2 = ((1-x)-pointOnHalf r j)^2 := by ring
      have complement : (1-x)*(1-(1-x)) = x*(1-x) := by ring
      rw [← symmetry, complement] at close
      simpa only [gapPoint, ↓reduceIte] using lift (1-pointOnHalf r j) close

private theorem mean_bounds {E : Type*} (w : E → ℝ) (s : Finset E) (hs : s.Nonempty)
    (a b : ℝ) (inside : ∀ e ∈ s, w e ∈ Set.Icc a b) :
    centerMean w s ∈ Set.Icc a b := by
  have k : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  change a ≤ centerMean w s ∧ centerMean w s ≤ b
  unfold centerMean
  constructor
  · apply (le_div_iff₀ k).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun e he => (inside e he).1)
  · apply (div_le_iff₀ k).2
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun e he => (inside e he).2)

private theorem touching_or_bracketed (W : Finset ℝ) (m : ℝ)
    (low : ∃ z ∈ W, z ≤ m) (high : ∃ z ∈ W, m ≤ z) :
    m ∈ W ∨ ∃ a b, Adjacent W a b ∧ a ≤ m ∧ m ≤ b := by
  classical
  by_cases hm : m ∈ W
  · exact Or.inl hm
  right
  let below := W.filter (fun z => z ≤ m)
  let above := W.filter (fun z => m ≤ z)
  have hasBelow : below.Nonempty := by
    obtain ⟨z, hz, le⟩ := low
    exact ⟨z, mem_filter.mpr ⟨hz, le⟩⟩
  have hasAbove : above.Nonempty := by
    obtain ⟨z, hz, le⟩ := high
    exact ⟨z, mem_filter.mpr ⟨hz, le⟩⟩
  let a := below.max' hasBelow
  let b := above.min' hasAbove
  obtain ⟨ha, am⟩ := mem_filter.mp (max'_mem below hasBelow)
  obtain ⟨hb, mb⟩ := mem_filter.mp (min'_mem above hasAbove)
  have ab : a < b := by
    apply lt_of_le_of_ne (am.trans mb)
    intro e
    rw [← e] at mb
    exact hm ((le_antisymm am mb) ▸ ha)
  refine ⟨a, b, ⟨ha, hb, ab, ?_⟩, am, mb⟩
  intro z hz
  rcases le_total z m with zm | mz
  · exact Or.inl (le_max' below z (mem_filter.mpr ⟨hz, zm⟩))
  · exact Or.inr (min'_le above z (mem_filter.mpr ⟨hz, mz⟩))

private theorem center_exists {E : Type*} (w : E → ℝ) (W : Finset ℝ)
    (s : Finset E) (hs : s.Nonempty) (inside : ∀ e ∈ s, w e ∈ W)
    (r : ℕ) (hr : 0 < r) :
    ∃ c ∈ centers r W, centerCost w s c ≤ (1 + 4/(r : ℝ)^2) * varianceSum w s := by
  classical
  have hW : W.Nonempty := by
    obtain ⟨e, he⟩ := hs
    exact ⟨w e, inside e he⟩
  let m := centerMean w s
  have inRange := mean_bounds w s hs (W.min' hW) (W.max' hW) (by
    intro e he
    exact ⟨min'_le W _ (inside e he), le_max' W _ (inside e he)⟩)
  have bracket := touching_or_bracketed W m
    ⟨W.min' hW, min'_mem _ _, inRange.1⟩ ⟨W.max' hW, max'_mem _ _, inRange.2⟩
  have positive : 0 ≤ 4/(r : ℝ)^2 := by positivity
  rcases bracket with center | ⟨a,b,adj,am,mb⟩
  · refine ⟨m, mem_union_left _ center, ?_⟩
    change varianceSum w s ≤ _
    have var : 0 ≤ varianceSum w s := sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [mul_nonneg positive var]
  · obtain ⟨c, hc, good⟩ := grid_close r hr a b m adj.2.2.1 am mb
    have pair : (a,b) ∈ adjacentPairs W :=
      mem_filter.mpr ⟨mem_product.mpr ⟨adj.1, adj.2.1⟩, adj⟩
    refine ⟨c, mem_union_right _ (mem_biUnion.mpr ⟨(a,b), pair, hc⟩), ?_⟩
    have variance := gap_variance w s hs a b (fun e he => adj.2.2.2 _ (inside e he)) adj.2.2.1.le
    rw [centerCost_eq _ _ hs]
    have comp : (s.card : ℝ)*(c-m)^2 ≤ (4/(r : ℝ)^2)*varianceSum w s := by
      calc
        _ ≤ (s.card : ℝ) * ((4/(r : ℝ)^2) * ((m-a)*(b-m))) :=
          mul_le_mul_of_nonneg_left good (by positivity)
        _ = (4/(r : ℝ)^2) * ((s.card : ℝ)*(m-a)*(b-m)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left variance positive
    linarith

private theorem adjacentPairs_card (W : Finset ℝ) : (adjacentPairs W).card ≤ W.card := by
  classical
  have injective : Set.InjOn Prod.fst (adjacentPairs W : Set (ℝ × ℝ)) := by
    intro x hx y hy same
    have hx' : Adjacent W x.1 x.2 := (mem_filter.mp hx).2
    have hy' : Adjacent W y.1 y.2 := (mem_filter.mp hy).2
    apply Prod.ext same
    rcases lt_trichotomy x.2 y.2 with xy | xy | yx
    · rcases hy'.2.2.2 x.2 hx'.2.1 with low | high
      · linarith [hx'.2.2.1]
      · linarith
    · exact xy
    · rcases hx'.2.2.2 y.2 hy'.2.1 with low | high
      · linarith [hy'.2.2.1]
      · linarith
  have inside : ((adjacentPairs W).image Prod.fst) ⊆ W := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2.1
  rw [← card_image_of_injOn injective]
  exact card_le_card inside

private theorem gapGrid_card (r : ℕ) (a b : ℝ) : (gapGrid r a b).card ≤ 2 * (r + 1) := by
  classical
  unfold gapGrid
  refine card_image_le.trans ?_
  simp [card_product, mul_comm]

private theorem centers_card (r : ℕ) (W : Finset ℝ) :
    (centers r W).card ≤ W.card * (2 * (r + 1) + 1) := by
  classical
  unfold centers
  refine (card_union_le _ _).trans ?_
  have bound : ((adjacentPairs W).biUnion (fun p => gapGrid r p.1 p.2)).card ≤
      W.card * (2 * (r + 1)) := by
    calc
      _ ≤ ∑ p ∈ adjacentPairs W, (gapGrid r p.1 p.2).card := card_biUnion_le
      _ ≤ ∑ _p ∈ adjacentPairs W, 2 * (r + 1) :=
        sum_le_sum (fun p _ => gapGrid_card r p.1 p.2)
      _ = (adjacentPairs W).card * (2 * (r + 1)) := by simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (adjacentPairs_card W)
  rw [Nat.mul_add, Nat.mul_one, add_comm (W.card * _)]
  exact Nat.add_le_add_left bound _

/-- Any ordinary minimum-weight oracle using the squared centered edge costs
can be called once per candidate center. Taking the best variance among the
returned solutions gives the claimed approximation. -/
private theorem oracle_approximation {E : Type*} (w : E → ℝ) (W : Finset ℝ)
    (F : Set (Finset E)) (nonempty : F.Nonempty)
    (support : ∀ s ∈ F, s.Nonempty ∧ ∀ e ∈ s, w e ∈ W)
    (r : ℕ) (hr : 0 < r) (solve : ℝ → Finset E)
    (solves : ∀ c ∈ centers r W, solve c ∈ F ∧
      ∀ s ∈ F, centerCost w (solve c) c ≤ centerCost w s c) :
    ∃ c ∈ centers r W, solve c ∈ F ∧
      ∀ s ∈ F, varianceSum w (solve c) ≤ (1 + 4/(r : ℝ)^2) * varianceSum w s := by
  classical
  have csNonempty : (centers r W).Nonempty := by
    obtain ⟨s, hs⟩ := nonempty
    obtain ⟨c, hc, _⟩ := center_exists w W s (support s hs).1 (support s hs).2 r hr
    exact ⟨c, hc⟩
  obtain ⟨c, hc, cBest⟩ := exists_min_image (centers r W) (fun j => varianceSum w (solve j)) csNonempty
  refine ⟨c, hc, (solves c hc).1, ?_⟩
  intro s hs
  obtain ⟨other, hother, good⟩ := center_exists w W s (support s hs).1 (support s hs).2 r hr
  have minCosts := (solves other hother).2 s hs
  have curr := (support (solve other) (solves other hother).1).1
  exact (cBest other hother).trans ((variance_le_center w _ curr other).trans (minCosts.trans good))

private theorem integerCenters_card (p B : ℕ) : (integerCenters p B).card ≤ p*B+1 := by
  classical
  exact card_image_le.trans_eq (card_range _)

private theorem mean_in_integerCenters {E : Type*} (w : E → ℕ) (S : Finset E) (p B : ℕ)
    (size : S.card = p) (bounded : ∀ e ∈ S, w e ≤ B) :
    centerMean (fun e => (w e : ℝ)) S ∈ integerCenters p B := by
  classical
  let total := ∑ e ∈ S, w e
  have htotal : total ≤ p*B := by
    calc
      total ≤ ∑ _e ∈ S, B := sum_le_sum bounded
      _ = _ := by simp [size, sum_const]
  refine mem_image.mpr ⟨total, mem_range.mpr (by omega), ?_⟩
  simp [total, centerMean, size, Nat.cast_sum]

/-- Integer edge weights give an exact algorithm using an ordinary
minimum-weight oracle at each of at most `p*B+1` candidate centers. -/
private theorem integer_oracle_exact {E : Type*} (w : E → ℕ) (p B : ℕ) (hp : 0 < p)
    (F : Set (Finset E)) (nonempty : F.Nonempty)
    (support : ∀ s ∈ F, s.card = p ∧ ∀ e ∈ s, w e ≤ B)
    (solve : ℝ → Finset E)
    (solves : ∀ c ∈ integerCenters p B, solve c ∈ F ∧ ∀ s ∈ F,
      centerCost (fun e => (w e : ℝ)) (solve c) c ≤ centerCost (fun e => (w e : ℝ)) s c) :
    ∃ c ∈ integerCenters p B, solve c ∈ F ∧
      ∀ s ∈ F, varianceSum (fun e => (w e : ℝ)) (solve c) ≤ varianceSum (fun e => (w e : ℝ)) s := by
  classical
  let values := fun e => (w e : ℝ)
  obtain ⟨s₀, hs₀⟩ := nonempty
  have c0 := mean_in_integerCenters w s₀ p B (support s₀ hs₀).1 (support s₀ hs₀).2
  obtain ⟨c, hc, cBest⟩ := exists_min_image (integerCenters p B)
    (fun j => varianceSum values (solve j)) ⟨centerMean values s₀, c0⟩
  refine ⟨c, hc, (solves c hc).1, ?_⟩
  intro s hs
  let m := centerMean values s
  have hm := mean_in_integerCenters w s p B (support s hs).1 (support s hs).2
  have existsEdge : (solve m).Nonempty := card_pos.mp ((support _ (solves m hm).1).1 ▸ hp)
  exact (cBest m hm).trans ((variance_le_center values (solve m) existsEdge m).trans ((solves m hm).2 s hs))

end

end VarianceMatchingProof

open VarianceMatchingProof in
theorem OMA.solution : type_of% @OMA.S_mo_472535.main :=
  ⟨centers_card, @oracle_approximation, integerCenters_card, @integer_oracle_exact⟩
