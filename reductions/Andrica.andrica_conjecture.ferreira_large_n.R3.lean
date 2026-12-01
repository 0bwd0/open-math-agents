import FormalConjectures.Wikipedia.Andrica

/-!
# Andrica's inequality and empty intervals on the square-root scale

The unconditional results include an exact integer test for an individual gap
and density zero for the indices that fail this test. For the eventual theorem,
we isolate a sufficient bound on the number of empty intervals of length m.
The packing statement H2 is proved below. The estimate H1 remains open.
-/

open Filter
open scoped Topology BigOperators

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3

/-- On the square scale, fewer than m length-m intervals in this block are prime-free. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m

/-- A long empty interval packs at least m empty windows into the block. -/
def H2 : Prop :=
  ∀ m p q : ℕ, 1 ≤ m → m ^ 2 ≤ p → p < (m + 1) ^ 2 → p + 2 * m ≤ q →
    (∀ a : ℕ, p < a → a < q → ¬ a.Prime) →
    m ≤ ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card

/-- Beyond every index, some consecutive primes satisfy Andrica's inequality. -/
theorem frequently_sqrt_prime_gap_lt_one (N : ℕ) :
    ∃ n ≥ N, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  by_contra! h
  have growth (k : ℕ) : (k : ℝ) ≤ Real.sqrt ((k + N).nth Nat.Prime) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := h (k + N) (by omega)
      rw [Nat.succ_add, Nat.cast_succ]
      change _ ≤ Real.sqrt ((k + N + 1).nth Nat.Prime)
      linarith
  have major : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have small : Summable (fun k : ℕ ↦ 1 / (((k + (N + 1)).nth Nat.Prime : ℕ) : ℝ)) := by
    apply major.of_nonneg_of_le (fun _ ↦ by positivity)
    intro k
    have hg := growth (k + 1)
    rw [show k + 1 + N = k + (N + 1) by omega] at hg
    apply one_div_le_one_div_of_le (by positivity)
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt ((k + (N + 1)).nth Nat.Prime)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg 2
      _ = _ := Real.sq_sqrt (by positivity)
  have summ : Summable (fun k : ℕ ↦ 1 / (k.nth Nat.Prime : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k.nth Nat.Prime : ℝ)) (N + 1)).mp small
  have inj : Function.Injective (fun p : Nat.Primes ↦ Nat.count Nat.Prime p.val) := by
    intro p q eq
    apply Subtype.ext
    simpa [Nat.nth_count p.prop, Nat.nth_count q.prop] using congrArg (Nat.nth Nat.Prime) eq
  apply Nat.Primes.not_summable_one_div
  exact (summ.comp_injective inj).congr fun p ↦ by simp [Nat.nth_count p.prop]

/-- This strict integer test also handles the first pair of primes, 2 and 3. -/
theorem sqrt_gap_iff_sq_gap (p q : ℕ) (hpq : p < q) :
    Real.sqrt q - Real.sqrt p < 1 ↔ (q - p - 1) ^ 2 < 4 * p := by
  let g := q - p - 1
  have hsum : q = p + g + 1 := by dsimp [g]; omega
  have hsumR : (q : ℝ) = (p : ℝ) + (g : ℝ) + 1 := by exact_mod_cast hsum
  have hs := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  change _ ↔ g ^ 2 < 4 * p
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  have hg : (0 : ℝ) ≤ (g : ℝ) / 2 := by positivity
  constructor
  · intro h
    have hhalf : (g : ℝ) / 2 < Real.sqrt p := by nlinarith
    have hsq := (Real.lt_sqrt hg).1 hhalf
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by nlinarith
    exact_mod_cast hreal
  · intro h
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h
    have hhalf := (Real.lt_sqrt (y := (p : ℝ)) hg).2 (by nlinarith)
    nlinarith

/-- The original eventual target is equivalent to an eventual inequality in naturals. -/
theorem eventual_sqrt_gap_iff_sq_gap :
    (∀ᶠ n in Filter.atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1) ↔
      ∀ᶠ n in Filter.atTop, ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 <
        4 * n.nth Nat.Prime := by
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun n =>
    sqrt_gap_iff_sq_gap _ _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))

/-- Integer square roots give the boundary for half an even prime gap. -/
lemma halfGap_lt_iff_sqrt_cutoff (p k : ℕ) (hp : 0 < p) :
    k * (k - 1) < p ↔
      k ≤ p.sqrt ∨ (k = p.sqrt + 1 ∧ p.sqrt * (p.sqrt + 1) < p) := by
  let m := p.sqrt
  change k * (k - 1) < p ↔ k ≤ m ∨ (k = m + 1 ∧ m * (m + 1) < p)
  have lower : m * m ≤ p := Nat.sqrt_le p
  have upper : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  constructor
  · intro h
    by_cases hk : k ≤ m
    · exact Or.inl hk
    · have hkm : k ≤ m + 1 := by
        by_contra! hbig
        have ha : m + 1 ≤ k := by omega
        have hb : m + 1 ≤ k - 1 := by omega
        have hprod := Nat.mul_le_mul ha hb
        omega
      have heq : k = m + 1 := by omega
      refine Or.inr ⟨heq, ?_⟩
      simpa [heq, Nat.mul_comm] using h
  · rintro (hk | ⟨rfl, h⟩)
    · cases k with
      | zero => simpa using hp
      | succ k =>
        have hkm : k < m := by omega
        have hm : 0 < m := by omega
        have hprod := lt_of_le_of_lt (Nat.mul_le_mul_right k hk)
          (Nat.mul_lt_mul_of_pos_left hkm hm)
        simpa using lt_of_lt_of_le hprod lower
    · simpa [Nat.mul_comm] using h

lemma sqrt_gap_iff_halfGap_lt (p k : ℕ) (hp : 0 < p) :
    Real.sqrt ((p + 2 * k : ℕ) : ℝ) - Real.sqrt (p : ℝ) < 1 ↔ k * (k - 1) < p := by
  cases k with
  | zero => simp [hp]
  | succ n =>
    simp only [Nat.succ_sub_one]
    have hp0 : 0 ≤ (p : ℝ) := by positivity
    have hsq := Real.sq_sqrt hp0
    have hpos : 0 < Real.sqrt (p : ℝ) + 1 := by positivity
    rw [sub_lt_iff_lt_add', Real.sqrt_lt' hpos]
    push_cast
    calc
      _ ↔ (n : ℝ) + 1 / 2 < Real.sqrt p := by constructor <;> intro h <;> nlinarith only [h, hsq]
      _ ↔ ((n : ℝ) + 1 / 2) ^ 2 < p := Real.lt_sqrt (by positivity)
      _ ↔ (n + 1) * n < p := by
        constructor
        · intro h
          exact_mod_cast (show ((n : ℝ) + 1) * n < p by nlinarith only [h])
        · intro h
          have h' : ((n : ℝ) + 1) * n + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt h
          nlinarith only [h']

lemma sqrt_gap_iff_sqrt_cutoff (p k : ℕ) (hp : 0 < p) :
    Real.sqrt ((p + 2 * k : ℕ) : ℝ) - Real.sqrt (p : ℝ) < 1 ↔
      k ≤ p.sqrt ∨ (k = p.sqrt + 1 ∧ p.sqrt * (p.sqrt + 1) < p) :=
  (sqrt_gap_iff_halfGap_lt p k hp).trans (halfGap_lt_iff_sqrt_cutoff p k hp)

/-- Among the first n gaps between consecutive primes, the fraction with
square-root gap at least one tends to zero. -/
lemma andrica_exception_density_zero :
    Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun k ↦
        1 ≤ Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime))).card : ℝ) / n)
      atTop (𝓝 0) := by
  let exceptionCount (n : ℕ) : ℕ := ((Finset.range n).filter (fun k ↦
    1 ≤ Real.sqrt ((k + 1).nth Nat.Prime) - Real.sqrt (k.nth Nat.Prime))).card
  change Tendsto (fun n : ℕ ↦ (exceptionCount n : ℝ) / n) atTop (𝓝 0)
  -- Each exceptional gap consumes at least one unit of the total square-root increase.
  have exceptionCount_le (n : ℕ) :
      (exceptionCount n : ℝ) ≤ Real.sqrt (n.nth Nat.Prime) - Real.sqrt 2 := by
    induction n with
    | zero => simp [exceptionCount]
    | succ n ih =>
      have inc : Real.sqrt (n.nth Nat.Prime) ≤ Real.sqrt ((n + 1).nth Nat.Prime) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
      by_cases h : 1 ≤ Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime)
      · have hcount : exceptionCount (n+1) = exceptionCount n + 1 := by
          simp [exceptionCount, Finset.range_add_one, Finset.filter_insert, h]
        rw [hcount, Nat.cast_add, Nat.cast_one]
        linarith
      · have hcount : exceptionCount (n+1) = exceptionCount n := by
          simp [exceptionCount, Finset.range_add_one, Finset.filter_insert, h]
        rw [hcount]
        linarith
  -- Chebyshev gives a lower bound for the number of primes up to the last endpoint.
  have exceptionFraction_le {n : ℕ} (hn : 1 ≤ n) :
      (exceptionCount n : ℝ) / n ≤ (4 / Real.log 2) *
        (Real.log (n.nth Nat.Prime) / Real.sqrt (n.nth Nat.Prime)) := by
    let p : ℕ := n.nth Nat.Prime
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (show 2 ≤ p from (Nat.le_add_left 2 n).trans (Nat.add_two_le_nth_prime n))
    have hp : (0 : ℝ) < p := by linarith
    have hl := Real.log_pos (show (1 : ℝ) < p by linarith)
    have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hcount : Nat.primeCounting p = n+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
    have hpi := (Chebyshev.psi_ge p).trans (Chebyshev.psi_le_primeCounting_mul_log p)
    rw [hcount, Nat.cast_add, Nat.cast_one] at hpi
    have hpadd : Real.log ((p:ℝ) + 1) ≤ 2 * Real.log p := by
      calc
        _ ≤ Real.log ((p:ℝ) * p) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg ((p:ℝ)-1)])
        _ = _ := by rw [Real.log_mul hp.ne' hp.ne']; ring
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0:ℝ) < n := by linarith
    have hpbound : (p:ℝ) * Real.log 2 ≤ 4 * (n:ℝ) * Real.log p := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hl.le]
    have hs := Real.sqrt_pos.2 hp
    calc
      (exceptionCount n : ℝ) / n ≤ Real.sqrt p / n := by
        exact div_le_div_of_nonneg_right ((exceptionCount_le n).trans (sub_le_self _ (Real.sqrt_nonneg _))) hnpos.le
      _ ≤ (4 * Real.log p) / (Real.sqrt p * Real.log 2) := by
        rw [div_le_div_iff₀ hnpos (mul_pos hs hl2)]
        calc
          Real.sqrt p * (Real.sqrt p * Real.log 2) = (p:ℝ) * Real.log 2 := by
            rw [← mul_assoc, Real.mul_self_sqrt hp.le]
          _ ≤ _ := by linarith
      _ = _ := by ring
  have hp : Tendsto (fun n : ℕ ↦ (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  apply squeeze_zero' (Eventually.of_forall (fun n : ℕ ↦ by positivity))
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hn ↦ exceptionFraction_le hn)
  simpa using (hlim.comp hp).const_mul (4 / Real.log 2)

/-- All m starts from p through p + m - 1 give prime-free windows. -/
lemma packing_windows : H2 := by
  intro m p q hm hlo hhi hgap hno
  have hm2 : m ≤ m ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left m hm
  have sub : Finset.Ico p (p + m) ⊆ (Finset.Icc (m ^ 2) (4 * m ^ 2)).filter
      (fun x => (Finset.Ioc x (x + m)).filter Nat.Prime = ∅) := by
    intro x hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hlo hxlo, ?_⟩, ?_⟩
    · nlinarith
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hin, hprime⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ioc.mp hin
      exact hno a (by omega) (by omega) hprime
  simpa using Finset.card_le_card sub

/-- A fourth-moment estimate on the centered prime weights suffices for the
exception count at this scale. Each empty window contributes exactly m^4. -/
lemma empty_windows_lt_of_fourth_moment (m : ℕ) (hm : 0 < m)
    (h : (∑ x ∈ Finset.Icc (m ^ 2) (4 * m ^ 2),
      ((∑ p ∈ (Finset.Ioc x (x + m)).filter Nat.Prime, Real.log p) - (m : ℝ)) ^ 4) <
      (m : ℝ) ^ 5) :
    ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>
      (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card < m := by
  let block := Finset.Icc (m ^ 2) (4 * m ^ 2)
  let window (x : ℕ) := (Finset.Ioc x (x + m)).filter Nat.Prime
  let empty := block.filter (fun x => window x = ∅)
  let loss (x : ℕ) := ((∑ p ∈ window x, Real.log p) - (m : ℝ)) ^ 4
  have hterm (x : ℕ) (hx : x ∈ empty) : loss x = (m : ℝ) ^ 4 := by
    have he : window x = ∅ := (Finset.mem_filter.mp hx).2
    simp [loss, he]
    ring
  have bound : (empty.card : ℝ) * (m : ℝ) ^ 4 ≤ ∑ x ∈ block, loss x := calc
    _ = ∑ x ∈ empty, (m : ℝ) ^ 4 := by simp
    _ = ∑ x ∈ empty, loss x := Finset.sum_congr rfl fun x hx => (hterm x hx).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => by dsimp [loss]; positivity)
  have hlt : (empty.card : ℝ) * (m : ℝ) ^ 4 < (m : ℝ) * (m : ℝ) ^ 4 :=
    (bound.trans_lt h).trans_eq (by ring)
  have hp : 0 < (m : ℝ) ^ 4 := by positivity
  exact_mod_cast (mul_lt_mul_iff_left₀ hp).mp hlt

theorem main : H1 → H2 → type_of% @Andrica.andrica_conjecture.ferreira_large_n := by
  intro hcount hpack
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hcount
  filter_upwards [Filter.eventually_ge_atTop ((M + 1) ^ 2)] with n hn
  let p := n.nth Nat.Prime
  let q := (n + 1).nth Nat.Prime
  let m := p.sqrt
  have hnp : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hm : M + 1 ≤ m := Nat.le_sqrt'.2 (hn.trans hnp)
  have hlo : m ^ 2 ≤ p := Nat.sqrt_le' p
  have hhi : p < (m + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hempty (a : ℕ) (hpa : p < a) (haq : a < q) : ¬ a.Prime := by
    intro ha
    exact (not_le_of_gt hpa) (Nat.le_nth_of_lt_nth_succ haq ha)
  have hshort : q < p + 2 * m := by
    by_contra! hlong
    exact (not_le_of_gt (hM m (by omega))) (hpack m p q (by omega) hlo hhi hlong hempty)
  change Real.sqrt q - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add', Real.sqrt_lt' (by positivity)]
  have hqs : (q : ℝ) < p + 2 * (m : ℝ) := by exact_mod_cast hshort
  have hms : (m : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast hlo)
  nlinarith only [hqs, hms, Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- The window-count estimate alone suffices for eventual Andrica. -/
lemma eventual_andrica_of_window_count (h : H1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 :=
  main h packing_windows

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3
