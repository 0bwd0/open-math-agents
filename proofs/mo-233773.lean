import OMAStatements.S_mo_233773
import Mathlib

open OMA.S_mo_233773

private noncomputable def bellmanOp {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) (v : S → ℝ) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * (M.reward s a + M.γ * ∑ s' : S, M.trans s a s' * v s')

private noncomputable def qVal {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) (s : S) (a : A) : ℝ :=
  M.reward s a + M.γ * ∑ s' : S, M.trans s a s' * valueFn M π s'

private lemma summable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [summable_zero]
  | @insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Summable (fun t => ∑ i ∈ s, f i t) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hfa.add hfs

private lemma tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' t, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∑' t, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Summable (fun t => ∑ i ∈ s, f i t) :=
      summable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hstep : (∑' t, ∑ i ∈ insert a s, f i t) =
        (∑' t, f a t) + ∑' t, ∑ i ∈ s, f i t := by
      simp_rw [Finset.sum_insert ha]
      exact hfa.tsum_add hfs
    rw [hstep, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma expectedRewardStep_bound {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (π : Policy S A) (t : ℕ) (s : S),
      |expectedRewardStep M π t s| ≤ R := by
  refine ⟨∑ s : S, ∑ a : A, |M.reward s a|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  · intro π t
    induction t with
    | zero =>
      intro s
      simp only [expectedRewardStep]
      calc |∑ a : A, π.prob s a * M.reward s a|
          ≤ ∑ a : A, |π.prob s a * M.reward s a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : A, π.prob s a * |M.reward s a| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (π.prob_nonneg s a)]
        _ ≤ ∑ a : A, π.prob s a * (∑ s₀ : S, ∑ a₀ : A, |M.reward s₀ a₀|) := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg s a)
            have h1 : |M.reward s a| ≤ ∑ a₀ : A, |M.reward s a₀| :=
              Finset.single_le_sum (fun a₀ _ => abs_nonneg (M.reward s a₀)) (Finset.mem_univ a)
            have h2 : ∑ a₀ : A, |M.reward s a₀| ≤ ∑ s₀ : S, ∑ a₀ : A, |M.reward s₀ a₀| :=
              Finset.single_le_sum
                (fun s₀ _ => Finset.sum_nonneg fun a₀ _ => abs_nonneg (M.reward s₀ a₀))
                (Finset.mem_univ s)
            linarith
        _ = (∑ a : A, π.prob s a) * (∑ s₀ : S, ∑ a₀ : A, |M.reward s₀ a₀|) := by
            rw [Finset.sum_mul]
        _ = ∑ s₀ : S, ∑ a₀ : A, |M.reward s₀ a₀| := by
            rw [π.prob_sum s, one_mul]
    | succ t ih =>
      intro s
      simp only [expectedRewardStep]
      set R := ∑ s₀ : S, ∑ a₀ : A, |M.reward s₀ a₀|
      calc |∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'|
          ≤ ∑ a : A, |π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : A, π.prob s a * |∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (π.prob_nonneg s a)]
        _ ≤ ∑ a : A, π.prob s a * R := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg s a)
            calc |∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'|
                ≤ ∑ s' : S, |M.trans s a s' * expectedRewardStep M π t s'| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s' : S, M.trans s a s' * |expectedRewardStep M π t s'| := by
                  refine Finset.sum_congr rfl fun s' _ => ?_
                  rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
              _ ≤ ∑ s' : S, M.trans s a s' * R :=
                  Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_left (ih s') (M.trans_nonneg s a s')
              _ = (∑ s' : S, M.trans s a s') * R := by rw [Finset.sum_mul]
              _ = R := by rw [M.trans_sum s a, one_mul]
        _ = (∑ a : A, π.prob s a) * R := by rw [Finset.sum_mul]
        _ = R := by rw [π.prob_sum s, one_mul]

private lemma summable_valueFn {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) (s : S) :
    Summable (fun t : ℕ => M.γ ^ t * expectedRewardStep M π t s) := by
  obtain ⟨R, _, hR⟩ := expectedRewardStep_bound M
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right R) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
  exact mul_le_mul_of_nonneg_left (hR π t s) (pow_nonneg M.γ_nonneg t)

private lemma valueFn_bellman {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) (s : S) :
    valueFn M π s = bellmanOp M π (valueFn M π) s := by
  unfold valueFn bellmanOp
  rw [(summable_valueFn M π s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, expectedRewardStep, pow_succ']
  have h1 :
      (∑' t : ℕ, M.γ * M.γ ^ t *
          ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s') =
      M.γ * ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' *
          ∑' t : ℕ, M.γ ^ t * expectedRewardStep M π t s' := by
    have hmul :
        (fun t : ℕ => M.γ * M.γ ^ t *
            ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s') =
        (fun t : ℕ => M.γ *
            ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' *
              (M.γ ^ t * expectedRewardStep M π t s')) := by
      ext t
      calc M.γ * M.γ ^ t *
            ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'
          = M.γ * (M.γ ^ t *
            ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s') := by
            ring
        _ = M.γ * ∑ a : A, M.γ ^ t *
            (π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s') := by
            rw [Finset.mul_sum]
        _ = M.γ * ∑ a : A, π.prob s a *
            ∑ s' : S, M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s') := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            calc M.γ ^ t * (π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s')
                = π.prob s a * (M.γ ^ t * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s') := by
                  ring
              _ = π.prob s a * ∑ s' : S, M.γ ^ t * (M.trans s a s' * expectedRewardStep M π t s') := by
                  rw [Finset.mul_sum]
              _ = π.prob s a * ∑ s' : S, M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s') := by
                  congr 1
                  refine Finset.sum_congr rfl fun s' _ => ?_
                  ring
    have hs_inner : ∀ a : A, ∀ s' : S,
        Summable (fun t : ℕ => M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s')) :=
      fun a s' => (summable_valueFn M π s').mul_left (M.trans s a s')
    have hs_mid : ∀ a : A,
        Summable (fun t : ℕ =>
          π.prob s a * ∑ s' : S, M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s')) :=
      fun a => (summable_finset_sum Finset.univ _ (fun s' _ => hs_inner a s')).mul_left (π.prob s a)
    have hs_outer :
        Summable (fun t : ℕ =>
          ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s')) :=
      summable_finset_sum Finset.univ _ (fun a _ => hs_mid a)
    rw [hmul, hs_outer.tsum_mul_left M.γ]
    congr 1
    rw [tsum_finset_sum Finset.univ
      (fun a t => π.prob s a * ∑ s' : S, M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s'))
      (fun a _ => hs_mid a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(summable_finset_sum Finset.univ _ (fun s' _ => hs_inner a s')).tsum_mul_left (π.prob s a)]
    congr 1
    rw [tsum_finset_sum Finset.univ
      (fun s' t => M.trans s a s' * (M.γ ^ t * expectedRewardStep M π t s'))
      (fun s' _ => hs_inner a s')]
    refine Finset.sum_congr rfl fun s' _ => ?_
    exact (summable_valueFn M π s').tsum_mul_left (M.trans s a s')
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma bellmanOp_mono {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) {u v : S → ℝ} (huv : ∀ s, u s ≤ v s) (s : S) :
    bellmanOp M π u s ≤ bellmanOp M π v s := by
  unfold bellmanOp
  refine Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg s a)
  refine add_le_add le_rfl ?_
  refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
  exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (huv s') (M.trans_nonneg s a s')

private lemma le_valueFn_of_le_bellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (M : DiscountedMDP S A) (π : Policy S A) {v : S → ℝ}
    (hv : ∀ s, v s ≤ bellmanOp M π v s) (s : S) :
    v s ≤ valueFn M π s := by
  obtain ⟨s₀, _, hs₀⟩ :=
    Finset.exists_max_image Finset.univ (fun x : S => v x - valueFn M π x) Finset.univ_nonempty
  set D := v s₀ - valueFn M π s₀
  have hD_le : D ≤ M.γ * D := by
    have h1 : v s₀ - valueFn M π s₀ ≤
        bellmanOp M π v s₀ - bellmanOp M π (valueFn M π) s₀ := by
      have hbell := valueFn_bellman M π s₀
      linarith [hv s₀]
    have h2 : bellmanOp M π v s₀ - bellmanOp M π (valueFn M π) s₀ =
        M.γ * ∑ a : A, π.prob s₀ a *
          ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s') := by
      unfold bellmanOp
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsub :
          (∑ s' : S, M.trans s₀ a s' * v s') -
          (∑ s' : S, M.trans s₀ a s' * valueFn M π s') =
          ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s') := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ => ?_
        ring
      calc π.prob s₀ a * (M.reward s₀ a + M.γ * ∑ s' : S, M.trans s₀ a s' * v s') -
            π.prob s₀ a * (M.reward s₀ a + M.γ * ∑ s' : S, M.trans s₀ a s' * valueFn M π s')
          = M.γ * (π.prob s₀ a * ((∑ s' : S, M.trans s₀ a s' * v s') -
              ∑ s' : S, M.trans s₀ a s' * valueFn M π s')) := by ring
        _ = M.γ * (π.prob s₀ a * ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s')) := by
            rw [hsub]
    have h3 :
        ∑ a : A, π.prob s₀ a * ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s') ≤ D := by
      calc ∑ a : A, π.prob s₀ a * ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s')
          ≤ ∑ a : A, π.prob s₀ a * ∑ s' : S, M.trans s₀ a s' * D := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg s₀ a)
            exact Finset.sum_le_sum fun s' _ =>
              mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s')) (M.trans_nonneg s₀ a s')
        _ = ∑ a : A, π.prob s₀ a * D := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul, M.trans_sum s₀ a, one_mul]
        _ = (∑ a : A, π.prob s₀ a) * D := by rw [Finset.sum_mul]
        _ = D := by rw [π.prob_sum s₀, one_mul]
    calc D ≤ bellmanOp M π v s₀ - bellmanOp M π (valueFn M π) s₀ := h1
      _ = M.γ * ∑ a : A, π.prob s₀ a *
            ∑ s' : S, M.trans s₀ a s' * (v s' - valueFn M π s') := h2
      _ ≤ M.γ * D := mul_le_mul_of_nonneg_left h3 M.γ_nonneg
  have hD_nonpos : D ≤ 0 := by nlinarith [M.γ_lt_one]
  linarith [hs₀ s (Finset.mem_univ s)]

private lemma valueFn_eq_of_bellmanOp_eq {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (M : DiscountedMDP S A) (π : Policy S A) {v : S → ℝ}
    (hv : ∀ s, bellmanOp M π v s = v s) :
    valueFn M π = v := by
  ext s
  obtain ⟨s₀, _, hs₀⟩ :=
    Finset.exists_max_image Finset.univ (fun x : S => |valueFn M π x - v x|) Finset.univ_nonempty
  set D := |valueFn M π s₀ - v s₀|
  have hD_le : D ≤ M.γ * D := by
    have hdiff : valueFn M π s₀ - v s₀ =
        M.γ * ∑ a : A, π.prob s₀ a *
          ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s') := by
      rw [valueFn_bellman M π s₀, ← hv s₀]
      unfold bellmanOp
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsub :
          (∑ s' : S, M.trans s₀ a s' * valueFn M π s') -
          (∑ s' : S, M.trans s₀ a s' * v s') =
          ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s') := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ => ?_
        ring
      calc π.prob s₀ a * (M.reward s₀ a + M.γ * ∑ s' : S, M.trans s₀ a s' * valueFn M π s') -
            π.prob s₀ a * (M.reward s₀ a + M.γ * ∑ s' : S, M.trans s₀ a s' * v s')
          = M.γ * (π.prob s₀ a * ((∑ s' : S, M.trans s₀ a s' * valueFn M π s') -
              ∑ s' : S, M.trans s₀ a s' * v s')) := by ring
        _ = M.γ * (π.prob s₀ a * ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')) := by
            rw [hsub]
    calc D = |M.γ * ∑ a : A, π.prob s₀ a *
                ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')| := by
            dsimp [D]
            rw [hdiff]
      _ = M.γ * |∑ a : A, π.prob s₀ a *
                ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')| := by
            rw [abs_mul, abs_of_nonneg M.γ_nonneg]
      _ ≤ M.γ * ∑ a : A, |π.prob s₀ a *
                ∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) M.γ_nonneg
      _ = M.γ * ∑ a : A, π.prob s₀ a *
                |∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')| := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (π.prob_nonneg s₀ a)]
      _ ≤ M.γ * ∑ a : A, π.prob s₀ a * D := by
            refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (π.prob_nonneg s₀ a)
            calc |∑ s' : S, M.trans s₀ a s' * (valueFn M π s' - v s')|
                ≤ ∑ s' : S, |M.trans s₀ a s' * (valueFn M π s' - v s')| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s' : S, M.trans s₀ a s' * |valueFn M π s' - v s'| := by
                  refine Finset.sum_congr rfl fun s' _ => ?_
                  rw [abs_mul, abs_of_nonneg (M.trans_nonneg s₀ a s')]
              _ ≤ ∑ s' : S, M.trans s₀ a s' * D :=
                  Finset.sum_le_sum fun s' _ =>
                    mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s')) (M.trans_nonneg s₀ a s')
              _ = (∑ s' : S, M.trans s₀ a s') * D := by rw [Finset.sum_mul]
              _ = D := by rw [M.trans_sum s₀ a, one_mul]
      _ = M.γ * ((∑ a : A, π.prob s₀ a) * D) := by rw [Finset.sum_mul]
      _ = M.γ * D := by rw [π.prob_sum s₀, one_mul]
  have hD_zero : D = 0 := by
    have hnonneg : 0 ≤ D := abs_nonneg _
    nlinarith [M.γ_lt_one]
  have hs_le : |valueFn M π s - v s| ≤ 0 := by
    simpa [hD_zero] using hs₀ s (Finset.mem_univ s)
  have hs_zero : valueFn M π s - v s = 0 := abs_eq_zero.mp (le_antisymm hs_le (abs_nonneg _))
  linarith

private lemma qVal_le_valueFn_of_isOptimal {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq A] (M : DiscountedMDP S A) (π : Policy S A) (hopt : IsOptimal M π)
    (s₀ : S) (a₀ : A) :
    qVal M π s₀ a₀ ≤ valueFn M π s₀ := by
  classical
  by_contra hlt
  push Not at hlt
  let π' : Policy S A :=
    { prob := fun s a => if s = s₀ then (if a = a₀ then 1 else 0) else π.prob s a
      prob_nonneg := fun s a => by
        split_ifs
        · norm_num
        · norm_num
        · exact π.prob_nonneg s a
      prob_sum := fun s => by
        by_cases hs : s = s₀
        · simp [hs]
        · simp [hs, π.prob_sum s] }
  have hbell_s₀ : bellmanOp M π' (valueFn M π) s₀ = qVal M π s₀ a₀ := by
    unfold bellmanOp qVal
    simp [π']
  have hbell_ne : ∀ s, s ≠ s₀ → bellmanOp M π' (valueFn M π) s = valueFn M π s := by
    intro s hs
    have heq : bellmanOp M π' (valueFn M π) s = bellmanOp M π (valueFn M π) s := by
      unfold bellmanOp
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [π', hs]
    rw [heq, ← valueFn_bellman M π s]
  have hle : ∀ s, valueFn M π s ≤ bellmanOp M π' (valueFn M π) s := by
    intro s
    by_cases hs : s = s₀
    · subst hs
      rw [hbell_s₀]
      exact le_of_lt hlt
    · rw [hbell_ne s hs]
  have hval_le : ∀ s, valueFn M π s ≤ valueFn M π' s :=
    le_valueFn_of_le_bellmanOp M π' hle
  have hstrict : valueFn M π s₀ < valueFn M π' s₀ := by
    calc valueFn M π s₀ < bellmanOp M π' (valueFn M π) s₀ := by rwa [hbell_s₀]
      _ ≤ bellmanOp M π' (valueFn M π') s₀ := bellmanOp_mono M π' hval_le s₀
      _ = valueFn M π' s₀ := (valueFn_bellman M π' s₀).symm
  linarith [hopt π' s₀]

private lemma qVal_eq_valueFn_of_pos {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq A] (M : DiscountedMDP S A) (π : Policy S A) (hopt : IsOptimal M π)
    (s : S) (a : A) (hpos : 0 < π.prob s a) :
    qVal M π s a = valueFn M π s := by
  have hsum_zero : ∑ a' : A, π.prob s a' * (valueFn M π s - qVal M π s a') = 0 := by
    have hbell : bellmanOp M π (valueFn M π) s = ∑ a' : A, π.prob s a' * qVal M π s a' := rfl
    calc ∑ a' : A, π.prob s a' * (valueFn M π s - qVal M π s a')
        = (∑ a' : A, π.prob s a' * valueFn M π s) - ∑ a' : A, π.prob s a' * qVal M π s a' := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a' _ => ?_
          ring
      _ = (∑ a' : A, π.prob s a') * valueFn M π s - bellmanOp M π (valueFn M π) s := by
          rw [Finset.sum_mul, hbell]
      _ = 1 * valueFn M π s - valueFn M π s := by
          rw [π.prob_sum s, ← valueFn_bellman M π s]
      _ = 0 := by ring
  have hterm_nonneg : ∀ a' ∈ (Finset.univ : Finset A),
      0 ≤ π.prob s a' * (valueFn M π s - qVal M π s a') := by
    intro a' _
    refine mul_nonneg (π.prob_nonneg s a') ?_
    linarith [qVal_le_valueFn_of_isOptimal M π hopt s a']
  have hterm_zero : π.prob s a * (valueFn M π s - qVal M π s a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero a (Finset.mem_univ a)
  rcases mul_eq_zero.mp hterm_zero with hzero | hdiff
  · linarith
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  intro S A _ _ _ _ _ M π hopt
  constructor
  · have hex : ∀ s : S, ∃ a : A, 0 < π.prob s a := by
      intro s
      by_contra h
      push Not at h
      have hle : ∑ a : A, π.prob s a ≤ 0 :=
        Finset.sum_nonpos fun a _ => h a
      linarith [π.prob_sum s]
    exact ⟨fun s => Classical.choose (hex s), fun s => Classical.choose_spec (hex s)⟩
  · intro d hd
    have hbell : ∀ s : S, bellmanOp M (Policy.det d) (valueFn M π) s = valueFn M π s := by
      intro s
      have hdet : bellmanOp M (Policy.det d) (valueFn M π) s = qVal M π s (d s) := by
        unfold bellmanOp qVal Policy.det
        simp
      rw [hdet]
      exact qVal_eq_valueFn_of_pos M π hopt s (d s) (hd s)
    have hval : valueFn M (Policy.det d) = valueFn M π :=
      valueFn_eq_of_bellmanOp_eq M (Policy.det d) hbell
    refine ⟨?_, hval⟩
    intro π' s
    rw [hval]
    exact hopt π' s
