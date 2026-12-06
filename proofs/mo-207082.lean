import OMAStatements.S_mo_207082

/-!
# Proof of MathOverflow 207082: Θ(N²) Scaling of Box Exit Time for Simple Random Walk on ℤ^d

We analyze the stopped transition operator
`Q h x := if inBox d N x then (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, h (x + step s) else h x`:
1. `Q^k (indBox d N) = surv d N k` for all `k`.
2. For `f x := ∑ i : Fin d, (x i : ℝ) ^ 2`, symmetry of `±e_i` gives the exact identity
   `Q f x = f x + indBox d N x` for all `x`. Summing over `k = 0, ..., n` telescopes to
   `∑ k ∈ Finset.range (n + 1), surv d N k 0 = (Q^[n + 1] f) 0`.
3. By induction, `(Q^[n] f) x ≤ d * (N + 1) ^ 2` for all `x ∈ inBox d (N + 1)`, proving both
   `Summable (fun n => surv d N n 0)` and `expectedExitTime d N ≤ d * (N + 1) ^ 2`.
4. Comparing `f` from below with `h x := (N + 1) ^ 2 * (1 - indBox d N x)` gives
   `(N + 1) ^ 2 * (1 - surv d N (n + 1) 0) ≤ ∑ k ∈ range (n + 1), surv d N k 0`.
   Since `surv d N (n + 1) 0 → 0` by summability, taking `n → ∞` yields
   `(N + 1) ^ 2 ≤ expectedExitTime d N`, establishing `expectedExitTime d N =Θ[atTop] (N^2)`.
-/

open Filter Asymptotics
open scoped Topology

namespace MO207082

private noncomputable def Q (d N : ℕ) (h : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if OMA.S_mo_207082.inBox d N x then
    (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, h (x + OMA.S_mo_207082.step s)
  else h x

private noncomputable def indBox (d N : ℕ) (x : Fin d → ℤ) : ℝ :=
  if OMA.S_mo_207082.inBox d N x then 1 else 0

private def quadPot (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (x i : ℝ) ^ 2

private lemma Q_nonneg {d N : ℕ} {h : (Fin d → ℤ) → ℝ} (hh : ∀ x, 0 ≤ h x) (x : Fin d → ℤ) :
    0 ≤ Q d N h x := by
  dsimp [Q]
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hh _)
  · exact hh x

private lemma Q_mono {d N : ℕ} {h₁ h₂ : (Fin d → ℤ) → ℝ} (hle : ∀ x, h₁ x ≤ h₂ x)
    (x : Fin d → ℤ) : Q d N h₁ x ≤ Q d N h₂ x := by
  dsimp [Q]
  split_ifs
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hle _) (by positivity)
  · exact hle x

private lemma Q_iter_mono {d N : ℕ} {h₁ h₂ : (Fin d → ℤ) → ℝ} (hle : ∀ x, h₁ x ≤ h₂ x)
    (k : ℕ) (x : Fin d → ℤ) : ((Q d N)^[k] h₁) x ≤ ((Q d N)^[k] h₂) x := by
  induction k generalizing x with
  | zero => exact hle x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Q_mono ih x

private lemma Q_add {d N : ℕ} (h₁ h₂ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    Q d N (fun y => h₁ y + h₂ y) x = Q d N h₁ x + Q d N h₂ x := by
  dsimp [Q]
  split_ifs
  · rw [Finset.sum_add_distrib, mul_add]
  · rfl

private lemma Q_sub {d N : ℕ} (h₁ h₂ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    Q d N (fun y => h₁ y - h₂ y) x = Q d N h₁ x - Q d N h₂ x := by
  dsimp [Q]
  split_ifs
  · rw [Finset.sum_sub_distrib, mul_sub]
  · rfl

private lemma Q_smul {d N : ℕ} (c : ℝ) (h : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    Q d N (fun y => c * h y) x = c * Q d N h x := by
  dsimp [Q]
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · rfl

private lemma Q_const {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (c : ℝ) (x : Fin d → ℤ) :
    Q d N (fun _ => c) x = c := by
  dsimp [Q]
  split_ifs
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hd0]
  · rfl

private lemma Q_iter_add {d N : ℕ} (h₁ h₂ : (Fin d → ℤ) → ℝ) (k : ℕ) (x : Fin d → ℤ) :
    ((Q d N)^[k] (fun y => h₁ y + h₂ y)) x = ((Q d N)^[k] h₁) x + ((Q d N)^[k] h₂) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (Q d N)^[k] (fun y => h₁ y + h₂ y) = fun y => ((Q d N)^[k] h₁) y + ((Q d N)^[k] h₂) y := by
      ext y; exact ih y
    rw [heq, Q_add]

private lemma Q_iter_sub {d N : ℕ} (h₁ h₂ : (Fin d → ℤ) → ℝ) (k : ℕ) (x : Fin d → ℤ) :
    ((Q d N)^[k] (fun y => h₁ y - h₂ y)) x = ((Q d N)^[k] h₁) x - ((Q d N)^[k] h₂) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (Q d N)^[k] (fun y => h₁ y - h₂ y) = fun y => ((Q d N)^[k] h₁) y - ((Q d N)^[k] h₂) y := by
      ext y; exact ih y
    rw [heq, Q_sub]

private lemma Q_iter_smul {d N : ℕ} (c : ℝ) (h : (Fin d → ℤ) → ℝ) (k : ℕ) (x : Fin d → ℤ) :
    ((Q d N)^[k] (fun y => c * h y)) x = c * ((Q d N)^[k] h) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (Q d N)^[k] (fun y => c * h y) = fun y => c * ((Q d N)^[k] h) y := by
      ext y; exact ih y
    rw [heq, Q_smul]

private lemma Q_iter_const {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (c : ℝ) (k : ℕ) (x : Fin d → ℤ) :
    ((Q d N)^[k] (fun _ => c)) x = c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have heq : (Q d N)^[k] (fun _ => c) = fun _ => c := by ext y; exact ih y
    rw [heq, Q_const hd]

private lemma surv_nonneg (d N n : ℕ) (x : Fin d → ℤ) : 0 ≤ OMA.S_mo_207082.surv d N n x := by
  induction n generalizing x with
  | zero =>
    dsimp [OMA.S_mo_207082.surv]
    split_ifs <;> norm_num
  | succ n ih =>
    dsimp [OMA.S_mo_207082.surv]
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ih _)
    · rfl

private lemma surv_zero_of_not_inBox (d N n : ℕ) {x : Fin d → ℤ}
    (hx : ¬ OMA.S_mo_207082.inBox d N x) : OMA.S_mo_207082.surv d N n x = 0 := by
  cases n with
  | zero => simp [OMA.S_mo_207082.surv, hx]
  | succ n => simp [OMA.S_mo_207082.surv, hx]

private lemma Q_iter_indBox_eq_surv (d N k : ℕ) (x : Fin d → ℤ) :
    ((Q d N)^[k] (indBox d N)) x = OMA.S_mo_207082.surv d N k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have heq : (Q d N)^[k] (indBox d N) = OMA.S_mo_207082.surv d N k := by ext y; exact ih y
    rw [heq]
    dsimp [Q, OMA.S_mo_207082.surv]
    split_ifs with hx
    · rfl
    · exact surv_zero_of_not_inBox d N k hx

private lemma quadPot_step_sum {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, quadPot d (x + OMA.S_mo_207082.step s) =
      quadPot d x + 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_sq : ∀ (i : Fin d) (b : Bool),
      quadPot d (x + OMA.S_mo_207082.step (i, b)) =
        quadPot d x + (if b then 2 * (x i : ℝ) else -2 * (x i : ℝ)) + 1 := by
    intro i b
    dsimp [quadPot, OMA.S_mo_207082.step]
    have hsum_eq : ∑ j : Fin d, ((x j + (Pi.single i (if b then (1 : ℤ) else -1) : Fin d → ℤ) j : ℤ) : ℝ) ^ 2 =
        ∑ j : Fin d, ((x j : ℝ) ^ 2 +
          (if j = i then (if b then 2 * (x i : ℝ) else -2 * (x i : ℝ)) + 1 else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        cases b <;> simp <;> ring
      · rw [Pi.single_eq_of_ne hj, if_neg hj, add_zero, add_zero]
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  rw [Fintype.sum_prod_type]
  have hpair : ∀ i : Fin d,
      ∑ b : Bool, quadPot d (x + OMA.S_mo_207082.step (i, b)) = 2 * quadPot d x + 2 := by
    intro i
    rw [Fintype.sum_bool, hstep_sq i true, hstep_sq i false]
    simp; ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]

private lemma Q_quadPot {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (x : Fin d → ℤ) :
    Q d N (quadPot d) x = quadPot d x + indBox d N x := by
  dsimp [Q, indBox]
  split_ifs
  · exact quadPot_step_sum hd x
  · ring

private lemma sum_surv_eq_Q_iter_quadPot {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), OMA.S_mo_207082.surv d N k 0 =
      ((Q d N)^[n + 1] (quadPot d)) 0 := by
  have hzero : quadPot d (0 : Fin d → ℤ) = 0 := by simp [quadPot]
  have hrec : ∀ k : ℕ, ((Q d N)^[k + 1] (quadPot d)) 0 =
      ((Q d N)^[k] (quadPot d)) 0 + OMA.S_mo_207082.surv d N k 0 := by
    intro k
    rw [Function.iterate_succ_apply]
    have heq : (Q d N (quadPot d)) = fun x => quadPot d x + indBox d N x := by
      ext x; exact Q_quadPot hd N x
    rw [heq, Q_iter_add, Q_iter_indBox_eq_surv]
  induction n with
  | zero =>
    rw [Finset.sum_range_one, zero_add, Function.iterate_one, Q_quadPot hd N 0, hzero, zero_add]
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hrec (n + 1)]

private lemma step_inBox_succ {d N : ℕ} {x : Fin d → ℤ}
    (hx : OMA.S_mo_207082.inBox d N x) (s : Fin d × Bool) :
    OMA.S_mo_207082.inBox d (N + 1) (x + OMA.S_mo_207082.step s) := by
  intro i
  have hxi : |x i| ≤ (N : ℤ) := hx i
  have hsi : |OMA.S_mo_207082.step s i| ≤ 1 := by
    dsimp [OMA.S_mo_207082.step]
    by_cases hi : i = s.1
    · subst hi; rw [Pi.single_eq_same]; cases s.2 <;> norm_num
    · rw [Pi.single_eq_of_ne hi]; norm_num
  have htri : |(x + OMA.S_mo_207082.step s) i| ≤ |x i| + |OMA.S_mo_207082.step s i| :=
    abs_add_le _ _
  push_cast
  linarith

private lemma quadPot_le_of_inBox_succ (d N : ℕ) {x : Fin d → ℤ}
    (hx : OMA.S_mo_207082.inBox d (N + 1) x) :
    quadPot d x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  have hle : ∀ i : Fin d, (x i : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := fun i => by
    have h1 : |(x i : ℝ)| ≤ (N : ℝ) + 1 := by
      have := hx i
      exact_mod_cast this
    rw [← sq_abs (x i : ℝ)]
    exact sq_le_sq' (by linarith [abs_nonneg (x i : ℝ)]) h1
  calc quadPot d x = ∑ i : Fin d, (x i : ℝ) ^ 2 := rfl
    _ ≤ ∑ _i : Fin d, ((N : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun i _ => hle i
    _ = (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by simp

private lemma Q_iter_quadPot_le {d : ℕ} (hd : 1 ≤ d) (N n : ℕ) {x : Fin d → ℤ}
    (hx : OMA.S_mo_207082.inBox d (N + 1) x) :
    ((Q d N)^[n] (quadPot d)) x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  induction n generalizing x with
  | zero => exact quadPot_le_of_inBox_succ d N hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp [Q]
    split_ifs with hxin
    · have hsum : ∑ s : Fin d × Bool, ((Q d N)^[n] (quadPot d)) (x + OMA.S_mo_207082.step s) ≤
          ∑ _s : Fin d × Bool, (d : ℝ) * ((N : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun s _ => ih (step_inBox_succ hxin s)
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, ((Q d N)^[n] (quadPot d)) (x + OMA.S_mo_207082.step s)
          ≤ (1 / (2 * d : ℝ)) * ∑ _s : Fin d × Bool, (d : ℝ) * ((N : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hd0]
    · exact ih hx

private lemma lower_barrier_le_quadPot (d N : ℕ) (x : Fin d → ℤ) :
    ((N : ℝ) + 1) ^ 2 * (1 - indBox d N x) ≤ quadPot d x := by
  by_cases hx : OMA.S_mo_207082.inBox d N x
  · simp only [indBox, if_pos hx, sub_self, mul_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (x i : ℝ)
  · simp only [indBox, if_neg hx, sub_zero, mul_one]
    dsimp [OMA.S_mo_207082.inBox] at hx
    push Not at hx
    rcases hx with ⟨i, hi⟩
    have hge : ((N : ℝ) + 1) ^ 2 ≤ (x i : ℝ) ^ 2 := by
      have h1 : (N : ℝ) + 1 ≤ |(x i : ℝ)| := by
        have : (N : ℤ) + 1 ≤ |x i| := by omega
        exact_mod_cast this
      rw [← sq_abs (x i : ℝ)]
      exact sq_le_sq' (by linarith) h1
    exact le_trans hge (Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i))

private lemma exit_time_bounds {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    Summable (fun n : ℕ => OMA.S_mo_207082.surv d N n 0) ∧
      ((N : ℝ) + 1) ^ 2 ≤ OMA.S_mo_207082.expectedExitTime d N ∧
        OMA.S_mo_207082.expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  have h0_in : OMA.S_mo_207082.inBox d (N + 1) 0 := fun i => by simp; omega
  have h_upper : ∀ n : ℕ, ∑ k ∈ Finset.range n, OMA.S_mo_207082.surv d N k 0 ≤
      (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
    intro n
    cases n with
    | zero => simp; positivity
    | succ n =>
      rw [sum_surv_eq_Q_iter_quadPot hd N n]
      exact Q_iter_quadPot_le hd N (n + 1) h0_in
  have hsum : Summable (fun n : ℕ => OMA.S_mo_207082.surv d N n 0) :=
    summable_of_sum_range_le (fun n => surv_nonneg d N n 0) h_upper
  have hE_le : OMA.S_mo_207082.expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 :=
    hsum.tsum_le_of_sum_range_le h_upper
  have h_lower_partial : ∀ n : ℕ,
      ((N : ℝ) + 1) ^ 2 * (1 - OMA.S_mo_207082.surv d N (n + 1) 0) ≤
        ∑ k ∈ Finset.range (n + 1), OMA.S_mo_207082.surv d N k 0 := by
    intro n
    rw [sum_surv_eq_Q_iter_quadPot hd N n]
    have hmon := Q_iter_mono (d := d) (N := N) (lower_barrier_le_quadPot d N) (n + 1) 0
    rw [Q_iter_smul, Q_iter_sub, Q_iter_const hd, Q_iter_indBox_eq_surv] at hmon
    exact hmon
  have hlim_sum : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), OMA.S_mo_207082.surv d N k 0)
      atTop (𝓝 (OMA.S_mo_207082.expectedExitTime d N)) :=
    (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hlim_surv : Tendsto (fun n : ℕ => OMA.S_mo_207082.surv d N (n + 1) 0) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hlim_lhs : Tendsto (fun n : ℕ => ((N : ℝ) + 1) ^ 2 * (1 - OMA.S_mo_207082.surv d N (n + 1) 0))
      atTop (𝓝 (((N : ℝ) + 1) ^ 2 * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_surv)
  have hE_ge : ((N : ℝ) + 1) ^ 2 ≤ OMA.S_mo_207082.expectedExitTime d N := by
    have := le_of_tendsto_of_tendsto' hlim_lhs hlim_sum h_lower_partial
    simpa using this
  exact ⟨hsum, hE_ge, hE_le⟩

end MO207082

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d hd
  refine ⟨fun N => (MO207082.exit_time_bounds hd N).1, ?_⟩
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (d : ℝ), eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
    have hE_nn : 0 ≤ OMA.S_mo_207082.expectedExitTime d N :=
      tsum_nonneg fun n => MO207082.surv_nonneg d N n 0
    have hE_le := (MO207082.exit_time_bounds hd N).2.2
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      linarith
    rw [Real.norm_of_nonneg hE_nn, Real.norm_of_nonneg (sq_nonneg _)]
    calc OMA.S_mo_207082.expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := hE_le
      _ ≤ (d : ℝ) * (2 * (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hN1) (Nat.cast_nonneg d)
      _ = 4 * (d : ℝ) * (N : ℝ) ^ 2 := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atTop.mpr ⟨0, fun N _ => ?_⟩⟩
    have hE_nn : 0 ≤ OMA.S_mo_207082.expectedExitTime d N :=
      tsum_nonneg fun n => MO207082.surv_nonneg d N n 0
    have hE_ge := (MO207082.exit_time_bounds hd N).2.1
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hE_nn, one_mul]
    calc (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      _ ≤ OMA.S_mo_207082.expectedExitTime d N := hE_ge
