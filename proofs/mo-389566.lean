import OMAStatements.S_mo_389566
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Split the demand interval at the start of the ready run that crosses the early-period cutoff, or at the first later start. The part before that start is paid for by initial stock and earlier readiness. The start-up coefficient accounts for the remaining demand. -/

open OMA.S_mo_389566
open scoped BigOperators

namespace LotCut

theorem demand_span (d : ℕ → Bool) (a b : ℕ) :
    demand d a b ≤ b - a := by
  unfold demand
  calc
    _ ≤ ∑ _ ∈ Finset.Ico a b, (1 : ℕ) := by
      apply Finset.sum_le_sum
      simp only [unitDemand]
      intro u _
      split <;> omega
    _ = _ := by simp

theorem demand_split (d : ℕ → Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    demand d a b + demand d b c = demand d a c :=
  Finset.sum_Ico_consecutive (unitDemand d) hab hbc

theorem stock_equation {l a b : ℕ} {d : ℕ → Bool} {x s y z : ℕ → ℝ}
    (hf : ItemFeasible l d x s y z) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ l + 1) :
    s (a - 1) + (∑ u ∈ Finset.Ico a b, x u) =
      (demand d a b : ℝ) + s (b - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [demand]
  | succ b hab ih =>
      have hf' := (hf.2 b (by omega) (by omega)).1
      have ih' := ih (by omega)
      simp only [demand, Finset.sum_Ico_succ_top hab, Nat.cast_add] at *
      have hnext : b + 1 - 1 = b := by omega
      rw [hnext]
      linarith

theorem prefix_capacity {l a b : ℕ} {d : ℕ → Bool} {x s y z : ℕ → ℝ}
    (hf : ItemFeasible l d x s y z) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ l + 1) :
    (demand d a b : ℝ) ≤ s (a - 1) + ∑ u ∈ Finset.Ico a b, y u := by
  have hflow := stock_equation hf ha hab hb
  have hn := hf.1 (b - 1) (by omega)
  have hcap : (∑ u ∈ Finset.Ico a b, x u) ≤ ∑ u ∈ Finset.Ico a b, y u := by
    apply Finset.sum_le_sum
    intro u hu
    have hh := Finset.mem_Ico.mp hu
    exact (hf.2 u (by omega) (by omega)).2.1
  linarith

theorem ready_value {l u : ℕ} {d : ℕ → Bool} {x s y z : ℕ → ℝ}
    (hf : ItemFeasible l d x s y z) (hu : 1 ≤ u) (hul : u ≤ l) :
    y u = 0 ∨ y u = 1 := (hf.2 u hu hul).2.2.1

theorem start_ge_one {l u : ℕ} {d : ℕ → Bool} {x s y z : ℕ → ℝ}
    (hf : ItemFeasible l d x s y z) (hu : 1 ≤ u) (hul : u ≤ l)
    (h : y u = 1) (hprev : y (u - 1) = 0) : 1 ≤ z u := by
  simpa [h, hprev] using (hf.2 u hu hul).2.2.2.2

theorem sum_ready_const (y : ℕ → ℝ) {a b : ℕ} {c : ℝ}
    (h : ∀ u ∈ Finset.Ico a b, y u = c) :
    (∑ u ∈ Finset.Ico a b, y u) = ((b - a : ℕ) : ℝ) * c := by
  calc
    _ = ∑ _ ∈ Finset.Ico a b, c := Finset.sum_congr rfl h
    _ = _ := by simp [nsmul_eq_mul]

theorem earlier_ready_run (y : ℕ → ℝ) {t k : ℕ} (htk : t < k)
    (hk : y (k - 1) = 1) :
    ∃ a, t ≤ a ∧ a < k ∧ (∀ u ∈ Finset.Ico a k, y u = 1) ∧
      (t < a → y (a - 1) ≠ 1) := by
  classical
  let starts := (Finset.Ico t k).filter (fun a => ∀ u ∈ Finset.Ico a k, y u = 1)
  have hStarts : starts.Nonempty := by
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    intro u hu
    have hU := Finset.mem_Ico.mp hu
    have he : u = k - 1 := by omega
    simpa [he] using hk
  let a := starts.min' hStarts
  have ham := Finset.mem_filter.mp (Finset.min'_mem starts hStarts)
  have ha := Finset.mem_Ico.mp ham.1
  refine ⟨a, ha.1, ha.2, ham.2, ?_⟩
  intro hta hprev
  have hm : a - 1 ∈ starts := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro u hu
    have hU := Finset.mem_Ico.mp hu
    by_cases he : u = a - 1
    · simpa [he] using hprev
    · exact ham.2 u (Finset.mem_Ico.mpr ⟨by omega, hU.2⟩)
  have hmin : a ≤ a - 1 := Finset.min'_le starts (a - 1) hm
  omega

theorem first_later_ready (y : ℕ → ℝ) {k l : ℕ}
    (hs : ∃ u ∈ Finset.Ico k (l + 1), y u = 1) :
    ∃ a, k ≤ a ∧ a ≤ l ∧ y a = 1 ∧ (∀ u ∈ Finset.Ico k a, y u ≠ 1) := by
  classical
  let candidates := (Finset.Ico k (l + 1)).filter (fun u => y u = 1)
  have hCandidates : candidates.Nonempty := by
    obtain ⟨u, hu, hy⟩ := hs
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hy⟩⟩
  let a := candidates.min' hCandidates
  have ham := Finset.mem_filter.mp (Finset.min'_mem candidates hCandidates)
  have ha := Finset.mem_Ico.mp ham.1
  refine ⟨a, ha.1, by omega, ham.2, ?_⟩
  intro u hu hy
  have hU := Finset.mem_Ico.mp hu
  have hum : u ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hU.1, by omega⟩, hy⟩
  have hmin : a ≤ u := Finset.min'_le candidates u hum
  omega

theorem valid_cut (t l : ℕ) (d : ℕ → Bool) (x s y z : ℕ → ℝ)
    (ht : 1 ≤ t) (htl : t ≤ l) (hd : d t = true) (hf : ItemFeasible l d x s y z) :
    (demand d t (l + 1) : ℝ) ≤ cut d s y z t l := by
  classical
  let p := demand d t (l + 1)
  let k := t + p
  let coefficient (u : ℕ) : ℝ := (demand d u (l+1) : ℝ) - ((k - u : ℕ) : ℝ)
  let starts : ℝ := ∑ u ∈ Finset.Ico (t + 1) (l + 1), coefficient u * z u
  have hp : 0 < p := by
    have htmem : t ∈ Finset.Ico t (l+1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hh := Finset.single_le_sum (f := unitDemand d) (fun i _ => Nat.zero_le _) htmem
    have hval : unitDemand d t = 1 := by simp [unitDemand, hd]
    rw [hval] at hh
    exact hh
  have hk : k ≤ l + 1 := by
    have hh := demand_span d t (l+1)
    dsimp [k, p]
    omega
  have htk : t < k := by dsimp [k]; omega
  have hs0 := hf.1 (t-1) (by omega)
  have hCoefficient {u : ℕ} (htu : t ≤ u) (hu : u ≤ l+1) : 0 ≤ coefficient u := by
    have hSplit := demand_split d htu hu
    have hSpan := demand_span d t u
    have hN : k - u ≤ demand d u (l+1) := by
      dsimp [k, p]
      omega
    exact sub_nonneg.mpr (by exact_mod_cast hN)
  have hNonneg {u : ℕ} (hu : u ∈ Finset.Ico (t+1) (l+1)) :
      0 ≤ coefficient u * z u := by
    have hm := Finset.mem_Ico.mp hu
    exact mul_nonneg (hCoefficient (by omega) (by omega))
      ((hf.2 u (by omega) (by omega)).2.2.2.1)
  have hStarts : 0 ≤ starts := Finset.sum_nonneg (fun _ hu => hNonneg hu)
  have hStartOne {u : ℕ} (htu : t < u) (hul : u ≤ l) (hz : 1 ≤ z u) :
      coefficient u ≤ starts := by
    have hmem : u ∈ Finset.Ico (t+1) (l+1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hle := Finset.single_le_sum (f := fun i => coefficient i*z i)
      (fun _ hi => hNonneg hi) hmem
    have ha := mul_le_mul_of_nonneg_left hz (hCoefficient (u := u) (by omega) (by omega))
    simpa using ha.trans hle
  have hDemand {a : ℕ} (hta : t ≤ a) (hal : a ≤ l+1) :
      (p : ℝ) = (demand d t a : ℝ) + (demand d a (l+1) : ℝ) := by
    exact_mod_cast (demand_split d hta hal).symm
  have hPrefix {a : ℕ} (hta : t ≤ a) (hal : a ≤ l+1) :
      (demand d t a : ℝ) ≤ s (t-1) + ∑ u ∈ Finset.Ico t a, y u :=
    prefix_capacity hf ht hta hal
  change (p : ℝ) ≤ s (t - 1) + (∑ u ∈ Finset.Ico t k, y u) + starts
  rcases ready_value hf (u := k-1) (by omega) (by omega) with hLastZero | hLastOne
  · by_cases hLater : ∃ u ∈ Finset.Ico k (l+1), y u = 1
    · obtain ⟨a, hka, hal, hya, hnone⟩ := first_later_ready y hLater
      have hZero (u : ℕ) (hu : u ∈ Finset.Ico k a) : y u = 0 := by
        have hU := Finset.mem_Ico.mp hu
        exact (ready_value hf (by omega) (by omega)).resolve_right (hnone u hu)
      have hPrev : y (a - 1) = 0 := by
        by_cases hak : a = k
        · simpa [hak] using hLastZero
        · exact hZero _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hZ := hStartOne (u := a) (by omega) hal
        (start_ge_one hf (by omega) hal hya hPrev)
      have hC : coefficient a = (demand d a (l+1) : ℝ) := by
        simp [coefficient, Nat.sub_eq_zero_of_le hka]
      rw [hC] at hZ
      have hReady := Finset.sum_Ico_consecutive y (show t ≤ k by omega) hka
      rw [sum_ready_const y hZero, mul_zero, add_zero] at hReady
      have hPre := hPrefix (a := a) (by omega) (by omega)
      rw [← hReady] at hPre
      linarith only [hDemand (a := a) (by omega) (by omega), hPre, hZ]
    · have hZero (u : ℕ) (hu : u ∈ Finset.Ico k (l+1)) : y u = 0 := by
        have hU := Finset.mem_Ico.mp hu
        exact (ready_value hf (by omega) (by omega)).resolve_right
          (fun he => hLater ⟨u, hu, he⟩)
      have hReady := Finset.sum_Ico_consecutive y (show t ≤ k by omega) hk
      rw [sum_ready_const y hZero, mul_zero, add_zero] at hReady
      have hPre := hPrefix (a := l+1) (by omega) le_rfl
      rw [← hReady] at hPre
      exact hPre.trans (le_add_of_nonneg_right hStarts)
  · obtain ⟨a, hta, hak, hall, hno⟩ := earlier_ready_run y htk hLastOne
    have hOnes := sum_ready_const y hall
    rw [mul_one] at hOnes
    by_cases he : a = t
    · subst a
      have hkp : k - t = p := by dsimp [k]; omega
      rw [hOnes, hkp]
      linarith only [hs0, hStarts]
    · have hPrev : y (a - 1) = 0 :=
        (ready_value hf (by omega) (by omega)).resolve_right (hno (by omega))
      have hya := hall a (Finset.mem_Ico.mpr ⟨le_rfl, hak⟩)
      have hZ := hStartOne (u := a) (by omega) (by omega)
        (start_ge_one hf (by omega) (by omega) hya hPrev)
      have hReady := Finset.sum_Ico_consecutive y hta (le_of_lt hak)
      rw [hOnes] at hReady
      rw [← hReady]
      have hPre := hPrefix (a := a) hta (by omega)
      dsimp [coefficient] at hZ
      linarith only [hDemand (a := a) hta (by omega), hPre, hZ]

end LotCut

open OMA.S_mo_389566
open scoped BigOperators

namespace LotCut

noncomputable def fractionalData : Data 2 where
  demands i u := decide (i = 0 ∧ (u = 2 ∨ u = 4))
  production i _ := if i = 0 then 1 / 2 else 0
  stock i u := if i = 0 ∧ (u = 1 ∨ u = 3) then 1 / 2 else 0
  ready _ _ := 1 / 2
  startup _ _ := 0
  shutdown _ _ := 0
  switch i j _ := if i = j then 1 / 2 else 0

theorem fractional_feasible : RelaxedFeasible 4 fractionalData := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [fractionalData]
  · intro u _
    constructor
    · norm_num [Fin.sum_univ_two, fractionalData]
    · intro i
      norm_num [fractionalData]
      split <;> norm_num
  · intro u hu hu₄ i
    interval_cases u <;> fin_cases i <;>
      norm_num [fractionalData, unitDemand, Fin.sum_univ_two]

theorem fractional_cuts :
    cut (fractionalData.demands 0) (fractionalData.stock 0)
      (fractionalData.ready 0) (fractionalData.startup 0) 2 4 <
      (demand (fractionalData.demands 0) 2 5 : ℝ) := by
  have hd : demand (fractionalData.demands 0) 2 5 = 2 := by decide
  unfold cut
  rw [hd]
  norm_num [fractionalData, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

end LotCut

theorem OMA.solution : type_of% @OMA.S_mo_389566.main := by
  refine ⟨LotCut.valid_cut, LotCut.fractionalData, LotCut.fractional_feasible, ?_, LotCut.fractional_cuts⟩
  decide
