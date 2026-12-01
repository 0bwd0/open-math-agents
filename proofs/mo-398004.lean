import OMAStatements.S_mo_398004
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChipGame

open OMA.S_mo_398004

theorem resetWeights_zero (goal pot : ℕ) (h : ¬ (2 ≤ pot ∧ pot < goal)) :
    resetWeights goal pot = (0, 0) := by rw [resetWeights, if_neg h]

theorem resetWeights_step (goal pot : ℕ) (h : 2 ≤ pot ∧ pot < goal) :
    resetWeights goal pot =
      ((1 + (resetWeights goal (2 * pot - 1)).2) / 2,
        (resetWeights goal (2 * pot - 1)).1 / 2) := by
  rw [resetWeights, if_pos h]

theorem resetWeights_bounds (goal pot : ℕ) :
    let r := resetWeights goal pot
    0 ≤ r.1 ∧ r.1 ≤ 2 / 3 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1 / 3 := by
  induction hm : goal - pot using Nat.strong_induction_on generalizing pot with
  | h m ih =>
    dsimp
    by_cases h : 2 ≤ pot ∧ pot < goal
    · have hnext : goal - (2 * pot - 1) < m := by omega
      have ht := ih (goal - (2 * pot - 1)) hnext (2 * pot - 1) rfl
      dsimp at ht
      rw [resetWeights_step goal pot h]
      rcases ht with ⟨h1, h2, h3, h4⟩
      exact ⟨by dsimp; linarith, by dsimp; linarith,
        by dsimp; linarith, by dsimp; linarith⟩
    · rw [resetWeights_zero goal pot h]
      norm_num

/-- The longer a run of heads can continue, the larger each parity weight. -/
theorem resetWeights_antitone (goal lo hi : ℕ) (hlo : 2 ≤ lo) (hle : lo ≤ hi) :
    (resetWeights goal hi).1 ≤ (resetWeights goal lo).1 ∧
    (resetWeights goal hi).2 ≤ (resetWeights goal lo).2 := by
  induction hm : goal - lo using Nat.strong_induction_on generalizing lo hi with
  | h m ih =>
    by_cases hh : hi < goal
    · have hl : lo < goal := lt_of_le_of_lt hle hh
      have hh2 : 2 ≤ hi := hlo.trans hle
      have hstep : goal - (2 * lo - 1) < m := by omega
      have hnext := ih _ hstep (2 * lo - 1) (2 * hi - 1) (by omega) (by omega) rfl
      rw [resetWeights_step goal lo ⟨hlo, hl⟩, resetWeights_step goal hi ⟨hh2, hh⟩]
      exact ⟨by dsimp; linarith [hnext.2], by dsimp; linarith [hnext.1]⟩
    · rw [resetWeights_zero goal hi (fun h => hh h.2)]
      exact ⟨(resetWeights_bounds goal lo).1, (resetWeights_bounds goal lo).2.2.1⟩

theorem unitLoss_properties (goal : ℕ) :
    let r := resetWeights goal 2
    let l := unitLoss goal
    1 / 2 ≤ l.1 ∧ l.1 ≤ 1 ∧ 0 ≤ l.2 ∧
    l.1 = (1 + r.1 * l.1 + r.2 * l.2) / 2 ∧
    l.2 = (r.1 * l.2 + r.2 * l.1) / 2 := by
  let a := (resetWeights goal 2).1
  let b := (resetWeights goal 2).2
  have ⟨ha, ha', hb, hb'⟩ := resetWeights_bounds goal 2
  change 0 ≤ a at ha
  change a ≤ 2 / 3 at ha'
  change 0 ≤ b at hb
  change b ≤ 1 / 3 at hb'
  let x := 2 - a
  let d := x ^ 2 - b ^ 2
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hxb : 1 ≤ x - b := by dsimp [x]; linarith
  have hxp : 0 ≤ x + b := by linarith
  have hd : x ≤ d := by
    calc
      x ≤ x + b := by linarith
      _ ≤ (x - b) * (x + b) := by nlinarith [mul_nonneg (show 0 ≤ x - b - 1 by linarith) hxp]
      _ = d := by dsimp [d]; ring
  have hdpos : 0 < d := by linarith
  have hdx : d ≤ 2 * x := by
    have hxx : x ≤ 2 := by dsimp [x]; linarith
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 2 - x by linarith), sq_nonneg b]
  change 1 / 2 ≤ x / d ∧ x / d ≤ 1 ∧ 0 ≤ b / d ∧
    x / d = (1 + a * (x / d) + b * (b / d)) / 2 ∧
    b / d = (a * (b / d) + b * (x / d)) / 2
  refine ⟨(le_div_iff₀ hdpos).2 (by linarith), (div_le_iff₀ hdpos).2 (by linarith),
    div_nonneg hb hdpos.le, ?_, ?_⟩
  · field_simp [hdpos.ne']
    dsimp [d, x]
    ring
  · field_simp [hdpos.ne']
    dsimp [d, x]
    ring

theorem unitLoss_other_le (goal : ℕ) : (unitLoss goal).2 ≤ 1 / 4 := by
  have ⟨_, hl, hr, _, ht⟩ := unitLoss_properties goal
  have ⟨_, ha, _, hb⟩ := resetWeights_bounds goal 2
  have h1 := mul_le_mul_of_nonneg_right ha hr
  have h2 := mul_le_mul_of_nonneg_right hb
    ((unitLoss_properties goal).1.trans' (by norm_num : (0 : ℝ) ≤ 1 / 2))
  linarith

theorem toMoveLoss_bound (goal x : ℕ) (hx : 2 ≤ x) :
    toMoveLoss goal x ≤ 1 / 2 := by
  have ⟨ha0, ha, hb0, hb⟩ := resetWeights_bounds goal x
  have ⟨hl0, hl, hr, _, _⟩ := unitLoss_properties goal
  have h1 : (resetWeights goal x).1 * (unitLoss goal).2 ≤ (2/3 : ℝ) * (1/4) :=
    mul_le_mul ha (unitLoss_other_le goal) hr (by norm_num)
  have h2 : (resetWeights goal x).2 * (unitLoss goal).1 ≤ (1/3 : ℝ) * 1 :=
    mul_le_mul hb hl (by linarith) (by norm_num)
  have hx1 : x ≠ 1 := by omega
  simp only [toMoveLoss, if_neg hx1]
  linarith

theorem otherLoss_nonneg (goal x : ℕ) : 0 ≤ otherLoss goal x := by
  by_cases h0 : x = 0
  · simp [otherLoss, h0]
  by_cases h1 : x = 1
  · simpa [otherLoss, h0, h1] using (unitLoss_properties goal).2.2.1
  have ⟨ha, _, hb, _⟩ := resetWeights_bounds goal x
  have ⟨hl0, _, hr0, _, _⟩ := unitLoss_properties goal
  simp only [otherLoss, if_neg h0, if_neg h1]
  exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb hr0)

theorem otherLoss_unit_le (goal x : ℕ) (hx : 2 ≤ x) (hg : x < goal) :
    otherLoss goal 1 ≤ otherLoss goal x := by
  have hl := (unitLoss_properties goal).1
  have hr := (unitLoss_properties goal).2.2.1
  have hweights := resetWeights_bounds goal (2 * x - 1)
  have hfirst : 1 / 2 ≤ (resetWeights goal x).1 := by
    rw [resetWeights_step _ _ ⟨hx, hg⟩]
    dsimp
    linarith [hweights.2.2.1]
  have hterm : (1 / 2 : ℝ) * (1 / 2) ≤ (resetWeights goal x).1 * (unitLoss goal).1 :=
    mul_le_mul hfirst hl (by norm_num) (by linarith)
  have hrest := mul_nonneg (resetWeights_bounds goal x).2.2.1 hr
  simp only [otherLoss, if_neg (by omega : x ≠ 0), if_neg (by omega : x ≠ 1),
    Nat.one_ne_zero, if_false, if_true]
  linarith [unitLoss_other_le goal]

theorem otherLoss_antitone_from_two (goal lo hi : ℕ) (hlo : 2 ≤ lo) (hle : lo ≤ hi) :
    otherLoss goal hi ≤ otherLoss goal lo := by
  have h := resetWeights_antitone goal lo hi hlo hle
  have ⟨hl, _, hr, _, _⟩ := unitLoss_properties goal
  simp only [otherLoss, if_neg (by omega : hi ≠ 0), if_neg (by omega : hi ≠ 1),
    if_neg (by omega : lo ≠ 0), if_neg (by omega : lo ≠ 1)]
  exact add_le_add (mul_le_mul_of_nonneg_right h.1 (by linarith))
    (mul_le_mul_of_nonneg_right h.2 hr)

theorem loss_recur (goal x : ℕ) (hx : 1 ≤ x) (hg : x < goal) :
    let b := allButOne x
    toMoveLoss goal x =
      (otherLoss goal (x - b) + otherLoss goal (x + b)) / 2 ∧
    otherLoss goal x =
      (toMoveLoss goal (x - b) + toMoveLoss goal (x + b)) / 2 := by
  by_cases h : x = 1
  · subst x
    have ⟨_, _, _, h1, h2⟩ := unitLoss_properties goal
    have hzero := resetWeights_zero goal 0 (by omega)
    simp [allButOne, toMoveLoss, otherLoss, hzero]
    exact ⟨by linarith, by linarith⟩
  · have h₂ : 2 ≤ x := by omega
    have hlt : ¬ x ≤ 1 := by omega
    have hhead : x + (x - 1) = 2 * x - 1 := by omega
    have htail : x - (x - 1) = 1 := by omega
    have hg0 : x ≠ 0 := by omega
    have hne0 : 2*x-1 ≠ 0 := by omega
    have hne1 : 2*x-1 ≠ 1 := by omega
    have step := resetWeights_step goal x ⟨h₂, hg⟩
    dsimp only
    simp only [allButOne, if_neg hlt, htail, hhead, toMoveLoss, otherLoss, if_neg h,
      if_neg hg0, if_neg hne0, if_neg hne1, Nat.one_ne_zero, if_false, if_true, step]
    constructor <;> ring

theorem loss_no_profitable_bet (goal x b : ℕ) (hx : 1 ≤ x) (hg : x < goal)
    (hb : 1 ≤ b) (hbx : b ≤ x) :
    toMoveLoss goal x ≤ (otherLoss goal (x - b) + otherLoss goal (x + b)) / 2 := by
  by_cases heq : allButOne x = b
  · exact le_of_eq (by simpa [heq] using (loss_recur goal x hx hg).1)
  have h2 : 2 ≤ x := by
    by_contra h
    have : x = 1 := by omega
    subst x
    apply heq
    have : b = 1 := by omega
    simp [allButOne, this]
  by_cases hall : b = x
  · subst b
    rw [Nat.sub_self]
    change toMoveLoss goal x ≤ (1 + otherLoss goal (x + x)) / 2
    linarith [toMoveLoss_bound goal x h2, otherLoss_nonneg goal (x + x)]
  · have hb' : b < x - 1 := by
      have hba : allButOne x = x - 1 := if_neg (by omega)
      omega
    have htail : otherLoss goal 1 ≤ otherLoss goal (x - b) :=
      otherLoss_unit_le goal (x - b) (by omega) (by omega)
    have hhead : otherLoss goal (x + (x - 1)) ≤ otherLoss goal (x + b) :=
      otherLoss_antitone_from_two goal (x+b) (x+(x-1)) (by omega) (by omega)
    have hrec := (loss_recur goal x hx hg).1
    have hall' : allButOne x = x - 1 := if_neg (by omega)
    have ht : x - (x - 1) = 1 := by omega
    rw [hall', ht] at hrec
    linarith


theorem allButOne_legal (x : ℕ) (hx : 1 ≤ x) :
    1 ≤ allButOne x ∧ allButOne x ≤ x := by
  unfold allButOne
  split <;> omega

theorem allButOne_equations (goal : ℕ) (hg : 2 ≤ goal) :
    LossEquations goal allButOne allButOne (toMoveLoss goal) (otherLoss goal) where
  move_zero := by
    simp [toMoveLoss, resetWeights_zero _ _ (by omega : ¬ (2 ≤ 0 ∧ 0 < goal))]
  wait_zero := by simp [otherLoss]
  at_goal x hx := by
    have hzero := resetWeights_zero goal x (by omega)
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ 1 := by omega
    simp [toMoveLoss, otherLoss, hzero, h0, h1]
  moving x hx hlt := (loss_recur goal x hx hlt).1
  waiting x hx hlt := (loss_recur goal x hx hlt).2

/-- A maximum principle for the chips game. Every positive pot has a heads
transition to a strictly larger pot, so a positive maximal gap cannot persist. -/
theorem gap_nonpositive (goal : ℕ) (leftBet rightBet : ℕ → ℕ)
    (hleft : ∀ x, 1 ≤ x → x < goal → 1 ≤ leftBet x)
    (hright : ∀ x, 1 ≤ x → x < goal → 1 ≤ rightBet x)
    (L R : ℕ → ℝ) (hL0 : L 0 = 0) (hR0 : R 0 = 0)
    (hgoal : ∀ x, goal ≤ x → L x = 0 ∧ R x = 0)
    (hL : ∀ x, 1 ≤ x → x < goal →
      L x ≤ (R (x - leftBet x) + R (x + leftBet x)) / 2)
    (hR : ∀ x, 1 ≤ x → x < goal →
      R x ≤ (L (x - rightBet x) + L (x + rightBet x)) / 2) :
    ∀ x, L x ≤ 0 ∧ R x ≤ 0 := by
  classical
  let seen := insert (0 : ℝ) (((Finset.range goal).image L) ∪ ((Finset.range goal).image R))
  have nonempty : seen.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let m := seen.max' nonempty
  have h0m : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have bounded (x : ℕ) : L x ≤ m ∧ R x ≤ m := by
    by_cases hx : x < goal
    · have hLmem : L x ∈ seen := by
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_range.mpr hx)))
      have hRmem : R x ∈ seen := by
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_range.mpr hx)))
      exact ⟨Finset.le_max' _ _ hLmem, Finset.le_max' _ _ hRmem⟩
    · rw [(hgoal x (by omega)).1, (hgoal x (by omega)).2]
      exact ⟨h0m, h0m⟩
  have noPositive : m ≤ 0 := by
    by_contra hn
    have hp : 0 < m := lt_of_not_ge hn
    have strict (x : ℕ) : L x < m ∧ R x < m := by
      induction hj : goal - x using Nat.strong_induction_on generalizing x with
      | h j ih =>
        by_cases hx : x = 0
        · subst x
          simpa [hL0, hR0] using hp
        by_cases ht : x < goal
        · have hpos : 1 ≤ x := by omega
          have hbl := hleft x hpos ht
          have hbr := hright x hpos ht
          have hltl : goal - (x + leftBet x) < j := by omega
          have hltr : goal - (x + rightBet x) < j := by omega
          have hheadl := (ih _ hltl (x + leftBet x) rfl).2
          have hheadr := (ih _ hltr (x + rightBet x) rfl).1
          have htaill := (bounded (x - leftBet x)).2
          have htailr := (bounded (x - rightBet x)).1
          exact ⟨by linarith [hL x hpos ht], by linarith [hR x hpos ht]⟩
        · rw [(hgoal x (by omega)).1, (hgoal x (by omega)).2]
          exact ⟨hp, hp⟩
    have hseen : m ∈ seen := Finset.max'_mem seen nonempty
    change m ∈ insert (0 : ℝ) (((Finset.range goal).image L) ∪ ((Finset.range goal).image R)) at hseen
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hseen
    rcases hseen with hm | ⟨x, _, hm⟩ | ⟨x, _, hm⟩
    · linarith
    · exact (ne_of_lt (strict x).1) hm
    · exact (ne_of_lt (strict x).2) hm
  exact fun x => ⟨(bounded x).1.trans noPositive, (bounded x).2.trans noPositive⟩

theorem allButOne_bestResponse (goal : ℕ) (hg : 2 ≤ goal)
    (self : ℕ → ℕ) (moveLoss waitLoss : ℕ → ℝ)
    (hself : ∀ x, 1 ≤ x → x < goal → 1 ≤ self x ∧ self x ≤ x)
    (h : LossEquations goal self allButOne moveLoss waitLoss) :
    ∀ x, toMoveLoss goal x ≤ moveLoss x ∧ otherLoss goal x ≤ waitLoss x := by
  obtain ⟨bzero, bwzero, bgoal, _, bwait⟩ := allButOne_equations goal hg
  obtain ⟨hzero, hwzero, hgoal, hmove, hwait⟩ := h
  have delta := gap_nonpositive goal self allButOne
    (fun x hx hlt => (hself x hx hlt).1) (fun x hx _ => (allButOne_legal x hx).1)
    (fun x => toMoveLoss goal x - moveLoss x)
    (fun x => otherLoss goal x - waitLoss x)
    (by rw [bzero, hzero, sub_self])
    (by rw [bwzero, hwzero, sub_self])
    (fun x hx => by
      rw [(bgoal x hx).1, (bgoal x hx).2, (hgoal x hx).1, (hgoal x hx).2]
      simp)
    (fun x hx hlt => by
      have hb := hself x hx hlt
      linarith [loss_no_profitable_bet goal x (self x) hx hlt hb.1 hb.2, hmove x hx hlt])
    (fun x hx hlt => by
      linarith [bwait x hx hlt, hwait x hx hlt])
  exact fun x => ⟨sub_nonpos.mp (delta x).1, sub_nonpos.mp (delta x).2⟩

abbrev Table (goal : ℕ) := (Bool × Fin goal) → ℝ

noncomputable def entry {goal : ℕ} (table : Table goal) (turn : Bool) (pot : ℕ) : ℝ :=
  if h : pot < goal then table (turn, ⟨pot, h⟩) else 0

theorem entry_zero {goal : ℕ} (table : Table goal) (turn : Bool) (pot : ℕ) (h : goal ≤ pot) :
    entry table turn pot = 0 := dif_neg (not_lt.mpr h)

theorem entry_add {goal : ℕ} (left right : Table goal) (turn : Bool) (pot : ℕ) :
    entry (left + right) turn pot = entry left turn pot + entry right turn pot := by
  unfold entry
  split <;> simp_all

theorem entry_smul {goal : ℕ} (r : ℝ) (table : Table goal) (turn : Bool) (pot : ℕ) :
    entry (r • table) turn pot = r * entry table turn pot := by
  unfold entry
  split <;> simp_all

noncomputable def row {goal : ℕ} (self opponent : ℕ → ℕ)
    (table : Table goal) (s : Bool × Fin goal) : ℝ :=
  if s.2.val = 0 then table s
  else
    let b := if s.1 then self s.2.val else opponent s.2.val
    table s - (entry table (!s.1) (s.2.val - b) + entry table (!s.1) (s.2.val + b)) / 2

noncomputable def system (goal : ℕ) (self opponent : ℕ → ℕ) : Table goal →ₗ[ℝ] Table goal where
  toFun := row self opponent
  map_add' left right := by
    funext s
    by_cases h : s.2.val = 0 <;> simp [row, h, entry_add] <;> ring
  map_smul' a table := by
    funext s
    by_cases h : s.2.val = 0 <;> simp [row, h, entry_smul] <;> ring



theorem system_kernel (goal : ℕ) (hg : 0 < goal) (self opponent : ℕ → ℕ)
    (hself : ∀ x, 1 ≤ x → x < goal → 1 ≤ self x)
    (hopp : ∀ x, 1 ≤ x → x < goal → 1 ≤ opponent x)
    (table : Table goal) (hz : system goal self opponent table = 0) :
    table = 0 := by
  let L := entry table true
  let R := entry table false
  have hrow (mode : Bool) (x : ℕ) (hx : x < goal) :
      row self opponent table (mode, ⟨x, hx⟩) = 0 := congrFun hz (mode, ⟨x, hx⟩)
  have hL0 : L 0 = 0 := by
    simpa [L, entry, hg, row] using hrow true 0 hg
  have hR0 : R 0 = 0 := by
    simpa [R, entry, hg, row] using hrow false 0 hg
  have hgoal (x : ℕ) (hx : goal ≤ x) : L x = 0 ∧ R x = 0 :=
    ⟨entry_zero table true x hx, entry_zero table false x hx⟩
  have hL (x : ℕ) (hx : 1 ≤ x) (hlt : x < goal) :
      L x = (R (x - self x) + R (x + self x)) / 2 := by
    have erow := hrow true x hlt
    simp [row, show x ≠ 0 by omega] at erow
    simpa [L, R, entry, hlt] using sub_eq_zero.mp erow
  have hR (x : ℕ) (hx : 1 ≤ x) (hlt : x < goal) :
      R x = (L (x - opponent x) + L (x + opponent x)) / 2 := by
    have erow := hrow false x hlt
    simp [row, show x ≠ 0 by omega] at erow
    simpa [L, R, entry, hlt] using sub_eq_zero.mp erow
  have hp := gap_nonpositive goal self opponent hself hopp L R hL0 hR0 hgoal
    (fun x hx hlt => (hL x hx hlt).le) (fun x hx hlt => (hR x hx hlt).le)
  have hn := gap_nonpositive goal self opponent hself hopp
    (fun x => - L x) (fun x => - R x) (by simp [hL0]) (by simp [hR0])
    (fun x hx => by simp [(hgoal x hx).1, (hgoal x hx).2])
    (fun x hx hlt => by linarith [hL x hx hlt]) (fun x hx hlt => by linarith [hR x hx hlt])
  funext s
  rcases s with ⟨turn, pot⟩
  cases turn
  · simpa [R, entry, pot.isLt] using (le_antisymm (hp pot.val).2 (by linarith [(hn pot.val).2]) : R pot.val = 0)
  · simpa [L, entry, pot.isLt] using (le_antisymm (hp pot.val).1 (by linarith [(hn pot.val).1]) : L pot.val = 0)

theorem lossEquations_exist (goal : ℕ) (hg : 0 < goal) (self opponent : ℕ → ℕ)
    (hself : ∀ x, 1 ≤ x → x < goal → 1 ≤ self x)
    (hopp : ∀ x, 1 ≤ x → x < goal → 1 ≤ opponent x) :
    ∃ moveLoss waitLoss : ℕ → ℝ, LossEquations goal self opponent moveLoss waitLoss := by
  let T := system goal self opponent
  have injective : Function.Injective T := by
    intro a b h
    have hsub : T (a - b) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (system_kernel goal hg self opponent hself hopp (a - b) hsub)
  let terminalReward : Table goal := fun s => if s.2.val = 0 ∧ s.1 = false then 1 else 0
  obtain ⟨table, htable⟩ := LinearMap.injective_iff_surjective.mp injective terminalReward
  have hrow (mode : Bool) (x : ℕ) (hx : x < goal) :
      row self opponent table (mode, ⟨x, hx⟩) = terminalReward (mode, ⟨x, hx⟩) :=
    congrFun htable (mode, ⟨x, hx⟩)
  refine ⟨entry table true, entry table false, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [entry, hg, row, terminalReward] using hrow true 0 hg
  · simpa [entry, hg, row, terminalReward] using hrow false 0 hg
  · exact fun x hx => ⟨entry_zero table true x hx, entry_zero table false x hx⟩
  · intro x hx hlt
    have erow := hrow true x hlt
    simp [row, terminalReward, show x ≠ 0 by omega] at erow
    simpa [entry, hlt] using sub_eq_zero.mp erow
  · intro x hx hlt
    have erow := hrow false x hlt
    simp [row, terminalReward, show x ≠ 0 by omega] at erow
    simpa [entry, hlt] using sub_eq_zero.mp erow

theorem lossEquations_unique (goal : ℕ) (self opponent : ℕ → ℕ)
    (hself : ∀ x, 1 ≤ x → x < goal → 1 ≤ self x)
    (hopp : ∀ x, 1 ≤ x → x < goal → 1 ≤ opponent x)
    (P Q R S : ℕ → ℝ) (hp : LossEquations goal self opponent P Q)
    (hr : LossEquations goal self opponent R S) :
    ∀ x, P x = R x ∧ Q x = S x := by
  have compare (A B C D : ℕ → ℝ) (hab : LossEquations goal self opponent A B)
      (hcd : LossEquations goal self opponent C D) :
      ∀ x, A x ≤ C x ∧ B x ≤ D x := by
    obtain ⟨hAz, hBz, habEnd, hA, hB⟩ := hab
    obtain ⟨hCz, hDz, hcdEnd, hC, hD⟩ := hcd
    have gap := gap_nonpositive goal self opponent hself hopp
      (fun x => A x - C x) (fun x => B x - D x)
      (by rw [hAz, hCz, sub_self]) (by rw [hBz, hDz, sub_self])
      (fun x hx => by
        rw [(habEnd x hx).1, (habEnd x hx).2, (hcdEnd x hx).1, (hcdEnd x hx).2]
        simp)
      (fun x hx hlt => by linarith [hA x hx hlt, hC x hx hlt])
      (fun x hx hlt => by linarith [hB x hx hlt, hD x hx hlt])
    exact fun x => ⟨sub_nonpos.mp (gap x).1, sub_nonpos.mp (gap x).2⟩
  intro x
  obtain ⟨h1, h2⟩ := compare P Q R S hp hr x
  obtain ⟨h3, h4⟩ := compare R S P Q hr hp x
  exact ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩

end ChipGame

open OMA.S_mo_398004

theorem OMA.solution : type_of% @OMA.S_mo_398004.main := by
  intro goal hg
  refine ⟨ChipGame.allButOne_equations goal hg, ?_⟩
  intro self legal
  obtain ⟨moveLoss, waitLoss, eqs⟩ :=
    ChipGame.lossEquations_exist goal (by omega) self allButOne
      (fun x hx hlt => (legal x hx hlt).1) (fun x hx _ => (ChipGame.allButOne_legal x hx).1)
  refine ⟨(moveLoss, waitLoss), ⟨eqs, ChipGame.allButOne_bestResponse goal hg self _ _ legal eqs⟩, ?_⟩
  rintro ⟨moveLoss', waitLoss'⟩ ⟨heq, _⟩
  have h := ChipGame.lossEquations_unique goal self allButOne
    (fun x hx hlt => (legal x hx hlt).1) (fun x hx _ => (ChipGame.allButOne_legal x hx).1)
    _ _ _ _ heq eqs
  exact Prod.ext (funext fun x => (h x).1) (funext fun x => (h x).2)
