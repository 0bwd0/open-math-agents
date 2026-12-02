import OMAReductions.R_oeis_a167495_R1

namespace TwinPrimeRecords

open OMA.S_oeis_a167495

-- Between exceptional gcd values the recurrence changes by one at each step.
-- The finite verification below checks the resulting piecewise formula.
private def term (n : ℕ) : ℕ :=
  n + (if n ≤ 141 then (if n ≤ 31 then (if n ≤ 8 then (if n ≤ 1 then 1 else (if n ≤ 7 then 2 else 4)) else (if n ≤ 20 then (if n ≤ 14 then 6 else 10) else (if n ≤ 27 then 12 else 24))) else (if n ≤ 123 then (if n ≤ 32 then 28 else (if n ≤ 63 then 30 else 60)) else (if n ≤ 134 then (if n ≤ 132 then 120 else 126) else (if n ≤ 140 then 130 else 132)))) else (if n ≤ 1143 then (if n ≤ 290 then (if n ≤ 279 then 138 else (if n ≤ 284 then 276 else 280)) else (if n ≤ 571 then (if n ≤ 567 then 282 else 564) else (if n ≤ 572 then 568 else 570))) else (if n ≤ 1160 then (if n ≤ 1149 then 1140 else (if n ≤ 1154 then 1146 else 1150)) else (if n ≤ 2311 then (if n ≤ 2307 then 1152 else 2304) else (if n ≤ 2312 then 2308 else 2310)))))

private def record (n : ℕ) : ℕ :=
  (if n ≤ 63 then (if n ≤ 7 then (if n ≤ 1 then 0 else 2) else (if n ≤ 14 then 3 else (if n ≤ 27 then 5 else 13))) else (if n ≤ 567 then (if n ≤ 123 then 31 else (if n ≤ 279 then 61 else 139)) else (if n ≤ 1143 then 283 else (if n ≤ 2307 then 571 else 1153))))

private def nextValue (t v : ℕ) :=
  if (t+2)%2=1 then v + Nat.gcd (t+2) v else v + Nat.gcd t v

private def delta (t : ℕ) := term (t+2) - term (t+1)

private def valid (t : ℕ) : Bool :=
  decide (term (t+2) = nextValue t (term (t+1)) ∧
    record (t+2) = max (record (t+1)) (delta t) ∧
    (delta t ≤ record (t+1) ∨ delta t ≤ 3 ∨ ((delta t).Prime ∧ (delta t - 2).Prime)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checked : (List.range 60).all (fun b =>
    (List.range 50).all (fun i => valid (50*b+i))) = true := by decide +kernel

private theorem atIndex (t : ℕ) (ht : t < 3000) : valid t = true := by
  have h := List.all_eq_true.mp checked (t/50) (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp h (t%50) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using hi

private theorem agrees (t : ℕ) (ht : t ≤ 3000) : a (t+1) = term (t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change nextValue t (a (t+1)) = term (t+2)
    rw [ih (by omega)]
    exact (of_decide_eq_true (atIndex t (by omega))).1.symm

private theorem diff (t : ℕ) (ht : t < 3000) : d (t+1) = delta t := by
  unfold d delta
  rw [agrees (t+1) (by omega), agrees t (by omega)]

private theorem earlier (t n : ℕ) (ht : t+1 ≤ n) (hn : n ≤ 3000) (hpos : 0 < d n)
    (hr : ∀ m, 1 ≤ m → m < n → d m < d n) : record (t+1) < d n := by
  induction t with
  | zero => exact hpos
  | succ t ih =>
    have he := (of_decide_eq_true (atIndex t (by omega))).2.1
    rw [he, ←diff t (by omega)]
    exact max_lt (ih (by omega)) (hr _ (by omega) (by omega))

theorem result : OMA.R_oeis_a167495_R1.H1 := by
  intro n hl hu hr hg
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  have he := diff t (by omega)
  have hmax := earlier t (t+1) (by omega) hu (by omega) hr
  have good := (of_decide_eq_true (atIndex t (by omega))).2.2
  rw [←he] at good
  exact (good.resolve_left (by omega)).resolve_left (by omega)

end TwinPrimeRecords

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := TwinPrimeRecords.result
