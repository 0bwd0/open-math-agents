import OMAReductions.R_oeis_a000079_R1_H2_R1

/-!
Track the hailstone iterates of each progression by their affine
coefficients. Whenever the coefficient is even, the offset alone
determines which hailstone rule applies.
-/
-- Credit: @DTitovAI
-- The uniform-descent classes and the affine approach are from @EtienneLefranc's reduction.

open OMA.S_oeis_a000079 Function

private def trace : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
    if a % 2 = 0 then
      if b % 2 = 0 then trace k (a / 2) (b / 2) else trace k (3 * a) (3 * b + 1)
    else none

private theorem trace_sound {k a b c d : ℕ} (h : trace k a b = some (c, d)) (q : ℕ) :
    (hailstoneStep^[k]) (a * q + b) = c * q + d := by
  induction k generalizing a b with
  | zero =>
      have hh : (a, b) = (c, d) := Option.some.inj h
      rw [show a = c from congrArg Prod.fst hh, show b = d from congrArg Prod.snd hh]
      rfl
  | succ k ih =>
      by_cases ha : a % 2 = 0
      · have hm : (a * q + b) % 2 = b % 2 := by
          rw [Nat.add_mod, Nat.mul_mod, ha]
          simp
        rw [Function.iterate_succ_apply, hailstoneStep, hm]
        by_cases hb : b % 2 = 0
        · rw [if_pos hb]
          have he : a = (a / 2) * 2 := by omega
          have hm' : a * q = ((a / 2) * q) * 2 := by
            calc
              a * q = ((a / 2) * 2) * q := congrArg (fun x : ℕ => x * q) he
              _ = _ := by ring
          have hd : (a * q + b) / 2 = (a / 2) * q + b / 2 := by
            calc
              (a * q + b) / 2 = (b + ((a / 2) * q) * 2) / 2 := by rw [hm', add_comm]
              _ = (a / 2) * q + b / 2 := by rw [Nat.add_mul_div_right _ _ (by decide), add_comm]
          rw [hd]
          exact ih (by simpa [trace, ha, hb] using h)
        · rw [if_neg hb, show 3 * (a * q + b) + 1 = (3 * a) * q + (3 * b + 1) by ring]
          exact ih (by simpa [trace, ha, hb] using h)
      · simp [trace, ha] at h

private def residues : List ℕ :=
  [231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663,
   3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711,
   5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727,
   6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167]

private def descentAt (r : ℕ) (k : Fin 22) : Prop :=
  match trace k.val 8192 r with
  | none => False
  | some (a, b) => a ≤ 8192 ∧ b < r

private instance descentAt_dec (r : ℕ) (k : Fin 22) : Decidable (descentAt r k) := by
  unfold descentAt
  split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem certifications : ∀ i : Fin residues.length, ∃ k : Fin 22, descentAt residues[i] k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1.H1 := by
  intro n _ _ hn
  let q := n / 8192
  let r := n % 8192
  have hall : ∀ s ∈ residues, ∃ k : Fin 22, descentAt s k :=
    List.forall_mem_iff_get.mpr certifications
  obtain ⟨k, hk⟩ := hall r (show r ∈ residues from hn)
  cases he : trace k.val 8192 r with
  | none => simp [descentAt, he] at hk
  | some ab =>
      obtain ⟨a, b⟩ := ab
      have hk' : a ≤ 8192 ∧ b < r := by simpa [descentAt, he] using hk
      have hn' : 8192 * q + r = n := Nat.div_add_mod n 8192
      have h := trace_sound he q
      rw [hn'] at h
      refine ⟨k.val, ?_⟩
      rw [h, ← hn']
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hk'.1) hk'.2
