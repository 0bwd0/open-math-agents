import OMAReductions.R_oeis_a308324_R1

-- Step oeis-a308324.R1.H1: finite collision enumeration
-- Credit: @wqty123

namespace OMA.A308324H1

def tupleOk (p q k l : ℕ) : Bool :=
  decide (p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < k → 1 < l →
    p ^ k - p = q ^ l - q → p ^ k - p ≤ 2184 →
    p = 13 ∧ q = 3 ∧ k = 3 ∧ l = 7)

def certAll : Bool :=
  (List.range 48).all fun p =>
    (List.range 48).all fun q =>
      (List.range 8).all fun k =>
        (List.range 8).all fun l =>
          tupleOk p q k l

theorem certAll_true : certAll = true := by
  decide +kernel

theorem odd_prime_three_le {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨a, ha⟩ := ho
  have h1 : p ≠ 1 := hp.ne_one
  omega

theorem exp_sub_large {b e : ℕ} (hb : 3 ≤ b) (he : 8 ≤ e) : 2184 < b ^ e - b := by
  have h7pow : 3 ^ 7 ≤ b ^ 7 := Nat.pow_le_pow_left hb 7
  have h7sub : 3 ^ 7 - 1 ≤ b ^ 7 - 1 := Nat.sub_le_sub_right h7pow 1
  have hmul : 3 * (3 ^ 7 - 1) ≤ b * (b ^ 7 - 1) := Nat.mul_le_mul hb h7sub
  have hfact : b * (b ^ 7 - 1) = b ^ 8 - b := by
    rw [Nat.mul_sub, Nat.mul_one, show b ^ 8 = b * b ^ 7 by rw [pow_succ, mul_comm]]
  have hpow8e : b ^ 8 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have hsub : b ^ 8 - b ≤ b ^ e - b := Nat.sub_le_sub_right hpow8e b
  omega

theorem exp_le_seven {b e : ℕ} (hb : 3 ≤ b) (he : 1 < e) (hle : b ^ e - b ≤ 2184) : e ≤ 7 := by
  by_contra h
  have h8 : 8 ≤ e := by omega
  have := exp_sub_large hb h8
  omega

theorem base_le_47 {p k : ℕ} (hp3 : 3 ≤ p) (hk : 1 < k) (hle : p ^ k - p ≤ 2184) : p ≤ 47 := by
  by_contra h
  have hp48 : 48 ≤ p := by omega
  have hpow : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : p ^ 2 - p ≤ p ^ k - p := Nat.sub_le_sub_right hpow p
  have hmul : 48 * (48 - 1) ≤ p * (p - 1) := Nat.mul_le_mul hp48 (Nat.sub_le_sub_right hp48 1)
  have heq : p * (p - 1) = p ^ 2 - p := by
    rw [Nat.mul_sub, pow_two, Nat.mul_one]
  omega

end OMA.A308324H1

open OMA.A308324H1

theorem OMA.solution : OMA.R_oeis_a308324_R1.H1 := by
  intro p q k l hp hq hpo hqo hqp hk hl heq hle
  have hp3 := odd_prime_three_le hp hpo
  have hq3 := odd_prime_three_le hq hqo
  have hp47 := base_le_47 hp3 hk hle
  have hq47 : q ≤ 47 := by omega
  have hk7 := exp_le_seven hp3 hk hle
  have hqle : q ^ l - q ≤ 2184 := by rwa [← heq]
  have hl7 := exp_le_seven hq3 hl hqle
  have memp : p ∈ List.range 48 := by simp; omega
  have memq : q ∈ List.range 48 := by simp; omega
  have memk : k ∈ List.range 8 := by simp; omega
  have meml : l ∈ List.range 8 := by simp; omega
  have h1 := List.all_eq_true.mp certAll_true p memp
  have h2 := List.all_eq_true.mp h1 q memq
  have h3 := List.all_eq_true.mp h2 k memk
  have h4 := List.all_eq_true.mp h3 l meml
  have hpred : p.Prime → q.Prime → Odd p → Odd q → q < p → 1 < k → 1 < l →
      p ^ k - p = q ^ l - q → p ^ k - p ≤ 2184 →
      p = 13 ∧ q = 3 ∧ k = 3 ∧ l = 7 := of_decide_eq_true h4
  exact hpred hp hq hpo hqo hqp hk hl heq hle
