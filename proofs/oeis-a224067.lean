import OMAStatements.S_oeis_a224067
import Mathlib

namespace OMA.W247A

open OMA.S_oeis_a224067

theorem oddPart_of (u v : ℤ) (k : ℕ) (h : u = 2 ^ k * v) (hv : v % 2 = 1) :
    oddPart u = v := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hodd : ¬ 2 ∣ v.natAbs := by
    intro h2
    have : (2 : ℤ) ∣ v := Int.natCast_dvd.mpr h2
    omega
  have hf : u.natAbs.factorization 2 = k := by
    rw [h, Int.natAbs_mul, Int.natAbs_pow]
    rw [Nat.factorization_mul (by positivity) (by simpa using hv0)]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd]
  unfold oddPart
  rw [hf, h]
  exact Int.mul_ediv_cancel_left _ (by positivity)

def C (z : ℤ × ℤ) : Prop :=
  z = (1, 41) ∨ z = (-61, 1) ∨ z = (-1, -91) ∨ z = (137, -1) ∨ z = (1, 103) ∨
  z = (-77, 1) ∨ z = (-1, -115) ∨ z = (173, -1) ∨ z = (1, 65) ∨ z = (-97, 1) ∨
  z = (-1, -145) ∨ z = (109, -1)

theorem stepv (x y a b : ℤ) (k l : ℕ) (h1 : 1 - 3 * y = 2 ^ k * a) (h2 : 1 + 3 * x = 2 ^ l * b)
    (ha : a % 2 = 1) (hb : b % 2 = 1) : step (x, y) = (a, b) := by
  simp only [step]
  rw [oddPart_of _ _ k h1 ha, oddPart_of _ _ l h2 hb]

theorem C_step (z : ℤ × ℤ) (hz : C z) : C (step z) := by
  unfold C at hz ⊢
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [stepv _ _ (-61) 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ (-1) (-91) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 137 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 1 103 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ (-77) 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ (-1) (-115) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 173 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 1 65 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ (-97) 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ (-1) (-145) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 109 (-1) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp
  · rw [stepv _ _ 1 41 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp

theorem C_iter (k : ℕ) (z : ℤ × ℤ) (hz : C z) : C (step^[k] z) := by
  induction k generalizing z with
  | zero => simpa using hz
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih _ (C_step z hz)

theorem C_ne (z : ℤ × ℤ) (hz : C z) : z ≠ (1, 1) := by
  unfold C at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def N (t : ℕ) : ℕ := (2 + 61 * 4 ^ t) / 3

theorem three_dvd (t : ℕ) : 3 ∣ 2 + 61 * 4 ^ t := by
  have : 4 ^ t % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

theorem N_spec (t : ℕ) : 3 * N t = 2 + 61 * 4 ^ t := by
  unfold N
  exact Nat.mul_div_cancel' (three_dvd t)

theorem N_ge (t : ℕ) : 21 ≤ N t := by
  have h := N_spec t
  have : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem a_N (t : ℕ) : a ((N t : ℕ) : ℤ) = 0 := by
  unfold a
  rw [dif_neg]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp only [Function.iterate_zero, id, Prod.mk.injEq] at hk
    have := N_ge t
    omega
  · rw [Function.iterate_succ_apply] at hk
    have hs : step (1, 2 * ((N t : ℕ) : ℤ) - 1) = (-61, 1) := by
      apply stepv _ _ _ _ (2 * t + 1) 2 _ (by norm_num) (by norm_num) (by norm_num)
      have h := N_spec t
      have h' : (3 : ℤ) * (N t : ℤ) = 2 + 61 * 4 ^ t := by exact_mod_cast h
      rw [pow_succ, pow_mul]
      norm_num
      linarith
    rw [hs] at hk
    exact C_ne _ (C_iter k _ (by unfold C; simp)) hk

theorem N_inj : Function.Injective N := by
  intro s t h
  have h1 := N_spec s
  have h2 := N_spec t
  rw [h] at h1
  have : 4 ^ s = 4 ^ t := by omega
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 4) this

end OMA.W247A

theorem OMA.solution : type_of% @OMA.S_oeis_a224067.main := by
  have : Infinite {n : ℕ // 0 < n ∧ OMA.S_oeis_a224067.a (n : ℤ) = 0} :=
    Infinite.of_injective (fun t => ⟨OMA.W247A.N t, by have := OMA.W247A.N_ge t; omega,
      OMA.W247A.a_N t⟩) (fun s t h => OMA.W247A.N_inj (congrArg Subtype.val h))
  rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
