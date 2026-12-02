import OMAStatements.S_mo_480800
import Mathlib
open OMA.S_mo_480800 Polynomial
private noncomputable def gen (l : List ℕ) : ℕ[X] := (l.map fun a => (X : ℕ[X])^a).sum
private theorem app (u v : List ℕ) : gen (u++v) = gen u + gen v := by simp [gen]
private theorem consG (a : ℕ) (u : List ℕ) : gen (a::u) = X^a + gen u := by simp [gen]
private theorem shift (a : ℕ) (v : List ℕ) : gen (v.map (a+·)) = X^a * gen v := by
  induction v with
  | nil => simp [gen]
  | cons b v ih => simp [consG, ih, mul_add, pow_add]
private theorem comb (u v : List ℕ) : gen (combine u v) = gen u * gen v := by
  induction u with
  | nil => simp [combine, gen]
  | cons a u ih => simpa [combine, app, shift, consG, add_mul] using congrArg (fun z => (X:ℕ[X])^a * gen v + z) ih
private theorem len (u : List ℕ) : (gen u).eval 1 = u.length := by
  induction u with
  | nil => simp [gen]
  | cons a u ih => simp [consG, ih, Nat.add_comm]
private theorem rep (k a : ℕ) : gen (List.replicate k a) = C k * X^a := by
  induction k with
  | zero => simp [gen]
  | succ k ih => rw [List.replicate_succ, consG, ih, C_add, C_1]; ring
private theorem br (k i : ℕ) (u : List ℕ) : gen (branch k i u) = C (i*u.length) + C (k-i) * X * gen u := by
  induction u with
  | nil => simp [branch, gen]
  | cons a u ih =>
    change gen ((List.replicate i 0 ++ List.replicate (k-i) (a+1)) ++ branch k i u) = _
    rw [app, app, rep, rep, ih, consG, List.length_cons, Nat.mul_add]; simp only [map_add, mul_one, pow_zero, pow_succ]; ring
private theorem foldG (ls : List (List ℕ)) : gen (ls.foldr combine [0]) = (ls.map gen).prod := by
  induction ls with
  | nil => simp [gen]
  | cons u ls ih => simp [comb, ih]
private theorem correct (N : ℕ) : gen (samples N) = table N := by
  induction N using Nat.strong_induction_on with
  | h k ih =>
    rw [samples, table, Nat.strongRecOn_eq, Nat.strongRecOn_eq, foldG, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    change gen (branch k i (samples i)) = C (i.val * (table i).eval 1) + C (k-i.val) * X * table i
    rw [br, ← ih i i.isLt, len]
private theorem moment (u : List ℕ) : (gen u).derivative.eval 1 = u.sum := by
  induction u with
  | nil => simp [gen]
  | cons a u ih => simp [consG, derivative_X_pow, ih]
private theorem freq (u : List ℕ) (j : ℕ) : (gen u).coeff j = u.count j := by
  induction u with
  | nil => simp [gen]
  | cons a u ih =>
    by_cases h : a = j
    · simp [consG, coeff_X_pow, ih, h, Nat.add_comm]
    · simp [consG, coeff_X_pow, ih, h, Ne.symm h]
private theorem cdf (u : List ℕ) (m : ℕ) : (∑ j ∈ Finset.range (m+1), (gen u).coeff j) = (u.filter (· ≤ m)).length := by
  induction u with
  | nil => simp [gen]
  | cons a u ih =>
    simp only [consG, coeff_add, Finset.sum_add_distrib, ih, coeff_X_pow]
    by_cases h : a ≤ m <;> simp [h, Nat.add_comm, eq_comm]
theorem OMA.solution : type_of% @OMA.S_mo_480800.main := by
  intro N
  dsimp only
  rw [← correct, moment, len]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [cdf, implies_true]
  · intro m
    constructor
    · intro h j _; simpa only [freq] using h j
    · intro h j
      by_cases hj : j ≤ (gen (samples N)).natDegree
      · simpa only [freq] using h j hj
      · rw [← freq, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]; omega
