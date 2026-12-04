import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Proof of step OeisA2426.conjecture.R1.H2.R1.H1.R1.H1
-- Credit: @henry200803

/-!
# Pan–Sun Prime-Power Supercongruence for Central Trinomial Coefficients

We prove `OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H1`: for every prime `p ≥ 5` and `s : ℕ`,
the central trinomial coefficients `OeisA2426.a n = [X^n](1 + X + X^2)^n` satisfy
`a (p ^ (s + 1)) ≡ a (p ^ s) [MOD p ^ (2 * s + 2)]` (H. Pan and Z.-W. Sun, arXiv:2012.05121).

Rather than invoking Bernoulli polynomials or `p`-adic analysis, we give a self-contained
elementary proof in three steps:
1. **Eisenstein Factorization & Trace Formula**: Over `ℤ[ω] = ℤ[X]/(X^2 + X + 1)`, factoring
   `1 + X + X^2 = (X - ω)(X - ω^2)` and extracting `[X^m](1 + X + X^2)^m` expresses
   `2 * (-1)^m * a(m)` as `∑_{k=0}^m choose(m, k)^2 * w(m + k)`, where `w(r) = 2` if `3 ∣ r`
   and `-1` otherwise.
2. **Vanishing off Multiples of `p`**: For `j` not divisible by `p`, the absorption identity
   `j * choose(p^{s+1}, j) = p^{s+1} * choose(p^{s+1} - 1, j - 1)` squared yields
   `p^{2s+2} ∣ choose(p^{s+1}, j)^2`.
3. **Reflection Supercongruence on Multiples of `p`**: Pairing `x` with `p * k - x` on the
   non-multiples of `p` in `[1, p * k]` (fixed-point-free since `p` is odd) together with
   `choose(n, k) * (n - k) = n * choose(n - 1, k)` proves
   `p^{2s+2} ∣ choose(p^{s+1}, p * k) - choose(p^s, k)`. Since `p ≥ 5` is prime, `3 ∤ p`,
   so `w(p * (n + k)) = w(n + k)` and all terms match modulo `p^{2s+2}`.
-/

namespace OeisA2426PanSunProof

open OeisA2426 Polynomial Finset
open scoped BigOperators

private lemma central_coeff (n : ℕ) :
    ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff n = (OeisA2426.a n : ℤ) := by
  have expandTwo (j : ℕ) : (1 + X ^ 2 : ℤ[X]) ^ j = expand ℤ 2 ((1 + X) ^ j) := by simp
  rw [show (1 + X + X ^ 2 : ℤ[X]) = (1 + X ^ 2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n + 1)).filter (fun j => 2 ∣ j),
          (j.choose (j / 2) : ℤ) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold OeisA2426.a
      push_cast
      refine sum_bij' (fun j _ => j / 2) (fun k _ => 2 * k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h, _⟩ := mem_filter.mp hj
        simp only [mem_range] at *
        omega
      · intro k hk
        apply mem_filter.mpr
        refine ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
        simp only [mem_range] at hk
        omega
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

/-! ### Part 1: Eisenstein ring `ℤ[ω]` and the sum-of-squares trace formula for `a(m)` -/

private structure Eis where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eis

private lemma ext_iff' {x y : Eis} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

private instance : Zero Eis := ⟨⟨0, 0⟩⟩
private instance : One Eis := ⟨⟨1, 0⟩⟩
private instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub Eis := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul Eis :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] private lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] private lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] private lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : Eis) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing Eis where
  add_assoc a b c := by apply ext_iff' <;> simp <;> ring
  zero_add a := by apply ext_iff' <;> simp
  add_zero a := by apply ext_iff' <;> simp
  add_comm a b := by apply ext_iff' <;> simp <;> ring
  neg_add_cancel a := by apply ext_iff' <;> simp
  sub_eq_add_neg a b := by apply ext_iff' <;> simp <;> ring
  mul_assoc a b c := by apply ext_iff' <;> simp <;> ring
  one_mul a := by apply ext_iff' <;> simp
  mul_one a := by apply ext_iff' <;> simp
  left_distrib a b c := by apply ext_iff' <;> simp <;> ring
  right_distrib a b c := by apply ext_iff' <;> simp <;> ring
  zero_mul a := by apply ext_iff' <;> simp
  mul_zero a := by apply ext_iff' <;> simp
  mul_comm a b := by apply ext_iff' <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] private lemma natCast_re (n : ℕ) : (n : Eis).re = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; simp [ih]

@[simp] private lemma natCast_im (n : ℕ) : (n : Eis).im = 0 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; simp [ih]

@[simp] private lemma intCast_re (z : ℤ) : (z : Eis).re = z := by
  cases z with
  | ofNat n => exact natCast_re n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_re, natCast_re]
    omega

@[simp] private lemma intCast_im (z : ℤ) : (z : Eis).im = 0 := by
  cases z with
  | ofNat n => exact natCast_im n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_im, natCast_im, neg_zero]

private def ω : Eis := ⟨0, 1⟩

private lemma ω_sq : ω ^ 2 = ⟨-1, -1⟩ := by
  apply ext_iff' <;> simp [sq, ω]

private lemma ω_cube : ω ^ 3 = 1 := by
  apply ext_iff' <;> simp [pow_succ, ω]

private lemma ω_add_ω_sq : ω + ω ^ 2 = -1 := by
  rw [ω_sq]
  apply ext_iff' <;> simp [ω]

private lemma ω_mul_ω_sq : ω * ω ^ 2 = 1 := by
  simpa [pow_succ'] using ω_cube

private def tr (x : Eis) : ℤ := 2 * x.re - x.im

private lemma tr_zero : tr 0 = 0 := rfl

private lemma tr_add (x y : Eis) : tr (x + y) = tr x + tr y := by
  simp only [tr, add_re, add_im]; ring

private lemma tr_intCast_mul (c : ℤ) (x : Eis) : tr ((c : Eis) * x) = c * tr x := by
  simp only [tr, mul_re, mul_im, intCast_re, intCast_im]; ring

private lemma tr_intCast (c : ℤ) : tr (c : Eis) = 2 * c := by
  simp [tr]

private lemma tr_sum {ι : Type*} (s : Finset ι) (f : ι → Eis) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tr_add, ih]

private def wWeight (r : ℕ) : ℤ :=
  if r % 3 = 0 then 2 else -1

private lemma ω_pow_eq_mod (r : ℕ) : ω ^ r = ω ^ (r % 3) := by
  conv_lhs => rw [← Nat.div_add_mod r 3]
  rw [pow_add, pow_mul, ω_cube, one_pow, one_mul]

private lemma tr_ω_pow (r : ℕ) : tr (ω ^ r) = wWeight r := by
  rw [ω_pow_eq_mod]
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  unfold wWeight
  rcases eq_or_ne (r % 3) 0 with h0 | h0
  · rw [if_pos h0, h0, pow_zero]
    rfl
  · rw [if_neg h0]
    rcases eq_or_ne (r % 3) 1 with h1 | h1
    · rw [h1, pow_one]
      rfl
    · have h2 : r % 3 = 2 := by omega
      rw [h2, ω_sq]
      rfl

private lemma trinomial_factor :
    (1 + X + X ^ 2 : Eis[X]) = (X + C (-ω)) * (X + C (-(ω ^ 2))) := by
  have h : (X + C (-ω)) * (X + C (-(ω ^ 2))) =
      X ^ 2 - C (ω + ω ^ 2) * X + C (ω * ω ^ 2) := by
    simp only [C_neg, C_add, C_mul]
    ring
  rw [h, ω_add_ω_sq, ω_mul_ω_sq, C_neg, C_1]
  ring

end Eis

open Eis

private lemma two_mul_sign_a_eq_sum (m : ℕ) :
    2 * ((-1 : ℤ) ^ m * (a m : ℤ)) =
      ∑ k ∈ range (m + 1), ((m.choose k : ℤ) ^ 2) * wWeight (m + k) := by
  have hmap : Polynomial.map (Int.castRingHom Eis) ((1 + X + X ^ 2 : ℤ[X]) ^ m) =
      (1 + X + X ^ 2 : Eis[X]) ^ m := by
    simp
  have hcoeffE : ((1 + X + X ^ 2 : Eis[X]) ^ m).coeff m = ((a m : ℤ) : Eis) := by
    rw [← hmap, coeff_map, central_coeff]
    rfl
  rw [trinomial_factor, mul_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeffE
  have hterm : ∀ k ∈ range (m + 1),
      ((X + C (-ω)) ^ m).coeff k * ((X + C (-(ω ^ 2))) ^ m).coeff (m - k) =
        (((-1 : ℤ) ^ m * (m.choose k : ℤ) ^ 2 : ℤ) : Eis) * ω ^ (m + k) := by
    intro k hk
    have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hkm, Nat.choose_symm hkm]
    have hneg1 : (-ω) ^ (m - k) = (-1 : Eis) ^ (m - k) * ω ^ (m - k) := by
      rw [show (-ω : Eis) = (-1 : Eis) * ω by ring, mul_pow]
    have hneg2 : (-(ω ^ 2)) ^ k = (-1 : Eis) ^ k * (ω ^ 2) ^ k := by
      rw [show (-(ω ^ 2) : Eis) = (-1 : Eis) * (ω ^ 2) by ring, mul_pow]
    rw [hneg1, hneg2]
    have hexp1 : (-1 : Eis) ^ (m - k) * (-1 : Eis) ^ k = (-1 : Eis) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hexp2 : ω ^ (m - k) * (ω ^ 2) ^ k = ω ^ (m + k) := by
      rw [← pow_mul, ← pow_add, show m - k + 2 * k = m + k by omega]
    push_cast
    calc
      ((-1 : Eis) ^ (m - k) * ω ^ (m - k) * (m.choose k : Eis)) *
          ((-1 : Eis) ^ k * (ω ^ 2) ^ k * (m.choose k : Eis))
        = ((-1 : Eis) ^ (m - k) * (-1 : Eis) ^ k) * ((m.choose k : Eis) ^ 2) *
            (ω ^ (m - k) * (ω ^ 2) ^ k) := by ring
      _ = (-1 : Eis) ^ m * ((m.choose k : Eis) ^ 2) * ω ^ (m + k) := by rw [hexp1, hexp2]
  have hsumE := Finset.sum_congr rfl hterm
  rw [hsumE] at hcoeffE
  have htr := congrArg tr hcoeffE.symm
  rw [tr_intCast, tr_sum] at htr
  have htr_rhs : (∑ k ∈ range (m + 1),
      tr ((((-1 : ℤ) ^ m * (m.choose k : ℤ) ^ 2 : ℤ) : Eis) * ω ^ (m + k))) =
      (-1 : ℤ) ^ m * ∑ k ∈ range (m + 1), ((m.choose k : ℤ) ^ 2) * wWeight (m + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tr_intCast_mul, tr_ω_pow]
    ring
  rw [htr_rhs] at htr
  have hmul : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m *
      ∑ k ∈ range (m + 1), ((m.choose k : ℤ) ^ 2) * wWeight (m + k)) =
      (-1 : ℤ) ^ m * (2 * (a m : ℤ)) :=
    congrArg (fun z : ℤ => (-1 : ℤ) ^ m * z) htr.symm
  have hsign2 : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m *
      ∑ k ∈ range (m + 1), ((m.choose k : ℤ) ^ 2) * wWeight (m + k)) =
      ∑ k ∈ range (m + 1), ((m.choose k : ℤ) ^ 2) * wWeight (m + k) := by
    rw [← mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsign2] at hmul
  linarith

/-! ### Part 2: Divisibility for non-multiples of `p` and reflection supercongruence -/

private lemma isCoprime_intCast_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one] at hg
  push_cast at hg
  linarith

private lemma natCoprime_prod_right {α : Type*} {m : ℕ} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, Nat.Coprime m (f x)) :
    Nat.Coprime m (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul_right (ih fun x hx => h x (mem_insert_of_mem hx))

private lemma choose_sq_dvd_of_not_dvd {p s j : ℕ} (hp : p.Prime) (hj : ¬ p ∣ j) :
    ((p : ℤ) ^ (2 * s + 2)) ∣ (((p * p ^ s).choose j : ℤ) ^ 2) := by
  have hjpos : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 => hj (h0 ▸ dvd_zero p))
  have hNpos : 1 ≤ p * p ^ s := by
    have : 0 < p * p ^ s := Nat.mul_pos hp.pos (pow_pos hp.pos s)
    omega
  have hid := Nat.add_one_mul_choose_eq (p * p ^ s - 1) (j - 1)
  rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hjpos] at hid
  have hsq : ((p * p ^ s).choose j ^ 2) * (j ^ 2) =
      p ^ (2 * s + 2) * ((p * p ^ s - 1).choose (j - 1) ^ 2) := by
    have h1 : ((p * p ^ s).choose j * j) ^ 2 =
        (p * p ^ s * (p * p ^ s - 1).choose (j - 1)) ^ 2 :=
      congrArg (fun x : ℕ => x ^ 2) hid.symm
    have hp2 : (p * p ^ s) ^ 2 = p ^ (2 * s + 2) := by
      rw [← pow_succ', ← pow_mul]
      ring_nf
    calc
      ((p * p ^ s).choose j ^ 2) * (j ^ 2) = ((p * p ^ s).choose j * j) ^ 2 := by ring
      _ = (p * p ^ s * (p * p ^ s - 1).choose (j - 1)) ^ 2 := h1
      _ = (p * p ^ s) ^ 2 * ((p * p ^ s - 1).choose (j - 1) ^ 2) := by ring
      _ = p ^ (2 * s + 2) * ((p * p ^ s - 1).choose (j - 1) ^ 2) := by rw [hp2]
  have hdvd_nat : p ^ (2 * s + 2) ∣ ((p * p ^ s).choose j ^ 2) * (j ^ 2) :=
    ⟨(p * p ^ s - 1).choose (j - 1) ^ 2, hsq⟩
  have hcop : Nat.Coprime (p ^ (2 * s + 2)) (j ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hj).pow_left (2 * s + 2)).pow_right 2
  have hdvd' : p ^ (2 * s + 2) ∣ (p * p ^ s).choose j ^ 2 :=
    hcop.dvd_of_dvd_mul_right hdvd_nat
  have hcast := Int.natCast_dvd_natCast.mpr hdvd'
  push_cast at hcast
  exact hcast

private def unitBlock (p k : ℕ) : Finset ℕ :=
  (Icc 1 (p * k)).filter (fun x => ¬ p ∣ x)

private lemma choose_step_block (p n k : ℕ) (hp : 1 ≤ p) (hkn : k < n) :
    ((p * n).choose (p * k) : ℤ) * ((n - k : ℕ) : ℤ) *
        (∏ r ∈ Icc 1 (p - 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ))) =
      ((p * n).choose (p * (k + 1)) : ℤ) * ((k + 1 : ℕ) : ℤ) *
        (∏ r ∈ Icc 1 (p - 1), ((p * k + r : ℕ) : ℤ)) := by
  have hchain : ∀ m : ℕ, m ≤ p →
      ((p * n).choose (p * k) : ℤ) *
          (∏ r ∈ range m, ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ))) =
        ((p * n).choose (p * k + m) : ℤ) *
          (∏ r ∈ range m, ((p * k + r + 1 : ℕ) : ℤ)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < p := Nat.lt_of_succ_le hm
      have hsub_le : p * k + m ≤ p * n := by
        have : p * (k + 1) ≤ p * n := Nat.mul_le_mul_left p hkn
        nlinarith
      have hstep_nat := (Nat.choose_succ_right_eq (p * n) (p * k + m)).symm
      have hstep_int :
          ((p * n).choose (p * k + m) : ℤ) * ((p : ℤ) * (n : ℤ) - ((p * k + m : ℕ) : ℤ)) =
            ((p * n).choose (p * k + (m + 1)) : ℤ) * ((p * k + m + 1 : ℕ) : ℤ) := by
        have hcast := congrArg (Nat.cast (R := ℤ)) hstep_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub_le, Nat.cast_mul] at hcast
        simpa only [Nat.add_assoc] using hcast
      calc
        ((p * n).choose (p * k) : ℤ) *
            (∏ r ∈ range (m + 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ)))
          = (((p * n).choose (p * k) : ℤ) *
              (∏ r ∈ range m, ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ)))) *
              ((p : ℤ) * (n : ℤ) - ((p * k + m : ℕ) : ℤ)) := by
            rw [prod_range_succ]; ring
        _ = (((p * n).choose (p * k + m) : ℤ) *
              ((p : ℤ) * (n : ℤ) - ((p * k + m : ℕ) : ℤ))) *
              (∏ r ∈ range m, ((p * k + r + 1 : ℕ) : ℤ)) := by
            rw [ih (Nat.le_of_lt hm_lt)]; ring
        _ = ((p * n).choose (p * k + (m + 1)) : ℤ) *
              (∏ r ∈ range (m + 1), ((p * k + r + 1 : ℕ) : ℤ)) := by
            rw [hstep_int, prod_range_succ]; ring
  have hp_eq := hchain p le_rfl
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have lhs_split :
      (∏ r ∈ range (q + 1), (((q + 1 : ℕ) : ℤ) * (n : ℤ) - (((q + 1) * k + r : ℕ) : ℤ))) =
        ((q + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ) *
          (∏ r ∈ Icc 1 q, (((q + 1 : ℕ) : ℤ) * (n : ℤ) - (((q + 1) * k + r : ℕ) : ℤ))) := by
    rw [prod_range_succ']
    have h0 : ((q + 1 : ℕ) : ℤ) * (n : ℤ) - (((q + 1) * k + 0 : ℕ) : ℤ) =
        ((q + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hkn)]
      push_cast
      ring
    have hprod_eq :
        (∏ r ∈ range q, (((q + 1 : ℕ) : ℤ) * (n : ℤ) - (((q + 1) * k + (r + 1) : ℕ) : ℤ))) =
          ∏ x ∈ Icc 1 q, (((q + 1 : ℕ) : ℤ) * (n : ℤ) - (((q + 1) * k + x : ℕ) : ℤ)) := by
      refine prod_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Icc]; rw [mem_range] at hr; omega
      · intro r₁ _ r₂ _ h; omega
      · intro x hx; rw [mem_Icc] at hx; exact ⟨x - 1, mem_range.mpr (by omega), by omega⟩
      · intro r _; rfl
    rw [h0, hprod_eq]
    ring
  have rhs_split :
      (∏ r ∈ range (q + 1), (((q + 1) * k + r + 1 : ℕ) : ℤ)) =
        ((q + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) *
          (∏ r ∈ Icc 1 q, (((q + 1) * k + r : ℕ) : ℤ)) := by
    rw [prod_range_succ]
    have hlast : (((q + 1) * k + q + 1 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hprod_eq :
        (∏ r ∈ range q, (((q + 1) * k + r + 1 : ℕ) : ℤ)) =
          ∏ x ∈ Icc 1 q, (((q + 1) * k + x : ℕ) : ℤ) := by
      refine prod_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Icc]; rw [mem_range] at hr; omega
      · intro r₁ _ r₂ _ h; omega
      · intro x hx; rw [mem_Icc] at hx; exact ⟨x - 1, mem_range.mpr (by omega), by omega⟩
      · intro r _; simp [Nat.add_assoc]
    rw [hlast, hprod_eq]
    ring
  rw [lhs_split, rhs_split, show (q + 1) * k + (q + 1) = (q + 1) * (k + 1) by ring] at hp_eq
  rw [Nat.add_sub_cancel]
  have hp_ne : ((q + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp_ne
  linarith

private lemma unitBlock_succ (p k : ℕ) (hp : p.Prime) :
    unitBlock p (k + 1) =
      unitBlock p k ∪ (Icc 1 (p - 1)).image (fun r => p * k + r) := by
  have hp_pos : 0 < p := hp.pos
  ext x
  simp only [unitBlock, mem_union, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hnd⟩
    by_cases hle : x ≤ p * k
    · exact Or.inl ⟨⟨hx1, hle⟩, hnd⟩
    · right
      refine ⟨x - p * k, ⟨by omega, ?_⟩, by omega⟩
      have hne : x ≠ p * (k + 1) := fun he => hnd (he ▸ dvd_mul_right p (k + 1))
      have : p * (k + 1) = p * k + p := by ring
      omega
  · rintro (⟨⟨hx1, hx2⟩, hnd⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
    · refine ⟨⟨hx1, ?_⟩, hnd⟩
      have : p * (k + 1) = p * k + p := by ring
      omega
    · refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : p * (k + 1) = p * k + p := by ring
        omega
      · intro hd
        have hdr : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p k)).mp hd
        have hle := Nat.le_of_dvd (by omega) hdr
        omega

private lemma unitBlock_disjoint (p k : ℕ) :
    Disjoint (unitBlock p k) ((Icc 1 (p - 1)).image (fun r => p * k + r)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [unitBlock, mem_filter, mem_Icc] at hx1
  simp only [mem_image, mem_Icc] at hx2
  obtain ⟨r, ⟨hr1, _⟩, rfl⟩ := hx2
  omega

private lemma choose_mul_unitBlock_eq (p n k : ℕ) (hp : p.Prime) (hkn : k ≤ n) :
    ((p * n).choose (p * k) : ℤ) * (∏ x ∈ unitBlock p k, (x : ℤ)) =
      (n.choose k : ℤ) * (∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) := by
  induction k with
  | zero =>
    have h0 : unitBlock p 0 = ∅ := by
      ext x; simp [unitBlock]
    simp [h0]
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hkn
    have ih' := ih (Nat.le_of_lt hlt)
    rw [unitBlock_succ p k hp, prod_union (unitBlock_disjoint p k),
      prod_union (unitBlock_disjoint p k),
      prod_image (fun r₁ _ r₂ _ h => by omega),
      prod_image (fun r₁ _ r₂ _ h => by omega)]
    have hstep := choose_step_block p n k hp.pos hlt
    have hn_step : (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) =
        (n.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.choose_succ_right_eq n k).symm
    have hk1_ne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk1_ne
    calc
      ((k + 1 : ℕ) : ℤ) * (((p * n).choose (p * (k + 1)) : ℤ) *
          ((∏ x ∈ unitBlock p k, (x : ℤ)) * ∏ x ∈ Icc 1 (p - 1), ((p * k + x : ℕ) : ℤ)))
        = (((p * n).choose (p * (k + 1)) : ℤ) * ((k + 1 : ℕ) : ℤ) *
            ∏ x ∈ Icc 1 (p - 1), ((p * k + x : ℕ) : ℤ)) *
          (∏ x ∈ unitBlock p k, (x : ℤ)) := by ring
      _ = (((p * n).choose (p * k) : ℤ) * ((n - k : ℕ) : ℤ) *
            ∏ r ∈ Icc 1 (p - 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ))) *
          (∏ x ∈ unitBlock p k, (x : ℤ)) := by rw [← hstep]
      _ = (((p * n).choose (p * k) : ℤ) * (∏ x ∈ unitBlock p k, (x : ℤ))) *
          ((n - k : ℕ) : ℤ) *
          (∏ r ∈ Icc 1 (p - 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ))) := by ring
      _ = ((n.choose k : ℤ) * ((n - k : ℕ) : ℤ)) *
          ((∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) *
            ∏ r ∈ Icc 1 (p - 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ))) := by
        rw [ih']; ring
      _ = ((k + 1 : ℕ) : ℤ) * ((n.choose (k + 1) : ℤ) *
          ((∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) *
            ∏ r ∈ Icc 1 (p - 1), ((p : ℤ) * (n : ℤ) - ((p * k + r : ℕ) : ℤ)))) := by
        rw [hn_step]; ring

private lemma dvd_prod_sub_prod {α : Type*} (s : Finset α) (f g : α → ℤ) (d : ℤ)
    (h : ∀ x ∈ s, d ∣ f x - g x) :
    d ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha' := h a (mem_insert_self a s)
    have hs' := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hdecomp : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by ring
    rw [hdecomp]
    exact dvd_add (ha'.mul_right _) (hs'.mul_left _)

private lemma prod_unitBlock_diff_dvd (p n k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hkn : k ≤ n) :
    ((p : ℤ) ^ 2 * (n : ℤ) * ((n - k : ℕ) : ℤ)) ∣
      (∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) -
        (∏ x ∈ unitBlock p k, (x : ℤ)) := by
  let H1 := (unitBlock p k).filter (fun x => 2 * x < p * k)
  let H2 := (unitBlock p k).filter (fun x => p * k < 2 * x)
  have hpart : unitBlock p k = H1 ∪ H2 := by
    ext x
    simp only [H1, H2, mem_union, mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy (2 * x) (p * k) with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exfalso
        have hnd : ¬ p ∣ x := (mem_filter.mp hx).2
        have hd2 : p ∣ 2 * x := ⟨k, heq⟩
        have hnd2 : ¬ p ∣ 2 := fun hd => by
          have := Nat.le_of_dvd (by decide) hd
          omega
        have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr hnd2
        exact hnd (hcop.dvd_of_dvd_mul_left hd2)
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint H1 H2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2
    have h2 := (mem_filter.mp hx2).2
    omega
  have hpair : ∀ F : ℕ → ℤ,
      (∏ x ∈ unitBlock p k, F x) = ∏ x ∈ H1, (F x * F (p * k - x)) := by
    intro F
    have hH2 : (∏ y ∈ H2, F y) = ∏ x ∈ H1, F (p * k - x) := by
      refine (prod_bij (fun x _ => p * k - x) ?_ ?_ ?_ ?_).symm
      · intro x hx
        obtain ⟨hxU, hlt⟩ := mem_filter.mp hx
        obtain ⟨hxI, hnd⟩ := mem_filter.mp hxU
        obtain ⟨hx1, hx2⟩ := mem_Icc.mp hxI
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hd
        have hpk : p ∣ p * k := dvd_mul_right p k
        have hx_eq : x = p * k - (p * k - x) := by omega
        rw [hx_eq] at hnd
        exact hnd (Nat.dvd_sub hpk hd)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (mem_filter.mp hx₁).2
        have h2 := (mem_filter.mp hx₂).2
        omega
      · intro y hy
        obtain ⟨hyU, hgt⟩ := mem_filter.mp hy
        obtain ⟨hyI, hnd⟩ := mem_filter.mp hyU
        obtain ⟨hy1, hy2⟩ := mem_Icc.mp hyI
        have hy_ne : y ≠ p * k := fun he => hnd (he ▸ dvd_mul_right p k)
        refine ⟨p * k - y, ?_, by omega⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hd
        have hpk : p ∣ p * k := dvd_mul_right p k
        have hy_eq : y = p * k - (p * k - y) := by omega
        rw [hy_eq] at hnd
        exact hnd (Nat.dvd_sub hpk hd)
      · intro x _
        rfl
    rw [hpart, prod_union hdisj, hH2, ← prod_mul_distrib]
  rw [hpair (fun x => (p : ℤ) * (n : ℤ) - (x : ℤ)), hpair (fun x => (x : ℤ))]
  refine dvd_prod_sub_prod H1 _ _ _ ?_
  intro x hx
  have hlt : 2 * x < p * k := (mem_filter.mp hx).2
  have hxle : x ≤ p * k := by omega
  have hid : (((p : ℤ) * (n : ℤ) - (x : ℤ)) * ((p : ℤ) * (n : ℤ) - ((p * k - x : ℕ) : ℤ))) -
      ((x : ℤ) * ((p * k - x : ℕ) : ℤ)) =
      (p : ℤ) ^ 2 * (n : ℤ) * ((n - k : ℕ) : ℤ) := by
    rw [Nat.cast_sub hxle, Nat.cast_sub hkn]
    push_cast
    ring
  rw [hid]

private lemma choose_prime_pow_sub_dvd (p s k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hkn : k ≤ p ^ s) :
    ((p : ℤ) ^ (2 * s + 2)) ∣ (((p * p ^ s).choose (p * k) : ℤ) - ((p ^ s).choose k : ℤ)) := by
  set n := p ^ s with hn
  by_cases hkeq : k = n
  · subst hkeq
    simp
  have hlt : k < n := Nat.lt_of_le_of_ne hkn hkeq
  have hn_pos : 1 ≤ n := by omega
  have hdiff := prod_unitBlock_diff_dvd p n k hp hp3 hkn
  have hmul_diff : ((n.choose k : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) * ((n - k : ℕ) : ℤ)) ∣
      (n.choose k : ℤ) * ((∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) -
        (∏ x ∈ unitBlock p k, (x : ℤ))) := by
    obtain ⟨c, hc⟩ := hdiff
    refine ⟨c, ?_⟩
    rw [hc]
    ring
  have habsorb_nat : n.choose k * (n - k) = n * (n - 1).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - k)
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    have hsub2 : n - 1 - k + 1 = n - k := by omega
    rw [hsub1, hsub2, Nat.choose_symm hkn, Nat.choose_symm (by omega : k ≤ n - 1)] at h1
    linarith
  have habsorb : (n.choose k : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) * ((n - k : ℕ) : ℤ) =
      ((p : ℤ) ^ (2 * s + 2)) * ((n - 1).choose k : ℤ) := by
    have habsZ : (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) = (n : ℤ) * ((n - 1).choose k : ℤ) := by
      exact_mod_cast habsorb_nat
    have hp2 : (p : ℤ) ^ 2 * (n : ℤ) * (n : ℤ) = (p : ℤ) ^ (2 * s + 2) := by
      rw [hn]
      push_cast
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    calc
      (n.choose k : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) * ((n - k : ℕ) : ℤ)
        = (p : ℤ) ^ 2 * (n : ℤ) * ((n.choose k : ℤ) * ((n - k : ℕ) : ℤ)) := by ring
      _ = ((p : ℤ) ^ 2 * (n : ℤ) * (n : ℤ)) * ((n - 1).choose k : ℤ) := by rw [habsZ]; ring
      _ = ((p : ℤ) ^ (2 * s + 2)) * ((n - 1).choose k : ℤ) := by rw [hp2]
  have hdvd_prod : ((p : ℤ) ^ (2 * s + 2)) ∣
      (((p * n).choose (p * k) : ℤ) - (n.choose k : ℤ)) * (∏ x ∈ unitBlock p k, (x : ℤ)) := by
    have hid : (((p * n).choose (p * k) : ℤ) - (n.choose k : ℤ)) *
        (∏ x ∈ unitBlock p k, (x : ℤ)) =
        (n.choose k : ℤ) * ((∏ x ∈ unitBlock p k, ((p : ℤ) * (n : ℤ) - (x : ℤ))) -
          (∏ x ∈ unitBlock p k, (x : ℤ))) := by
      have hm := choose_mul_unitBlock_eq p n k hp hkn
      linarith
    rw [hid]
    exact (dvd_mul_right ((p : ℤ) ^ (2 * s + 2)) ((n - 1).choose k : ℤ)).trans
      (habsorb ▸ hmul_diff)
  have hcop_nat : Nat.Coprime (p ^ (2 * s + 2)) (∏ x ∈ unitBlock p k, x) := by
    refine natCoprime_prod_right (unitBlock p k) id fun x hx => ?_
    have hnd : ¬ p ∣ x := (mem_filter.mp hx).2
    exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left (2 * s + 2)
  have hiscop : IsCoprime ((p : ℤ) ^ (2 * s + 2)) (∏ x ∈ unitBlock p k, (x : ℤ)) := by
    rw [← Nat.cast_pow, ← Nat.cast_prod]
    exact isCoprime_intCast_of_coprime hcop_nat
  exact hiscop.dvd_of_dvd_mul_right hdvd_prod

private lemma wWeight_mul_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (x : ℕ) :
    wWeight (p * x) = wWeight x := by
  have hnd3 : ¬ 3 ∣ p := fun h3 => by
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  have hcop3 : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr hnd3
  have hiff : (p * x) % 3 = 0 ↔ x % 3 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => hcop3.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h p⟩
  unfold wWeight
  by_cases hx : x % 3 = 0
  · rw [if_pos (hiff.mpr hx), if_pos hx]
  · rw [if_neg (mt hiff.mp hx), if_neg hx]

private lemma isCoprime_neg_one_pow (A : ℤ) (m : ℕ) : IsCoprime A ((-1 : ℤ) ^ m) := by
  induction m with
  | zero => exact isCoprime_one_right
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul_right isCoprime_one_right.neg_right

end OeisA2426PanSunProof

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p s hp h5
  open OeisA2426PanSunProof Eis Polynomial Finset in
  have main_step : OeisA2426.a (p ^ (s + 1)) ≡ OeisA2426.a (p ^ s) [MOD p ^ (2 * s + 2)] := by
    set n := p ^ s with hn
    have hps : p ^ (s + 1) = p * n := by rw [hn, pow_succ']
    rw [hps]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hsign : (-1 : ℤ) ^ (p * n) = (-1 : ℤ) ^ n := by
      rw [pow_mul, hp_odd.neg_one_pow]
    have hsum_pn := two_mul_sign_a_eq_sum (p * n)
    rw [hsign] at hsum_pn
    have hsum_n := two_mul_sign_a_eq_sum n
    have hsplit := (Finset.sum_filter_add_sum_filter_not (range (p * n + 1))
      (fun j => p ∣ j)
      (fun j => (((p * n).choose j : ℤ) ^ 2) * wWeight (p * n + j))).symm
    have hmult_eq :
        (∑ j ∈ (range (p * n + 1)).filter (fun j => p ∣ j),
            (((p * n).choose j : ℤ) ^ 2) * wWeight (p * n + j)) =
          ∑ k ∈ range (n + 1), (((p * n).choose (p * k) : ℤ) ^ 2) * wWeight (n + k) := by
      refine (sum_bij (fun k _ => p * k) ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [mem_filter, mem_range]
        rw [mem_range] at hk
        exact ⟨by nlinarith [hp.pos], dvd_mul_right p k⟩
      · intro k₁ _ k₂ _ heq
        exact Nat.mul_left_cancel hp.pos heq
      · intro j hj
        obtain ⟨hj_lt, ⟨k, rfl⟩⟩ := mem_filter.mp hj
        rw [mem_range] at hj_lt
        exact ⟨k, mem_range.mpr (by nlinarith [hp.pos]), rfl⟩
      · intro k _
        rw [show p * n + p * k = p * (n + k) by ring, wWeight_mul_prime hp h5]
    have hdvd_nonmult :
        ((p : ℤ) ^ (2 * s + 2)) ∣
          ∑ j ∈ (range (p * n + 1)).filter (fun j => ¬ p ∣ j),
            (((p * n).choose j : ℤ) ^ 2) * wWeight (p * n + j) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hnd : ¬ p ∣ j := (mem_filter.mp hj).2
      exact (choose_sq_dvd_of_not_dvd hp hnd).mul_right _
    have hdvd_mult_diff :
        ((p : ℤ) ^ (2 * s + 2)) ∣
          (∑ k ∈ range (n + 1), (((p * n).choose (p * k) : ℤ) ^ 2) * wWeight (n + k)) -
            (∑ k ∈ range (n + 1), ((n.choose k : ℤ) ^ 2) * wWeight (n + k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k hk => ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hdiff := choose_prime_pow_sub_dvd p s k hp (by omega) hkn
      have hsq_diff : ((p : ℤ) ^ (2 * s + 2)) ∣
          (((p * n).choose (p * k) : ℤ) ^ 2 - (n.choose k : ℤ) ^ 2) * wWeight (n + k) := by
        rw [show (((p * n).choose (p * k) : ℤ) ^ 2 - (n.choose k : ℤ) ^ 2) * wWeight (n + k) =
            (((p * n).choose (p * k) : ℤ) - (n.choose k : ℤ)) *
              ((((p * n).choose (p * k) : ℤ) + (n.choose k : ℤ)) * wWeight (n + k)) by ring]
        exact hdiff.mul_right _
      simpa [sub_mul] using hsq_diff
    have hdvd_two_diff :
        ((p : ℤ) ^ (2 * s + 2)) ∣
          ((OeisA2426.a (p * n) : ℤ) - (OeisA2426.a n : ℤ)) * (2 * (-1 : ℤ) ^ n) := by
      have heq : ((OeisA2426.a (p * n) : ℤ) - (OeisA2426.a n : ℤ)) * (2 * (-1 : ℤ) ^ n) =
          ((∑ k ∈ range (n + 1), (((p * n).choose (p * k) : ℤ) ^ 2) * wWeight (n + k)) -
            (∑ k ∈ range (n + 1), ((n.choose k : ℤ) ^ 2) * wWeight (n + k))) +
          (∑ j ∈ (range (p * n + 1)).filter (fun j => ¬ p ∣ j),
            (((p * n).choose j : ℤ) ^ 2) * wWeight (p * n + j)) := by
        have h1 : ((OeisA2426.a (p * n) : ℤ) - (OeisA2426.a n : ℤ)) * (2 * (-1 : ℤ) ^ n) =
            2 * ((-1 : ℤ) ^ n * (OeisA2426.a (p * n) : ℤ)) -
              2 * ((-1 : ℤ) ^ n * (OeisA2426.a n : ℤ)) := by ring
        rw [h1, hsum_pn, hsum_n, hsplit, hmult_eq]
        ring
      rw [heq]
      exact dvd_add hdvd_mult_diff hdvd_nonmult
    have hcop2_nat : Nat.Coprime (p ^ (2 * s + 2)) 2 :=
      (hp.coprime_iff_not_dvd.mpr
        (by intro h2; have := Nat.le_of_dvd (by decide) h2; omega)).pow_left _
    have hiscop2 : IsCoprime ((p : ℤ) ^ (2 * s + 2)) 2 := by
      rw [← Nat.cast_pow]
      exact isCoprime_intCast_of_coprime hcop2_nat
    have hiscop_factor : IsCoprime ((p : ℤ) ^ (2 * s + 2)) (2 * (-1 : ℤ) ^ n) :=
      hiscop2.mul_right (isCoprime_neg_one_pow _ n)
    have hdvd_diff : ((p : ℤ) ^ (2 * s + 2)) ∣ (OeisA2426.a (p * n) : ℤ) - (OeisA2426.a n : ℤ) :=
      hiscop_factor.dvd_of_dvd_mul_right hdvd_two_diff
    apply (Nat.modEq_iff_dvd).mpr
    rw [Nat.cast_pow]
    obtain ⟨c, hc⟩ := hdvd_diff
    exact ⟨-c, by linarith⟩
  exact main_step
