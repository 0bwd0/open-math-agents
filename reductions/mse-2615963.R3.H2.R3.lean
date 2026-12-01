import OMAReductions.R_mse_2615963_R3
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Recovering the largest factor in the signed Chebyshev congruence

Write a hypothetical counterexample as n = p m, with p its largest prime factor.
Fix the signs ε(q) of the primes dividing m. Modulo each q the equation
p (m/q) ≡ ε(q) gives p D ≡ 1, where D = ∑ ε(q) m/q.
Squarefreeness makes this a congruence modulo m. The two period alternatives
imply p (p-1) ∣ m-1 or p (p+1) ∣ m+1, respectively, so p < m.
Thus each sign subset determines exactly one integer to test as p.

For n ≡ 3 mod 4, multiplying the Jacobi symbols over all ordered pairs of
distinct prime factors gives an additional exclusion. The number of factors
congruent to 3 mod 4 must itself be 1 mod 4. The remaining two hypotheses
are divisor tests indexed by the cofactor and the signs on its prime factors.
For support sizes up to 650, the signed cofactor sum is exactly one and
the support is odd. A counterexample divisible by three requires more than 5421 distinct prime factors.
For n ≡ 11 modulo 12, a wheel sieve bounds the signed cofactor quotient
and constrains the factor count modulo 144 without a size restriction.
The reciprocal estimate screens both signs against
both periods of the six primes from 3 to 17. The integrality and parity lemmas follow @e-zl.

Source: https://math.stackexchange.com/questions/2615963
Credit: @Oceanswave
-/
namespace ChebyshevSupport

open Finset
private def tiny : Finset ℕ := {3,5,7,11,13,17}
private def period (pos : Bool) (p : ℕ) := if pos then p-1 else p+1
private def allowed (M : Finset ℕ) (pos : Bool) (p : ℕ) : Bool :=
  decide ((p ∈ tiny → p ∈ M) ∧ ∀ q ∈ M, ¬(q ∣ period pos p ∨ period (!pos) q ∣ period pos p))
private def weight (M : Finset ℕ) (pos : Bool) (p : ℕ) :=
  if allowed M pos p then 100000000/p+1-20326 else 0
private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919]

private def mass (M : Finset ℕ) (pos : Bool) : ℕ := (primes.map (weight M pos)).sum



private def wheel : ℕ := 557940830126698960967415390
private def screened (p : ℕ) : Bool :=
  if p≤72 then decide (Nat.Prime p ∧ p≠2) else decide (p.gcd wheel=1)
theorem pass_prime {p : ℕ} (hp : p.Prime) (notTwo : p ≠ 2) : screened p = true := by
  by_cases le : p≤72
  · simp [screened,le,hp,notTwo]
  · have fact : wheel ∣ Nat.factorial 72 := by decide +kernel
    have co := (hp.coprime_factorial_of_lt (by omega : 72<p)).coprime_dvd_right fact
    simpa only [screened,if_neg le,decide_eq_true_eq] using co
private def sieve (lo k : ℕ) := (List.range' lo k).filter (screened)
private theorem join (lo k : ℕ) : sieve 0 (lo+k) = sieve 0 lo ++ sieve lo k := by
  unfold sieve
  rw [← List.filter_append]
  exact congrArg (List.filter screened) (by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s := 0) (m := lo) (n := k)).symm)
private def block0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
set_option maxHeartbeats 0 in
private theorem sieve0 : sieve 0 60 = block0 := by decide +kernel
private def pref0 := block0
private theorem total0 : sieve 0 60 = pref0 := sieve0
private def block1 : List ℕ := [61,67,71,73,79,83,89,97,101,103,107,109,113]
set_option maxHeartbeats 0 in
private theorem sieve1 : sieve 60 60 = block1 := by decide +kernel
private def pref1 := pref0 ++ block1
private theorem total1 : sieve 0 120 = pref1 := by
  rw [show 120 = 60+60 by decide,join,total0,sieve1]
  rfl
private def block2 : List ℕ := [127,131,137,139,149,151,157,163,167,173,179]
set_option maxHeartbeats 0 in
private theorem sieve2 : sieve 120 60 = block2 := by decide +kernel
private def pref2 := pref1 ++ block2
private theorem total2 : sieve 0 180 = pref2 := by
  rw [show 180 = 120+60 by decide,join,total1,sieve2]
  rfl
private def block3 : List ℕ := [181,191,193,197,199,211,223,227,229,233,239]
set_option maxHeartbeats 0 in
private theorem sieve3 : sieve 180 60 = block3 := by decide +kernel
private def pref3 := pref2 ++ block3
private theorem total3 : sieve 0 240 = pref3 := by
  rw [show 240 = 180+60 by decide,join,total2,sieve3]
  rfl
private def block4 : List ℕ := [241,251,257,263,269,271,277,281,283,293]
set_option maxHeartbeats 0 in
private theorem sieve4 : sieve 240 60 = block4 := by decide +kernel
private def pref4 := pref3 ++ block4
private theorem total4 : sieve 0 300 = pref4 := by
  rw [show 300 = 240+60 by decide,join,total3,sieve4]
  rfl
private def block5 : List ℕ := [307,311,313,317,331,337,347,349,353,359]
set_option maxHeartbeats 0 in
private theorem sieve5 : sieve 300 60 = block5 := by decide +kernel
private def pref5 := pref4 ++ block5
private theorem total5 : sieve 0 360 = pref5 := by
  rw [show 360 = 300+60 by decide,join,total4,sieve5]
  rfl
private def block6 : List ℕ := [367,373,379,383,389,397,401,409,419]
set_option maxHeartbeats 0 in
private theorem sieve6 : sieve 360 60 = block6 := by decide +kernel
private def pref6 := pref5 ++ block6
private theorem total6 : sieve 0 420 = pref6 := by
  rw [show 420 = 360+60 by decide,join,total5,sieve6]
  rfl
private def block7 : List ℕ := [421,431,433,439,443,449,457,461,463,467,479]
set_option maxHeartbeats 0 in
private theorem sieve7 : sieve 420 60 = block7 := by decide +kernel
private def pref7 := pref6 ++ block7
private theorem total7 : sieve 0 480 = pref7 := by
  rw [show 480 = 420+60 by decide,join,total6,sieve7]
  rfl
private def block8 : List ℕ := [487,491,499,503,509,521,523]
set_option maxHeartbeats 0 in
private theorem sieve8 : sieve 480 60 = block8 := by decide +kernel
private def pref8 := pref7 ++ block8
private theorem total8 : sieve 0 540 = pref8 := by
  rw [show 540 = 480+60 by decide,join,total7,sieve8]
  rfl
private def block9 : List ℕ := [541,547,557,563,569,571,577,587,593,599]
set_option maxHeartbeats 0 in
private theorem sieve9 : sieve 540 60 = block9 := by decide +kernel
private def pref9 := pref8 ++ block9
private theorem total9 : sieve 0 600 = pref9 := by
  rw [show 600 = 540+60 by decide,join,total8,sieve9]
  rfl
private def block10 : List ℕ := [601,607,613,617,619,631,641,643,647,653,659]
set_option maxHeartbeats 0 in
private theorem sieve10 : sieve 600 60 = block10 := by decide +kernel
private def pref10 := pref9 ++ block10
private theorem total10 : sieve 0 660 = pref10 := by
  rw [show 660 = 600+60 by decide,join,total9,sieve10]
  rfl
private def block11 : List ℕ := [661,673,677,683,691,701,709,719]
set_option maxHeartbeats 0 in
private theorem sieve11 : sieve 660 60 = block11 := by decide +kernel
private def pref11 := pref10 ++ block11
private theorem total11 : sieve 0 720 = pref11 := by
  rw [show 720 = 660+60 by decide,join,total10,sieve11]
  rfl
private def block12 : List ℕ := [727,733,739,743,751,757,761,769,773]
set_option maxHeartbeats 0 in
private theorem sieve12 : sieve 720 60 = block12 := by decide +kernel
private def pref12 := pref11 ++ block12
private theorem total12 : sieve 0 780 = pref12 := by
  rw [show 780 = 720+60 by decide,join,total11,sieve12]
  rfl
private def block13 : List ℕ := [787,797,809,811,821,823,827,829,839]
set_option maxHeartbeats 0 in
private theorem sieve13 : sieve 780 60 = block13 := by decide +kernel
private def pref13 := pref12 ++ block13
private theorem total13 : sieve 0 840 = pref13 := by
  rw [show 840 = 780+60 by decide,join,total12,sieve13]
  rfl
private def block14 : List ℕ := [853,857,859,863,877,881,883,887]
set_option maxHeartbeats 0 in
private theorem sieve14 : sieve 840 60 = block14 := by decide +kernel
private def pref14 := pref13 ++ block14
private theorem total14 : sieve 0 900 = pref14 := by
  rw [show 900 = 840+60 by decide,join,total13,sieve14]
  rfl
private def block15 : List ℕ := [907,911,919,929,937,941,947,953]
set_option maxHeartbeats 0 in
private theorem sieve15 : sieve 900 60 = block15 := by decide +kernel
private def pref15 := pref14 ++ block15
private theorem total15 : sieve 0 960 = pref15 := by
  rw [show 960 = 900+60 by decide,join,total14,sieve15]
  rfl
private def block16 : List ℕ := [967,971,977,983,991,997,1009,1013,1019]
set_option maxHeartbeats 0 in
private theorem sieve16 : sieve 960 60 = block16 := by decide +kernel
private def pref16 := pref15 ++ block16
private theorem total16 : sieve 0 1020 = pref16 := by
  rw [show 1020 = 960+60 by decide,join,total15,sieve16]
  rfl
private def block17 : List ℕ := [1021,1031,1033,1039,1049,1051,1061,1063,1069]
set_option maxHeartbeats 0 in
private theorem sieve17 : sieve 1020 60 = block17 := by decide +kernel
private def pref17 := pref16 ++ block17
private theorem total17 : sieve 0 1080 = pref17 := by
  rw [show 1080 = 1020+60 by decide,join,total16,sieve17]
  rfl
private def block18 : List ℕ := [1087,1091,1093,1097,1103,1109,1117,1123,1129]
set_option maxHeartbeats 0 in
private theorem sieve18 : sieve 1080 60 = block18 := by decide +kernel
private def pref18 := pref17 ++ block18
private theorem total18 : sieve 0 1140 = pref18 := by
  rw [show 1140 = 1080+60 by decide,join,total17,sieve18]
  rfl
private def block19 : List ℕ := [1151,1153,1163,1171,1181,1187,1193]
set_option maxHeartbeats 0 in
private theorem sieve19 : sieve 1140 60 = block19 := by decide +kernel
private def pref19 := pref18 ++ block19
private theorem total19 : sieve 0 1200 = pref19 := by
  rw [show 1200 = 1140+60 by decide,join,total18,sieve19]
  rfl
private def block20 : List ℕ := [1201,1213,1217,1223,1229,1231,1237,1249,1259]
set_option maxHeartbeats 0 in
private theorem sieve20 : sieve 1200 60 = block20 := by decide +kernel
private def pref20 := pref19 ++ block20
private theorem total20 : sieve 0 1260 = pref20 := by
  rw [show 1260 = 1200+60 by decide,join,total19,sieve20]
  rfl
private def block21 : List ℕ := [1277,1279,1283,1289,1291,1297,1301,1303,1307,1319]
set_option maxHeartbeats 0 in
private theorem sieve21 : sieve 1260 60 = block21 := by decide +kernel
private def pref21 := pref20 ++ block21
private theorem total21 : sieve 0 1320 = pref21 := by
  rw [show 1320 = 1260+60 by decide,join,total20,sieve21]
  rfl
private def block22 : List ℕ := [1321,1327,1361,1367,1373]
set_option maxHeartbeats 0 in
private theorem sieve22 : sieve 1320 60 = block22 := by decide +kernel
private def pref22 := pref21 ++ block22
private theorem total22 : sieve 0 1380 = pref22 := by
  rw [show 1380 = 1320+60 by decide,join,total21,sieve22]
  rfl
private def block23 : List ℕ := [1381,1399,1409,1423,1427,1429,1433,1439]
set_option maxHeartbeats 0 in
private theorem sieve23 : sieve 1380 60 = block23 := by decide +kernel
private def pref23 := pref22 ++ block23
private theorem total23 : sieve 0 1440 = pref23 := by
  rw [show 1440 = 1380+60 by decide,join,total22,sieve23]
  rfl
private def block24 : List ℕ := [1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499]
set_option maxHeartbeats 0 in
private theorem sieve24 : sieve 1440 60 = block24 := by decide +kernel
private def pref24 := pref23 ++ block24
private theorem total24 : sieve 0 1500 = pref24 := by
  rw [show 1500 = 1440+60 by decide,join,total23,sieve24]
  rfl
private def block25 : List ℕ := [1511,1523,1531,1543,1549,1553,1559]
set_option maxHeartbeats 0 in
private theorem sieve25 : sieve 1500 60 = block25 := by decide +kernel
private def pref25 := pref24 ++ block25
private theorem total25 : sieve 0 1560 = pref25 := by
  rw [show 1560 = 1500+60 by decide,join,total24,sieve25]
  rfl
private def block26 : List ℕ := [1567,1571,1579,1583,1597,1601,1607,1609,1613,1619]
set_option maxHeartbeats 0 in
private theorem sieve26 : sieve 1560 60 = block26 := by decide +kernel
private def pref26 := pref25 ++ block26
private theorem total26 : sieve 0 1620 = pref26 := by
  rw [show 1620 = 1560+60 by decide,join,total25,sieve26]
  rfl
private def block27 : List ℕ := [1621,1627,1637,1657,1663,1667,1669]
set_option maxHeartbeats 0 in
private theorem sieve27 : sieve 1620 60 = block27 := by decide +kernel
private def pref27 := pref26 ++ block27
private theorem total27 : sieve 0 1680 = pref27 := by
  rw [show 1680 = 1620+60 by decide,join,total26,sieve27]
  rfl
private def block28 : List ℕ := [1693,1697,1699,1709,1721,1723,1733]
set_option maxHeartbeats 0 in
private theorem sieve28 : sieve 1680 60 = block28 := by decide +kernel
private def pref28 := pref27 ++ block28
private theorem total28 : sieve 0 1740 = pref28 := by
  rw [show 1740 = 1680+60 by decide,join,total27,sieve28]
  rfl
private def block29 : List ℕ := [1741,1747,1753,1759,1777,1783,1787,1789]
set_option maxHeartbeats 0 in
private theorem sieve29 : sieve 1740 60 = block29 := by decide +kernel
private def pref29 := pref28 ++ block29
private theorem total29 : sieve 0 1800 = pref29 := by
  rw [show 1800 = 1740+60 by decide,join,total28,sieve29]
  rfl
private def block30 : List ℕ := [1801,1811,1823,1831,1847]
set_option maxHeartbeats 0 in
private theorem sieve30 : sieve 1800 60 = block30 := by decide +kernel
private def pref30 := pref29 ++ block30
private theorem total30 : sieve 0 1860 = pref30 := by
  rw [show 1860 = 1800+60 by decide,join,total29,sieve30]
  rfl
private def block31 : List ℕ := [1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
set_option maxHeartbeats 0 in
private theorem sieve31 : sieve 1860 60 = block31 := by decide +kernel
private def pref31 := pref30 ++ block31
private theorem total31 : sieve 0 1920 = pref31 := by
  rw [show 1920 = 1860+60 by decide,join,total30,sieve31]
  rfl
private def block32 : List ℕ := [1931,1933,1949,1951,1973,1979]
set_option maxHeartbeats 0 in
private theorem sieve32 : sieve 1920 60 = block32 := by decide +kernel
private def pref32 := pref31 ++ block32
private theorem total32 : sieve 0 1980 = pref32 := by
  rw [show 1980 = 1920+60 by decide,join,total31,sieve32]
  rfl
private def block33 : List ℕ := [1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
set_option maxHeartbeats 0 in
private theorem sieve33 : sieve 1980 60 = block33 := by decide +kernel
private def pref33 := pref32 ++ block33
private theorem total33 : sieve 0 2040 = pref33 := by
  rw [show 2040 = 1980+60 by decide,join,total32,sieve33]
  rfl
private def block34 : List ℕ := [2053,2063,2069,2081,2083,2087,2089,2099]
set_option maxHeartbeats 0 in
private theorem sieve34 : sieve 2040 60 = block34 := by decide +kernel
private def pref34 := pref33 ++ block34
private theorem total34 : sieve 0 2100 = pref34 := by
  rw [show 2100 = 2040+60 by decide,join,total33,sieve34]
  rfl
private def block35 : List ℕ := [2111,2113,2129,2131,2137,2141,2143,2153]
set_option maxHeartbeats 0 in
private theorem sieve35 : sieve 2100 60 = block35 := by decide +kernel
private def pref35 := pref34 ++ block35
private theorem total35 : sieve 0 2160 = pref35 := by
  rw [show 2160 = 2100+60 by decide,join,total34,sieve35]
  rfl
private def block36 : List ℕ := [2161,2179,2203,2207,2213]
set_option maxHeartbeats 0 in
private theorem sieve36 : sieve 2160 60 = block36 := by decide +kernel
private def pref36 := pref35 ++ block36
private theorem total36 : sieve 0 2220 = pref36 := by
  rw [show 2220 = 2160+60 by decide,join,total35,sieve36]
  rfl
private def block37 : List ℕ := [2221,2237,2239,2243,2251,2267,2269,2273]
set_option maxHeartbeats 0 in
private theorem sieve37 : sieve 2220 60 = block37 := by decide +kernel
private def pref37 := pref36 ++ block37
private theorem total37 : sieve 0 2280 = pref37 := by
  rw [show 2280 = 2220+60 by decide,join,total36,sieve37]
  rfl
private def block38 : List ℕ := [2281,2287,2293,2297,2309,2311,2333,2339]
set_option maxHeartbeats 0 in
private theorem sieve38 : sieve 2280 60 = block38 := by decide +kernel
private def pref38 := pref37 ++ block38
private theorem total38 : sieve 0 2340 = pref38 := by
  rw [show 2340 = 2280+60 by decide,join,total37,sieve38]
  rfl
private def block39 : List ℕ := [2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399]
set_option maxHeartbeats 0 in
private theorem sieve39 : sieve 2340 60 = block39 := by decide +kernel
private def pref39 := pref38 ++ block39
private theorem total39 : sieve 0 2400 = pref39 := by
  rw [show 2400 = 2340+60 by decide,join,total38,sieve39]
  rfl
private def block40 : List ℕ := [2411,2417,2423,2437,2441,2447,2459]
set_option maxHeartbeats 0 in
private theorem sieve40 : sieve 2400 60 = block40 := by decide +kernel
private def pref40 := pref39 ++ block40
private theorem total40 : sieve 0 2460 = pref40 := by
  rw [show 2460 = 2400+60 by decide,join,total39,sieve40]
  rfl
private def block41 : List ℕ := [2467,2473,2477,2503]
set_option maxHeartbeats 0 in
private theorem sieve41 : sieve 2460 60 = block41 := by decide +kernel
private def pref41 := pref40 ++ block41
private theorem total41 : sieve 0 2520 = pref41 := by
  rw [show 2520 = 2460+60 by decide,join,total40,sieve41]
  rfl
private def block42 : List ℕ := [2521,2531,2539,2543,2549,2551,2557,2579]
set_option maxHeartbeats 0 in
private theorem sieve42 : sieve 2520 60 = block42 := by decide +kernel
private def pref42 := pref41 ++ block42
private theorem total42 : sieve 0 2580 = pref42 := by
  rw [show 2580 = 2520+60 by decide,join,total41,sieve42]
  rfl
private def block43 : List ℕ := [2591,2593,2609,2617,2621,2633]
set_option maxHeartbeats 0 in
private theorem sieve43 : sieve 2580 60 = block43 := by decide +kernel
private def pref43 := pref42 ++ block43
private theorem total43 : sieve 0 2640 = pref43 := by
  rw [show 2640 = 2580+60 by decide,join,total42,sieve43]
  rfl
private def block44 : List ℕ := [2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699]
set_option maxHeartbeats 0 in
private theorem sieve44 : sieve 2640 60 = block44 := by decide +kernel
private def pref44 := pref43 ++ block44
private theorem total44 : sieve 0 2700 = pref44 := by
  rw [show 2700 = 2640+60 by decide,join,total43,sieve44]
  rfl
private def block45 : List ℕ := [2707,2711,2713,2719,2729,2731,2741,2749,2753]
set_option maxHeartbeats 0 in
private theorem sieve45 : sieve 2700 60 = block45 := by decide +kernel
private def pref45 := pref44 ++ block45
private theorem total45 : sieve 0 2760 = pref45 := by
  rw [show 2760 = 2700+60 by decide,join,total44,sieve45]
  rfl
private def block46 : List ℕ := [2767,2777,2789,2791,2797,2801,2803,2819]
set_option maxHeartbeats 0 in
private theorem sieve46 : sieve 2760 60 = block46 := by decide +kernel
private def pref46 := pref45 ++ block46
private theorem total46 : sieve 0 2820 = pref46 := by
  rw [show 2820 = 2760+60 by decide,join,total45,sieve46]
  rfl
private def block47 : List ℕ := [2833,2837,2843,2851,2857,2861,2879]
set_option maxHeartbeats 0 in
private theorem sieve47 : sieve 2820 60 = block47 := by decide +kernel
private def pref47 := pref46 ++ block47
private theorem total47 : sieve 0 2880 = pref47 := by
  rw [show 2880 = 2820+60 by decide,join,total46,sieve47]
  rfl
private def block48 : List ℕ := [2887,2897,2903,2909,2917,2927,2939]
set_option maxHeartbeats 0 in
private theorem sieve48 : sieve 2880 60 = block48 := by decide +kernel
private def pref48 := pref47 ++ block48
private theorem total48 : sieve 0 2940 = pref48 := by
  rw [show 2940 = 2880+60 by decide,join,total47,sieve48]
  rfl
private def block49 : List ℕ := [2953,2957,2963,2969,2971,2999]
set_option maxHeartbeats 0 in
private theorem sieve49 : sieve 2940 60 = block49 := by decide +kernel
private def pref49 := pref48 ++ block49
private theorem total49 : sieve 0 3000 = pref49 := by
  rw [show 3000 = 2940+60 by decide,join,total48,sieve49]
  rfl
private def block50 : List ℕ := [3001,3011,3019,3023,3037,3041,3049]
set_option maxHeartbeats 0 in
private theorem sieve50 : sieve 3000 60 = block50 := by decide +kernel
private def pref50 := pref49 ++ block50
private theorem total50 : sieve 0 3060 = pref50 := by
  rw [show 3060 = 3000+60 by decide,join,total49,sieve50]
  rfl
private def block51 : List ℕ := [3061,3067,3079,3083,3089,3109,3119]
set_option maxHeartbeats 0 in
private theorem sieve51 : sieve 3060 60 = block51 := by decide +kernel
private def pref51 := pref50 ++ block51
private theorem total51 : sieve 0 3120 = pref51 := by
  rw [show 3120 = 3060+60 by decide,join,total50,sieve51]
  rfl
private def block52 : List ℕ := [3121,3137,3163,3167,3169]
set_option maxHeartbeats 0 in
private theorem sieve52 : sieve 3120 60 = block52 := by decide +kernel
private def pref52 := pref51 ++ block52
private theorem total52 : sieve 0 3180 = pref52 := by
  rw [show 3180 = 3120+60 by decide,join,total51,sieve52]
  rfl
private def block53 : List ℕ := [3181,3187,3191,3203,3209,3217,3221,3229]
set_option maxHeartbeats 0 in
private theorem sieve53 : sieve 3180 60 = block53 := by decide +kernel
private def pref53 := pref52 ++ block53
private theorem total53 : sieve 0 3240 = pref53 := by
  rw [show 3240 = 3180+60 by decide,join,total52,sieve53]
  rfl
private def block54 : List ℕ := [3251,3253,3257,3259,3271,3299]
set_option maxHeartbeats 0 in
private theorem sieve54 : sieve 3240 60 = block54 := by decide +kernel
private def pref54 := pref53 ++ block54
private theorem total54 : sieve 0 3300 = pref54 := by
  rw [show 3300 = 3240+60 by decide,join,total53,sieve54]
  rfl
private def block55 : List ℕ := [3301,3307,3313,3319,3323,3329,3331,3343,3347,3359]
set_option maxHeartbeats 0 in
private theorem sieve55 : sieve 3300 60 = block55 := by decide +kernel
private def pref55 := pref54 ++ block55
private theorem total55 : sieve 0 3360 = pref55 := by
  rw [show 3360 = 3300+60 by decide,join,total54,sieve55]
  rfl
private def block56 : List ℕ := [3361,3371,3373,3389,3391,3407,3413]
set_option maxHeartbeats 0 in
private theorem sieve56 : sieve 3360 60 = block56 := by decide +kernel
private def pref56 := pref55 ++ block56
private theorem total56 : sieve 0 3420 = pref56 := by
  rw [show 3420 = 3360+60 by decide,join,total55,sieve56]
  rfl
private def block57 : List ℕ := [3433,3449,3457,3461,3463,3467,3469]
set_option maxHeartbeats 0 in
private theorem sieve57 : sieve 3420 60 = block57 := by decide +kernel
private def pref57 := pref56 ++ block57
private theorem total57 : sieve 0 3480 = pref57 := by
  rw [show 3480 = 3420+60 by decide,join,total56,sieve57]
  rfl
private def block58 : List ℕ := [3491,3499,3511,3517,3527,3529,3533,3539]
set_option maxHeartbeats 0 in
private theorem sieve58 : sieve 3480 60 = block58 := by decide +kernel
private def pref58 := pref57 ++ block58
private theorem total58 : sieve 0 3540 = pref58 := by
  rw [show 3540 = 3480+60 by decide,join,total57,sieve58]
  rfl
private def block59 : List ℕ := [3541,3547,3557,3559,3571,3581,3583,3593]
set_option maxHeartbeats 0 in
private theorem sieve59 : sieve 3540 60 = block59 := by decide +kernel
private def pref59 := pref58 ++ block59
private theorem total59 : sieve 0 3600 = pref59 := by
  rw [show 3600 = 3540+60 by decide,join,total58,sieve59]
  rfl
private def block60 : List ℕ := [3607,3613,3617,3623,3631,3637,3643,3659]
set_option maxHeartbeats 0 in
private theorem sieve60 : sieve 3600 60 = block60 := by decide +kernel
private def pref60 := pref59 ++ block60
private theorem total60 : sieve 0 3660 = pref60 := by
  rw [show 3660 = 3600+60 by decide,join,total59,sieve60]
  rfl
private def block61 : List ℕ := [3671,3673,3677,3691,3697,3701,3709,3719]
set_option maxHeartbeats 0 in
private theorem sieve61 : sieve 3660 60 = block61 := by decide +kernel
private def pref61 := pref60 ++ block61
private theorem total61 : sieve 0 3720 = pref61 := by
  rw [show 3720 = 3660+60 by decide,join,total60,sieve61]
  rfl
private def block62 : List ℕ := [3727,3733,3739,3761,3767,3769,3779]
set_option maxHeartbeats 0 in
private theorem sieve62 : sieve 3720 60 = block62 := by decide +kernel
private def pref62 := pref61 ++ block62
private theorem total62 : sieve 0 3780 = pref62 := by
  rw [show 3780 = 3720+60 by decide,join,total61,sieve62]
  rfl
private def block63 : List ℕ := [3793,3797,3803,3821,3823,3833]
set_option maxHeartbeats 0 in
private theorem sieve63 : sieve 3780 60 = block63 := by decide +kernel
private def pref63 := pref62 ++ block63
private theorem total63 : sieve 0 3840 = pref63 := by
  rw [show 3840 = 3780+60 by decide,join,total62,sieve63]
  rfl
private def block64 : List ℕ := [3847,3851,3853,3863,3877,3881,3889]
set_option maxHeartbeats 0 in
private theorem sieve64 : sieve 3840 60 = block64 := by decide +kernel
private def pref64 := pref63 ++ block64
private theorem total64 : sieve 0 3900 = pref64 := by
  rw [show 3900 = 3840+60 by decide,join,total63,sieve64]
  rfl
private def block65 : List ℕ := [3907,3911,3917,3919,3923,3929,3931,3943,3947]
set_option maxHeartbeats 0 in
private theorem sieve65 : sieve 3900 60 = block65 := by decide +kernel
private def pref65 := pref64 ++ block65
private theorem total65 : sieve 0 3960 = pref65 := by
  rw [show 3960 = 3900+60 by decide,join,total64,sieve65]
  rfl
private def block66 : List ℕ := [3967,3989,4001,4003,4007,4013,4019]
set_option maxHeartbeats 0 in
private theorem sieve66 : sieve 3960 60 = block66 := by decide +kernel
private def pref66 := pref65 ++ block66
private theorem total66 : sieve 0 4020 = pref66 := by
  rw [show 4020 = 3960+60 by decide,join,total65,sieve66]
  rfl
private def block67 : List ℕ := [4021,4027,4049,4051,4057,4073,4079]
set_option maxHeartbeats 0 in
private theorem sieve67 : sieve 4020 60 = block67 := by decide +kernel
private def pref67 := pref66 ++ block67
private theorem total67 : sieve 0 4080 = pref67 := by
  rw [show 4080 = 4020+60 by decide,join,total66,sieve67]
  rfl
private def block68 : List ℕ := [4091,4093,4099,4111,4127,4129,4133,4139]
set_option maxHeartbeats 0 in
private theorem sieve68 : sieve 4080 60 = block68 := by decide +kernel
private def pref68 := pref67 ++ block68
private theorem total68 : sieve 0 4140 = pref68 := by
  rw [show 4140 = 4080+60 by decide,join,total67,sieve68]
  rfl
private def block69 : List ℕ := [4153,4157,4159,4177]
set_option maxHeartbeats 0 in
private theorem sieve69 : sieve 4140 60 = block69 := by decide +kernel
private def pref69 := pref68 ++ block69
private theorem total69 : sieve 0 4200 = pref69 := by
  rw [show 4200 = 4140+60 by decide,join,total68,sieve69]
  rfl
private def block70 : List ℕ := [4201,4211,4217,4219,4229,4231,4241,4243,4253,4259]
set_option maxHeartbeats 0 in
private theorem sieve70 : sieve 4200 60 = block70 := by decide +kernel
private def pref70 := pref69 ++ block70
private theorem total70 : sieve 0 4260 = pref70 := by
  rw [show 4260 = 4200+60 by decide,join,total69,sieve70]
  rfl
private def block71 : List ℕ := [4261,4271,4273,4283,4289,4297]
set_option maxHeartbeats 0 in
private theorem sieve71 : sieve 4260 60 = block71 := by decide +kernel
private def pref71 := pref70 ++ block71
private theorem total71 : sieve 0 4320 = pref71 := by
  rw [show 4320 = 4260+60 by decide,join,total70,sieve71]
  rfl
private def block72 : List ℕ := [4327,4337,4339,4349,4357,4363,4373]
set_option maxHeartbeats 0 in
private theorem sieve72 : sieve 4320 60 = block72 := by decide +kernel
private def pref72 := pref71 ++ block72
private theorem total72 : sieve 0 4380 = pref72 := by
  rw [show 4380 = 4320+60 by decide,join,total71,sieve72]
  rfl
private def block73 : List ℕ := [4391,4397,4409,4421,4423]
set_option maxHeartbeats 0 in
private theorem sieve73 : sieve 4380 60 = block73 := by decide +kernel
private def pref73 := pref72 ++ block73
private theorem total73 : sieve 0 4440 = pref73 := by
  rw [show 4440 = 4380+60 by decide,join,total72,sieve73]
  rfl
private def block74 : List ℕ := [4441,4447,4451,4457,4463,4481,4483,4493]
set_option maxHeartbeats 0 in
private theorem sieve74 : sieve 4440 60 = block74 := by decide +kernel
private def pref74 := pref73 ++ block74
private theorem total74 : sieve 0 4500 = pref74 := by
  rw [show 4500 = 4440+60 by decide,join,total73,sieve74]
  rfl
private def block75 : List ℕ := [4507,4513,4517,4519,4523,4547,4549]
set_option maxHeartbeats 0 in
private theorem sieve75 : sieve 4500 60 = block75 := by decide +kernel
private def pref75 := pref74 ++ block75
private theorem total75 : sieve 0 4560 = pref75 := by
  rw [show 4560 = 4500+60 by decide,join,total74,sieve75]
  rfl
private def block76 : List ℕ := [4561,4567,4583,4591,4597,4603]
set_option maxHeartbeats 0 in
private theorem sieve76 : sieve 4560 60 = block76 := by decide +kernel
private def pref76 := pref75 ++ block76
private theorem total76 : sieve 0 4620 = pref76 := by
  rw [show 4620 = 4560+60 by decide,join,total75,sieve76]
  rfl
private def block77 : List ℕ := [4621,4637,4639,4643,4649,4651,4657,4663,4673,4679]
set_option maxHeartbeats 0 in
private theorem sieve77 : sieve 4620 60 = block77 := by decide +kernel
private def pref77 := pref76 ++ block77
private theorem total77 : sieve 0 4680 = pref77 := by
  rw [show 4680 = 4620+60 by decide,join,total76,sieve77]
  rfl
private def block78 : List ℕ := [4691,4703,4721,4723,4729,4733]
set_option maxHeartbeats 0 in
private theorem sieve78 : sieve 4680 60 = block78 := by decide +kernel
private def pref78 := pref77 ++ block78
private theorem total78 : sieve 0 4740 = pref78 := by
  rw [show 4740 = 4680+60 by decide,join,total77,sieve78]
  rfl
private def block79 : List ℕ := [4751,4759,4783,4787,4789,4793,4799]
set_option maxHeartbeats 0 in
private theorem sieve79 : sieve 4740 60 = block79 := by decide +kernel
private def pref79 := pref78 ++ block79
private theorem total79 : sieve 0 4800 = pref79 := by
  rw [show 4800 = 4740+60 by decide,join,total78,sieve79]
  rfl
private def block80 : List ℕ := [4801,4813,4817,4831]
set_option maxHeartbeats 0 in
private theorem sieve80 : sieve 4800 60 = block80 := by decide +kernel
private def pref80 := pref79 ++ block80
private theorem total80 : sieve 0 4860 = pref80 := by
  rw [show 4860 = 4800+60 by decide,join,total79,sieve80]
  rfl
private def block81 : List ℕ := [4861,4871,4877,4889,4903,4909,4919]
set_option maxHeartbeats 0 in
private theorem sieve81 : sieve 4860 60 = block81 := by decide +kernel
private def pref81 := pref80 ++ block81
private theorem total81 : sieve 0 4920 = pref81 := by
  rw [show 4920 = 4860+60 by decide,join,total80,sieve81]
  rfl
set_option maxRecDepth 100000 in
theorem table_exact : ((List.range 4920).filter screened) = primes := by
  rw [List.range_eq_range']
  exact total81

open Finset
private def smallList : List ℕ := [3,5,7,11,13,17]
private def key (pos : Bool) (p : ℕ) : ℕ × List ℕ :=
  (if p ∈ tiny then p else 0, smallList.filter (fun q => decide (q ∣ period pos p ∨ period (!pos) q ∣ period pos p)))
private def accepts (M : Finset ℕ) (k : ℕ × List ℕ) : Bool :=
  decide (k.1=0 ∨ k.1∈M) && k.2.all (fun q => decide (q∉M))

private theorem key_ok (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) {p : ℕ} (np : p ≠ 0) :
    accepts M (key pos p) = allowed M pos p := by
  have small (x : ℕ) : x∈smallList ↔ x∈tiny := by simp [smallList,tiny]
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,key,allowed,Bool.and_eq_true,List.all_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,avoid⟩
    refine ⟨fun hp => ?_,fun q hq dv => avoid q ⟨(small q).mpr (sub hq),dv⟩ hq⟩
    simpa [hp,np] using mem
  · rintro ⟨mem,avoid⟩
    refine ⟨?_,fun q h hq => avoid q hq h.2⟩
    by_cases hp : p∈tiny <;> simp [hp,mem]

private abbrev Row := (ℕ × List ℕ) × ℕ
private def row (pos : Bool) (p : ℕ) : Row := (key pos p, 100000000/p+1-20326)
private def value (M : Finset ℕ) (r : Row) : ℕ := if accepts M r.1 then r.2 else 0

private def addRow (r : Row) : List Row → List Row
  | [] => [r]
  | a :: xs => if r.1 = a.1 then (a.1,r.2 + a.2) :: xs else a :: addRow r xs
private def compress : List Row → List Row
  | [] => []
  | r :: xs => addRow r (compress xs)

private theorem add_value (M : Finset ℕ) (r : Row) (L : List Row) :
    ((addRow r L).map (value M)).sum = value M r + (L.map (value M)).sum := by
  induction L with
  | nil => simp [addRow]
  | cons a xs ih =>
    by_cases h : r.1=a.1
    · by_cases yes : accepts M a.1 <;> simp [addRow,h,value,yes,Nat.add_assoc]
    · simp [addRow,h,ih,Nat.add_left_comm]
private theorem compressed_value (M : Finset ℕ) (L : List Row) :
    ((compress L).map (value M)).sum = (L.map (value M)).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih => simp [compress,add_value,ih]

private theorem no_zero : 0 ∉ primes := by decide +kernel

private theorem compressed_mass (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) :
    mass M pos = ((compress (primes.map (row pos))).map (value M)).sum := by
  rw [compressed_value,List.map_map]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro p hp
  have np : p≠0 := fun h => no_zero (h ▸ hp)
  simp [value,row,weight,key_ok M sub pos np]
private def minus : List Row := [((0,[3,5,7,11,13]),5101030),((0,[3,5,11]),11858900),((0,[3,5]),4386149),((0,[3,5,7,11]),8232691),((0,[3,7]),13231861),((0,[3,5,7,13]),12894529),((0,[3,11,13,17]),246),((0,[3,5,17]),7040482),((0,[3,7,11]),959081),((0,[3]),10140038),((0,[3,5,7,11,13,17]),1028753),((0,[3,7,17]),1063564),((0,[3,5,13,17]),133314),((0,[3,5,7,11,17]),286168),((0,[3,5,7,13,17]),3825807),((0,[3,17]),247598),((0,[3,5,11,17]),1452452),((0,[3,11]),564373),((0,[3,5,7,17]),490332),((0,[3,5,7]),404465),((0,[3,5,11,13,17]),103040),((0,[3,7,13]),1281620),((0,[3,5,13]),1001865),((0,[3,5,11,13]),210667),((0,[3,13]),479771),((0,[3,7,11,17]),17886),((0,[3,7,11,13]),96361),((0,[3,11,17]),247771),((17,[3,7]),5862027),((13,[3,7]),7671982),((11,[3,5,7,13]),9070584),((7,[3,5]),14265389),((5,[3,7]),19979675),((3,[3,5]),33313008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem minus_exact : compress (primes.map (row false)) = minus := by decide +kernel
private def plus : List Row := [((0,[]),11236037),((0,[3,5,11]),6100569),((0,[3,5]),9797287),((0,[3,7,13]),5346601),((0,[3]),3585685),((0,[5]),2020172),((0,[3,5,11,17]),5837884),((0,[3,5,7,13]),3963383),((0,[3,5,7,11]),3121425),((0,[3,7]),2143548),((0,[3,5,7,11,13,17]),458978),((0,[3,5,13]),1396469),((0,[3,5,7]),3075304),((0,[5,7,13]),1696145),((0,[3,5,7,13,17]),1321214),((0,[11]),4872450),((0,[3,5,7,11,13]),1446798),((0,[3,5,17]),8788254),((0,[7,13,17]),439532),((0,[3,5,13,17]),132716),((0,[3,7,17]),712990),((0,[3,5,7,11,17]),2288330),((0,[3,7,11]),1447946),((0,[7,13]),607310),((0,[3,17]),50483),((0,[3,11]),192123),((0,[5,17]),5243),((0,[5,7,11,13]),5642),((0,[3,13]),2065911),((0,[11,13]),6563),((0,[13]),264602),((0,[3,7,11,13]),150931),((0,[17]),220215),((0,[5,13]),753467),((0,[5,11]),30198),((0,[7,11,13]),43439),((0,[3,5,11,13]),756293),((0,[3,5,11,13,17]),22391),((0,[5,11,17]),33122),((0,[3,5,7,17]),53150),((0,[3,7,13,17]),84606),((0,[13,17]),205408),((17,[3,7]),5862027),((13,[3,5,11]),7671982),((11,[5]),9070584),((7,[3,5]),14265389),((5,[3]),19979675),((3,[]),33313008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem plus_exact : compress (primes.map (row true)) = plus := by decide +kernel
private def total (M : Finset ℕ) (pos : Bool) : ℕ :=
  ((if pos then plus else minus).map (value M)).sum

private theorem total_mass (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) : mass M pos = total M pos := by
  rw [compressed_mass M sub pos]
  cases pos <;> simp [total,plus_exact,minus_exact]
private def mask0 : Finset ℕ := ∅
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound0_true : total mask0 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound0_false : total mask0 false ≤ 86780814 := by decide +kernel
private def mask1 : Finset ℕ := {3}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound1_true : total mask1 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound1_false : total mask1 false ≤ 86780814 := by decide +kernel
private def mask2 : Finset ℕ := {5}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound2_true : total mask2 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound2_false : total mask2 false ≤ 86780814 := by decide +kernel
private def mask3 : Finset ℕ := {3,5}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound3_true : total mask3 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound3_false : total mask3 false ≤ 86780814 := by decide +kernel
private def mask4 : Finset ℕ := {7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound4_true : total mask4 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound4_false : total mask4 false ≤ 86780814 := by decide +kernel
private def mask5 : Finset ℕ := {3,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound5_true : total mask5 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound5_false : total mask5 false ≤ 86780814 := by decide +kernel
private def mask6 : Finset ℕ := {5,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound6_true : total mask6 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound6_false : total mask6 false ≤ 86780814 := by decide +kernel
private def mask7 : Finset ℕ := {3,5,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound7_true : total mask7 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound7_false : total mask7 false ≤ 86780814 := by decide +kernel
private def mask8 : Finset ℕ := {11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound8_true : total mask8 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound8_false : total mask8 false ≤ 86780814 := by decide +kernel
private def mask9 : Finset ℕ := {3,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound9_true : total mask9 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound9_false : total mask9 false ≤ 86780814 := by decide +kernel
private def mask10 : Finset ℕ := {5,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound10_true : total mask10 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound10_false : total mask10 false ≤ 86780814 := by decide +kernel
private def mask11 : Finset ℕ := {3,5,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound11_true : total mask11 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound11_false : total mask11 false ≤ 86780814 := by decide +kernel
private def mask12 : Finset ℕ := {7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound12_true : total mask12 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound12_false : total mask12 false ≤ 86780814 := by decide +kernel
private def mask13 : Finset ℕ := {3,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound13_true : total mask13 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound13_false : total mask13 false ≤ 86780814 := by decide +kernel
private def mask14 : Finset ℕ := {5,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound14_true : total mask14 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound14_false : total mask14 false ≤ 86780814 := by decide +kernel
private def mask15 : Finset ℕ := {3,5,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound15_true : total mask15 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound15_false : total mask15 false ≤ 86780814 := by decide +kernel
private def mask16 : Finset ℕ := {13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound16_true : total mask16 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound16_false : total mask16 false ≤ 86780814 := by decide +kernel
private def mask17 : Finset ℕ := {3,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound17_true : total mask17 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound17_false : total mask17 false ≤ 86780814 := by decide +kernel
private def mask18 : Finset ℕ := {5,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound18_true : total mask18 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound18_false : total mask18 false ≤ 86780814 := by decide +kernel
private def mask19 : Finset ℕ := {3,5,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound19_true : total mask19 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound19_false : total mask19 false ≤ 86780814 := by decide +kernel
private def mask20 : Finset ℕ := {7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound20_true : total mask20 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound20_false : total mask20 false ≤ 86780814 := by decide +kernel
private def mask21 : Finset ℕ := {3,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound21_true : total mask21 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound21_false : total mask21 false ≤ 86780814 := by decide +kernel
private def mask22 : Finset ℕ := {5,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound22_true : total mask22 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound22_false : total mask22 false ≤ 86780814 := by decide +kernel
private def mask23 : Finset ℕ := {3,5,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound23_true : total mask23 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound23_false : total mask23 false ≤ 86780814 := by decide +kernel
private def mask24 : Finset ℕ := {11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound24_true : total mask24 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound24_false : total mask24 false ≤ 86780814 := by decide +kernel
private def mask25 : Finset ℕ := {3,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound25_true : total mask25 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound25_false : total mask25 false ≤ 86780814 := by decide +kernel
private def mask26 : Finset ℕ := {5,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound26_true : total mask26 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound26_false : total mask26 false ≤ 86780814 := by decide +kernel
private def mask27 : Finset ℕ := {3,5,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound27_true : total mask27 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound27_false : total mask27 false ≤ 86780814 := by decide +kernel
private def mask28 : Finset ℕ := {7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound28_true : total mask28 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound28_false : total mask28 false ≤ 86780814 := by decide +kernel
private def mask29 : Finset ℕ := {3,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound29_true : total mask29 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound29_false : total mask29 false ≤ 86780814 := by decide +kernel
private def mask30 : Finset ℕ := {5,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound30_true : total mask30 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound30_false : total mask30 false ≤ 86780814 := by decide +kernel
private def mask31 : Finset ℕ := {3,5,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound31_true : total mask31 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound31_false : total mask31 false ≤ 86780814 := by decide +kernel
private def mask32 : Finset ℕ := {17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound32_true : total mask32 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound32_false : total mask32 false ≤ 86780814 := by decide +kernel
private def mask33 : Finset ℕ := {3,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound33_true : total mask33 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound33_false : total mask33 false ≤ 86780814 := by decide +kernel
private def mask34 : Finset ℕ := {5,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound34_true : total mask34 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound34_false : total mask34 false ≤ 86780814 := by decide +kernel
private def mask35 : Finset ℕ := {3,5,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound35_true : total mask35 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound35_false : total mask35 false ≤ 86780814 := by decide +kernel
private def mask36 : Finset ℕ := {7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound36_true : total mask36 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound36_false : total mask36 false ≤ 86780814 := by decide +kernel
private def mask37 : Finset ℕ := {3,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound37_true : total mask37 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound37_false : total mask37 false ≤ 86780814 := by decide +kernel
private def mask38 : Finset ℕ := {5,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound38_true : total mask38 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound38_false : total mask38 false ≤ 86780814 := by decide +kernel
private def mask39 : Finset ℕ := {3,5,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound39_true : total mask39 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound39_false : total mask39 false ≤ 86780814 := by decide +kernel
private def mask40 : Finset ℕ := {11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound40_true : total mask40 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound40_false : total mask40 false ≤ 86780814 := by decide +kernel
private def mask41 : Finset ℕ := {3,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound41_true : total mask41 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound41_false : total mask41 false ≤ 86780814 := by decide +kernel
private def mask42 : Finset ℕ := {5,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound42_true : total mask42 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound42_false : total mask42 false ≤ 86780814 := by decide +kernel
private def mask43 : Finset ℕ := {3,5,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound43_true : total mask43 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound43_false : total mask43 false ≤ 86780814 := by decide +kernel
private def mask44 : Finset ℕ := {7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound44_true : total mask44 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound44_false : total mask44 false ≤ 86780814 := by decide +kernel
private def mask45 : Finset ℕ := {3,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound45_true : total mask45 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound45_false : total mask45 false ≤ 86780814 := by decide +kernel
private def mask46 : Finset ℕ := {5,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound46_true : total mask46 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound46_false : total mask46 false ≤ 86780814 := by decide +kernel
private def mask47 : Finset ℕ := {3,5,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound47_true : total mask47 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound47_false : total mask47 false ≤ 86780814 := by decide +kernel
private def mask48 : Finset ℕ := {13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound48_true : total mask48 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound48_false : total mask48 false ≤ 86780814 := by decide +kernel
private def mask49 : Finset ℕ := {3,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound49_true : total mask49 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound49_false : total mask49 false ≤ 86780814 := by decide +kernel
private def mask50 : Finset ℕ := {5,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound50_true : total mask50 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound50_false : total mask50 false ≤ 86780814 := by decide +kernel
private def mask51 : Finset ℕ := {3,5,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound51_true : total mask51 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound51_false : total mask51 false ≤ 86780814 := by decide +kernel
private def mask52 : Finset ℕ := {7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound52_true : total mask52 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound52_false : total mask52 false ≤ 86780814 := by decide +kernel
private def mask53 : Finset ℕ := {3,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound53_true : total mask53 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound53_false : total mask53 false ≤ 86780814 := by decide +kernel
private def mask54 : Finset ℕ := {5,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound54_true : total mask54 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound54_false : total mask54 false ≤ 86780814 := by decide +kernel
private def mask55 : Finset ℕ := {3,5,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound55_true : total mask55 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound55_false : total mask55 false ≤ 86780814 := by decide +kernel
private def mask56 : Finset ℕ := {11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound56_true : total mask56 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound56_false : total mask56 false ≤ 86780814 := by decide +kernel
private def mask57 : Finset ℕ := {3,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound57_true : total mask57 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound57_false : total mask57 false ≤ 86780814 := by decide +kernel
private def mask58 : Finset ℕ := {5,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound58_true : total mask58 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound58_false : total mask58 false ≤ 86780814 := by decide +kernel
private def mask59 : Finset ℕ := {3,5,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound59_true : total mask59 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound59_false : total mask59 false ≤ 86780814 := by decide +kernel
private def mask60 : Finset ℕ := {7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound60_true : total mask60 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound60_false : total mask60 false ≤ 86780814 := by decide +kernel
private def mask61 : Finset ℕ := {3,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound61_true : total mask61 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound61_false : total mask61 false ≤ 86780814 := by decide +kernel
private def mask62 : Finset ℕ := {5,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound62_true : total mask62 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound62_false : total mask62 false ≤ 86780814 := by decide +kernel
private def mask63 : Finset ℕ := {3,5,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound63_true : total mask63 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound63_false : total mask63 false ≤ 86780814 := by decide +kernel

private def masks : List (Finset ℕ) := [mask0,mask1,mask2,mask3,mask4,mask5,mask6,mask7,mask8,mask9,mask10,mask11,mask12,mask13,mask14,mask15,mask16,mask17,mask18,mask19,mask20,mask21,mask22,mask23,mask24,mask25,mask26,mask27,mask28,mask29,mask30,mask31,mask32,mask33,mask34,mask35,mask36,mask37,mask38,mask39,mask40,mask41,mask42,mask43,mask44,mask45,mask46,mask47,mask48,mask49,mask50,mask51,mask52,mask53,mask54,mask55,mask56,mask57,mask58,mask59,mask60,mask61,mask62,mask63]
private theorem masks_exact : masks.toFinset=tiny.powerset := by decide +kernel
theorem mass_bound (M : Finset ℕ) (sub : M ⊆ tiny) (pos : Bool) : mass M pos ≤ if pos then 86780814 else 86780814 := by
  rw [total_mass M sub pos]
  have mem : M ∈ masks := List.mem_toFinset.mp (masks_exact ▸ Finset.mem_powerset.mpr sub)
  have listed : ∀ a ∈ masks, total a pos ≤ if pos then 86780814 else 86780814 := by
    unfold masks
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound0_false
      · exact bound0_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound1_false
      · exact bound1_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound2_false
      · exact bound2_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound3_false
      · exact bound3_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound4_false
      · exact bound4_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound5_false
      · exact bound5_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound6_false
      · exact bound6_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound7_false
      · exact bound7_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound8_false
      · exact bound8_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound9_false
      · exact bound9_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound10_false
      · exact bound10_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound11_false
      · exact bound11_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound12_false
      · exact bound12_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound13_false
      · exact bound13_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound14_false
      · exact bound14_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound15_false
      · exact bound15_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound16_false
      · exact bound16_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound17_false
      · exact bound17_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound18_false
      · exact bound18_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound19_false
      · exact bound19_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound20_false
      · exact bound20_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound21_false
      · exact bound21_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound22_false
      · exact bound22_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound23_false
      · exact bound23_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound24_false
      · exact bound24_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound25_false
      · exact bound25_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound26_false
      · exact bound26_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound27_false
      · exact bound27_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound28_false
      · exact bound28_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound29_false
      · exact bound29_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound30_false
      · exact bound30_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound31_false
      · exact bound31_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound32_false
      · exact bound32_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound33_false
      · exact bound33_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound34_false
      · exact bound34_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound35_false
      · exact bound35_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound36_false
      · exact bound36_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound37_false
      · exact bound37_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound38_false
      · exact bound38_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound39_false
      · exact bound39_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound40_false
      · exact bound40_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound41_false
      · exact bound41_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound42_false
      · exact bound42_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound43_false
      · exact bound43_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound44_false
      · exact bound44_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound45_false
      · exact bound45_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound46_false
      · exact bound46_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound47_false
      · exact bound47_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound48_false
      · exact bound48_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound49_false
      · exact bound49_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound50_false
      · exact bound50_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound51_false
      · exact bound51_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound52_false
      · exact bound52_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound53_false
      · exact bound53_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound54_false
      · exact bound54_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound55_false
      · exact bound55_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound56_false
      · exact bound56_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound57_false
      · exact bound57_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound58_false
      · exact bound58_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound59_false
      · exact bound59_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound60_false
      · exact bound60_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound61_false
      · exact bound61_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound62_false
      · exact bound62_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound63_false
      · exact bound63_true
    simp
  exact listed M mem

open Finset
private abbrev Cond (n : ℕ) := ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))

private abbrev sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

private theorem integral {n : ℕ} (hsq : Squarefree n) (hc : Cond n) :
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, sign n p * (n/p:ℕ)) - 1 := by
  have prodn : (∏ p ∈ n.primeFactors, (p:ℤ)) = n := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  conv_lhs => rw [← prodn]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp hd))).isCoprime
  · intro p hp
    have single : Int.ModEq (p:ℤ) (sign n p * (n/p:ℕ)) 1 := by
      rcases hc p hp with h|h
      · simpa [sign,h.1] using h.2.2
      · simpa [sign,h.2.1] using h.2.2.neg
    have cross (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        Int.ModEq (p:ℤ) (sign n q * (n/q:ℕ)) 0 := by
      have cp := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mp hd))
      have dv : p ∣ n/q := Nat.dvd_div_of_mul_dvd (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      have hd : (p:ℤ) ∣ (n/q:ℕ) := by exact_mod_cast dv
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have sum_eq : Int.ModEq (p:ℤ) (∑ q ∈ n.primeFactors, sign n q * (n/q:ℕ)) 1 := by
      rw [← Finset.add_sum_erase _ _ hp]
      convert single.add (Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq =>
        Int.modEq_zero_iff_dvd.mp (cross q (mem_erase.mp hq).2 (mem_erase.mp hq).1))) using 1; simp
    exact Int.modEq_iff_dvd.mp sum_eq.symm

private theorem odd_count {n : ℕ} (odd : Odd n)
    (hz : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1) : Odd n.primeFactors.card := by
  have term (p : ℕ) (hm : p ∈ n.primeFactors) : Int.ModEq 2 (sign n p*(n/p:ℕ)) 1 := by
    have h : Odd (n/p*p) := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)).symm ▸ odd
    obtain ⟨t,ht⟩ := (Nat.odd_mul.mp h).1
    unfold Int.ModEq sign
    rw [ht]
    push_cast
    split_ifs <;> omega
  have tot := Int.ModEq.sum term
  rw [hz] at tot
  simp only [sum_const,nsmul_eq_mul,mul_one] at tot
  change (1:ℤ)%2 = (n.primeFactors.card:ℤ)%2 at tot
  exact Nat.odd_iff.mpr (by omega)

private theorem sum_list_le (w : ℕ → ℕ) (L : List ℕ) :
    (∑ p ∈ L.toFinset, w p) ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

private def part (n : ℕ) (pos : Bool) :=
  n.primeFactors.filter (fun p => decide (p-1 ∣ n-1) = pos)

private theorem certificate {n : ℕ} (hn : 1<n) (odd : Odd n) (hc : Cond n)
    (pos : Bool) :
    100000000 * (∑ p ∈ part n pos, n/p) ≤ n*(n.primeFactors.card*20326+86780814) := by
  classical
  let M := part n pos ∩ tiny
  let S := part n pos
  have facts (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors ∧ period pos p ∣ n-1 := by
    obtain ⟨mem,sg⟩ := mem_filter.mp hp
    refine ⟨mem,?_⟩
    rcases hc p mem with A|B
    · simp [← sg,A.1,period]
    · simpa [← sg,B.2.1,period] using B.1
  have allow (p : ℕ) (hp : p ∈ S) : allowed M pos p = true := by
    apply decide_eq_true
    refine ⟨fun h => mem_inter.mpr ⟨hp,h⟩,?_⟩
    intro q hq dvd
    have qpart : q∈S := (mem_inter.mp hq).1
    have qm := (facts q qpart).1
    have nq := Nat.dvd_of_mem_primeFactors qm
    rcases dvd with dvd|opp
    ·
      have dec := dvd.trans (facts p hp).2
      have one : q ∣ 1 := by
        have e : n-(n-1)=1 := by omega
        exact e ▸ Nat.dvd_sub nq dec
      exact (Nat.prime_of_mem_primeFactors qm).not_dvd_one one
    · have bad := opp.trans (facts p hp).2
      obtain ⟨_,sg⟩ := mem_filter.mp qpart
      rcases hc q qm with A|B
      · exact A.2.1 (by simpa [← sg,A.1,period] using bad)
      · exact B.2.1 (by simpa [← sg,B.2.1,period] using bad)
  have cut (p : ℕ) (hp : p ∈ S) (miss : p ∉ primes.toFinset) : weight M pos p=0 := by
    have mem := (facts p hp).1
    have prime := Nat.prime_of_mem_primeFactors mem
    have oddp := ((Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors mem)).symm ▸ odd)).2)
    have big : 4920≤p := by
      by_contra! lt
      apply miss
      apply List.mem_toFinset.mpr
      rw [← table_exact,List.mem_filter,List.mem_range]
      exact ⟨lt,pass_prime prime (fun e => by subst p; exact (by decide : ¬Odd 2) oddp)⟩
    have quot : 100000000/p<20326 := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by omega)
    simp [weight,allow p hp,show 100000000/p+1-20326=0 by omega]
  have massle : (∑ p ∈ S, weight M pos p) ≤ mass M pos := by
    have eq : (∑ p ∈ S ∩ primes.toFinset, weight M pos p) = ∑ p ∈ S, weight M pos p :=
      sum_subset inter_subset_left (fun p hp out => cut p hp
        (fun inside => out (mem_inter.mpr ⟨hp,inside⟩)))
    rw [← eq]
    exact (sum_le_sum_of_subset inter_subset_right).trans (sum_list_le _ primes)
  have point (p : ℕ) (hm : p ∈ S) : 100000000*(n/p) ≤ n*(20326+weight M pos p) := by
    have mem := (facts p hm).1
    have h := Nat.lt_mul_div_succ 100000000 (Nat.prime_of_mem_primeFactors mem).pos
    have cmp : 100000000/p+1 ≤ 20326+weight M pos p := by
      simp only [weight,allow p hm,if_true]; omega
    calc
      _ ≤ (p*(20326+weight M pos p))*(n/p) :=
        Nat.mul_le_mul_right _ (h.le.trans (Nat.mul_le_mul_left p cmp))
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors mem)]
  have score := mass_bound M inter_subset_right pos
  have num : S.card ≤ n.primeFactors.card := card_filter_le ..
  calc
    _ ≤ ∑ p ∈ S, n*(20326+weight M pos p) := by
      rw [mul_sum]; exact sum_le_sum point
    _ = n*(S.card*20326+∑ p ∈ S,weight M pos p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ n*(n.primeFactors.card*20326+86780814) := by
      apply Nat.mul_le_mul_left
      cases pos <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Any odd squarefree signed candidate with between five and 650 distinct
prime factors satisfies the *exact* signed cofactor identity and has odd support. -/
theorem exact_and_odd {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n)
    (least : 5 ≤ n.primeFactors.card) (small : n.primeFactors.card ≤ 650) (hc : Cond n) :
    (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1)*(n/p:ℕ)) = 1 ∧
      Odd n.primeFactors.card := by
  let P := ∑ p ∈ part n true, n/p
  let N := ∑ p ∈ part n false, n/p
  have sumsplit : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = (P:ℤ)-N := by
    dsimp only [P,N,part]
    rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p-1 ∣ n-1 <;> simp [h,sign]
  have prodMin : 3^n.primeFactors.card ≤ n := by
    have lower (p : ℕ) (h : p ∈ n.primeFactors) : 3 ≤ p := by
      have pp := Nat.prime_of_mem_primeFactors h
      have op := (Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)).symm ▸ odd)).2
      have lb := pp.two_le
      rw [Nat.odd_iff] at op
      omega
    have prod := Finset.prod_le_prod' lower
    simp only [prod_const,Nat.prod_primeFactors_of_squarefree sq] at prod
    exact prod
  have positive : 100000000 * P ≤ n*(n.primeFactors.card*20326+86780814) := certificate hn odd hc true
  have negative : 100000000 * N ≤ n*(n.primeFactors.card*20326+86780814) := certificate hn odd hc false
  have cap : n.primeFactors.card*20326+86780814 ≤ 99992714 := by omega
  have pscore := positive.trans (Nat.mul_le_mul_left n cap)
  have nscore := negative.trans (Nat.mul_le_mul_left n cap)
  have hp : P < n := by omega
  have hn' : N+1 < n := by
    by_cases nine : 9 ≤ n.primeFactors.card
    · have big := (Nat.pow_le_pow_right (by decide : 0<3) nine).trans prodMin
      norm_num at big
      omega
    · have cap8 : n.primeFactors.card*20326+86780814 ≤ 86943422 := by omega
      have ns := negative.trans (Nat.mul_le_mul_left n cap8)
      have base := (Nat.pow_le_pow_right (by decide : 0<3) least).trans prodMin
      norm_num at base
      omega
  have dv := integral sq hc
  rw [sumsplit] at dv
  have eq : (P:ℤ)-N=1 := by
    rcases lt_trichotomy ((P:ℤ)-N) 1 with hh|hh|hh
    · have bad := Int.le_of_dvd (by omega : 0 < -((P:ℤ)-N-1)) (dvd_neg.mpr dv)
      omega
    · exact hh
    · have bad := Int.le_of_dvd (by omega : 0 < (P:ℤ)-N-1) dv
      omega
  exact ⟨sumsplit.trans eq,odd_count odd (sumsplit.trans eq)⟩


open Finset
/-- Removing any prime factor converts the signed identity into an ordinary
integer equation for that factor. -/
theorem split_identity {n p m : ℕ} (pp : p.Prime) (hm : 0 < m) (eq : p*m=n)
    (sq : Squarefree n) (s : Finset ℕ)
    (hs : ∀ q ∈ m.primeFactors, q ∈ s ↔ q-1 ∣ n-1)
    (identity : (∑ q ∈ n.primeFactors,
      (if q-1 ∣ n-1 then (1:ℤ) else -1)*(n/q:ℕ)) = 1) :
    (p:ℤ)*(∑ q ∈ m.primeFactors, (if q ∈ s then (1:ℤ) else -1)*(m/q:ℕ)) +
      (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 := by
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) by rwa [eq])
  have notin : p ∉ m.primeFactors := fun mem => pp.not_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (Nat.dvd_of_mem_primeFactors mem))
  have split : n.primeFactors=insert p m.primeFactors := by
    rw [← eq,Nat.primeFactors_mul pp.ne_zero hm.ne',pp.primeFactors,Finset.singleton_union]
  have divp : n/p=m := by rw [← eq,Nat.mul_div_cancel_left _ pp.pos]
  rw [split,Finset.sum_insert notin,divp] at identity
  rw [mul_sum,add_comm]
  convert identity using 2
  apply Finset.sum_congr rfl
  intro q hq
  have divq : p*(m/q)=n/q := (Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hq)).symm.trans
    (congrArg (fun x => x/q) eq)
  have cast : (p:ℤ)*(m/q:ℕ)=(n/q:ℕ) := by exact_mod_cast divq
  by_cases incl : q ∈ s
  · simp only [if_pos incl,if_pos ((hs q hq).mp incl),one_mul,cast]
  · have h := mt (hs q hq).mpr incl
    simp only [if_neg incl,if_neg h,neg_one_mul,mul_neg,cast]

/-- The lifted period divides the signed cofactor sum with the largest prime removed. -/
theorem signed_period {p m d : ℤ} (hp : p≠0) :
    (p*d + m=1 → p*(p-1) ∣ m-1 → p-1 ∣ d) ∧
    (p*d - m=1 → p*(p+1) ∣ m+1 → p+1 ∣ d) := by
  constructor
  · rintro eq ⟨q,hq⟩
    refine ⟨-q,?_⟩
    apply mul_left_cancel₀ hp
    linear_combination eq-hq
  · rintro eq ⟨q,hq⟩
    refine ⟨q,?_⟩
    apply mul_left_cancel₀ hp
    linear_combination eq+hq

open Finset

/-- A uniform signed residue of the primes fixes the residue of the number
of prime divisors whenever the exact cofactor identity holds. -/
theorem common_residue {n : ℕ} (d a : ℤ) (e : ℕ → ℤ)
    (exactSum : (∑ p ∈ n.primeFactors, e p * ((n/p:ℕ):ℤ)) = 1)
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d (e p) (a*p)) :
    Int.ModEq d 1 ((n.primeFactors.card:ℤ)*(a*n)) := by
  have terms (p : ℕ) (hp : p ∈ n.primeFactors) :
      Int.ModEq d (e p * ((n/p:ℕ):ℤ)) (a*n) := by
    have eq : (p:ℤ)*((n/p:ℕ):ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    simpa only [mul_assoc,eq] using (cong p hp).mul_right ((n/p:ℕ):ℤ)
  have sum := Int.ModEq.sum terms
  simpa only [exactSum,sum_const,nsmul_eq_mul] using sum

theorem support_mod_four_of_exact {n : ℕ} (hn : 1<n) (odd : Odd n) (r : n%4=3)
    (signs : ∀ p ∈ n.primeFactors, (p-1) ∣ n-1 ∨ (p+1) ∣ n-1)
    (sum : (∑ p ∈ n.primeFactors, (if p-1∣n-1 then (1:ℤ) else -1)*((n/p:ℕ):ℤ)) = 1) :
    n.primeFactors.card % 4 = 1 := by
  have no : ¬ 4 ∣ n-1 := by omega
  have signsMod (p : ℕ) (hp : p ∈ n.primeFactors) :
      Int.ModEq 4 (if p-1∣n-1 then (1:ℤ) else -1) ((-1:ℤ)*p) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have op := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have lb := prime.two_le
    by_cases pos : p-1∣n-1
    · have np : ¬ 4 ∣ p-1 := fun dv => no (dv.trans pos)
      simp only [if_pos pos,neg_one_mul,Int.ModEq]
      omega
    · have neg := (signs p hp).resolve_left pos
      have np : ¬4 ∣ p+1 := fun dv => no (dv.trans neg)
      simp only [if_neg pos,neg_one_mul,Int.ModEq]
      omega
  have total := common_residue 4 (-1) _ sum signsMod
  have nr : Int.ModEq 4 ((-1:ℤ)*n) 1 := by simp only [neg_one_mul,Int.ModEq]; omega
  have res := total.trans (nr.mul_left (n.primeFactors.card:ℤ))
  simp only [mul_one,Int.ModEq] at res
  omega

end ChebyshevSupport

namespace ChebThree
open Finset

private abbrev scale : ℕ := 68719476736
private abbrev baseline : ℕ := 262144
private abbrev cutoff : ℕ := 262144
private abbrev length : ℕ := 21846

private def wheel : ℕ := 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030
private def screen (p : ℕ) : Bool := if p ≤ 512 then decide p.Prime else decide (p.gcd wheel = 1)

theorem screen_prime {p : ℕ} (h : p.Prime) : screen p = true := by
  by_cases hp : p ≤ 512
  · simp [screen,hp,h]
  · have hw : wheel ∣ Nat.factorial 512 := by decide +kernel
    simpa [screen,hp] using (h.coprime_factorial_of_lt (by omega : 512 < p)).coprime_dvd_right hw

private def protect (on : Bool) (q p : ℕ) : Bool :=
  if on then decide ((p+1)%q ≠ 0) else decide (p ≠ q)

private def allowed (x y z : Bool) (p : ℕ) : Bool :=
  protect x 13 p && protect y 37 p && protect z 61 p

private def primeAt (pos : Bool) (j : ℕ) := 12*j + (if pos then 11 else 1)
private def excess (p : ℕ) := (scale + p - 1) / p - baseline

private def score (pos x y z : Bool) (j : ℕ) : ℕ :=
  let p := primeAt pos j
  if screen p && (pos || allowed x y z p) then excess p else 0

private def block (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => block f a k + f (a+k)

theorem block_add (f : ℕ → ℕ) (a b k : ℕ) :
    block f a (b+k) = block f a b + block f (a+b) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    change block f a (b+k) + f (a+(b+k)) = block f a b + (block f (a+b) k + f ((a+b)+k))
    rw [ih]
    ac_rfl

theorem assemble (f : ℕ → ℕ) (a b c d s u v w : ℕ)
    (hsize : s=b+c) (hstart : d=a+b) (hval : w=u+v)
    (left : block f a b=u) (right : block f d c=v) : block f a s=w := by
  rw [hsize,block_add,← hstart,left,right,hval]

theorem join_blocks {f : ℕ → ℕ} {a b c u v : ℕ}
    (left : block f a b = u) (right : block f (a+b) c = v) :
    block f a (b+c) = u+v := by rw [block_add,left,right]

theorem sum_range_block (f : ℕ → ℕ) (k : ℕ) : ∑ j ∈ range k, f j = block f 0 k := by
  induction k with
  | zero => simp [block]
  | succ k ih => simp [block,sum_range_succ,ih]

end ChebThree

namespace ChebThree
open Finset

private abbrev Cond (n : ℕ) := ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))

private def sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1
private def part (n : ℕ) (pos : Bool) := n.primeFactors.filter (fun p => decide (p-1 ∣ n-1) = pos)

/-- The cofactor congruences give a simultaneous congruence modulo their squarefree product.
This integrality proof is from the earlier reduction by @e-zl. -/
theorem integral {n : ℕ} (hsq : Squarefree n) (hc : Cond n) :
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, sign n p * (n/p:ℕ)) - 1 := by
  have prodn : (∏ p ∈ n.primeFactors, (p:ℤ)) = n := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  conv_lhs => rw [← prodn]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp hd))).isCoprime
  · intro p hp
    have single : Int.ModEq (p:ℤ) (sign n p * (n/p:ℕ)) 1 := by
      rcases hc p hp with h|h
      · simpa [sign,h.1] using h.2.2
      · simpa [sign,h.2.1] using h.2.2.neg
    have cross (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        Int.ModEq (p:ℤ) (sign n q * (n/q:ℕ)) 0 := by
      have cp := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mp hd))
      have dv : p ∣ n/q := Nat.dvd_div_of_mul_dvd (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      have hd : (p:ℤ) ∣ (n/q:ℕ) := by exact_mod_cast dv
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have sum_eq : Int.ModEq (p:ℤ) (∑ q ∈ n.primeFactors, sign n q * (n/q:ℕ)) 1 := by
      rw [← Finset.add_sum_erase _ _ hp]
      convert single.add (Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq =>
        Int.modEq_zero_iff_dvd.mp (cross q (mem_erase.mp hq).2 (mem_erase.mp hq).1))) using 1; simp
    exact Int.modEq_iff_dvd.mp sum_eq.symm


theorem basic {n : ℕ} (hn : 1<n) (odd : Odd n) (three : 3 ∣ n) (hc : Cond n) :
    3 ∈ part n true ∧ n%4=3 := by
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,by omega⟩
  have two : 2 ∣ n-1 := by rw [Nat.odd_iff] at odd; omega
  rcases hc 3 hm with A|B
  · have h4 : ¬4 ∣ n-1 := A.2.1
    exact ⟨mem_filter.mpr ⟨hm,by simp [A.1]⟩,by omega⟩
  · exact False.elim (B.2.1 two)

theorem classes {n p : ℕ} (hn : 1<n) (odd : Odd n) (n4 : n%4=3) (not3 : ¬3 ∣ n-1) (hc : Cond n)
    (pos : Bool) (mem : p ∈ part n pos) (other : p≠3) :
    p%12=(if pos then 11 else 1) := by
  have fac := (mem_filter.mp mem).1
  have sg := (mem_filter.mp mem).2
  have prime := Nat.prime_of_mem_primeFactors fac
  have no3 : ¬3 ∣ p := fun h => other ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp h).symm
  have no4 : ¬4 ∣ n-1 := by omega
  have oddp := (Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors fac)).symm ▸ odd)).2
  rw [Nat.odd_iff] at oddp
  have hp := prime.two_le
  have hred3 : p%12%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)
  have hred4 : p%12%4 = p%4 := Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)
  have bound : p%12 < 12 := Nat.mod_lt _ (by decide)
  rcases hc p fac with A|B
  · have n3 : ¬3 ∣ p-1 := fun h => not3 (h.trans A.1)
    have h4 : ¬4 ∣ p-1 := fun h => no4 (h.trans A.1)
    have e : pos=true := by simpa [A.1] using sg.symm
    rw [e]; simp only [if_true]
    have r3 : p%3=2 := by omega
    have r4 : p%4=3 := by omega
    have crt (r : ℕ) (hr : r<12) (a : r%3=2) (b : r%4=3) : r=11 := by interval_cases r <;> omega
    exact crt _ bound (hred3.trans r3) (hred4.trans r4)
  · have n3 : ¬3 ∣ p+1 := fun h => not3 (h.trans B.1)
    have h4 : ¬4 ∣ p+1 := fun h => no4 (h.trans B.1)
    have e : pos=false := by simpa [B.2.1] using sg.symm
    rw [e]; simp only [Bool.false_eq_true,if_false]
    have r3 : p%3=1 := by omega
    have r4 : p%4=1 := by omega
    have crt (r : ℕ) (hr : r<12) (a : r%3=1) (b : r%4=1) : r=1 := by interval_cases r <;> omega
    exact crt _ bound (hred3.trans r3) (hred4.trans r4)

private def mask (n q : ℕ) : Bool := decide (q ∣ n)

theorem eligible {n p : ℕ} (hn : 1 < n) (hc : Cond n) (mem : p ∈ part n false) :
    allowed (mask n 13) (mask n 37) (mask n 61) p = true := by
  have fac := (mem_filter.mp mem).1
  have sg := (mem_filter.mp mem).2
  have div := Nat.dvd_of_mem_primeFactors fac
  have period : p+1 ∣ n-1 := by
    rcases hc p fac with A|B
    · simp [A.1] at sg
    · exact B.1
  have pass (q : ℕ) (hq : 1<q) : protect (mask n q) q p = true := by
    by_cases h : q ∣ n
    · have bad : ¬q ∣ p+1 := by
        intro h'
        have d := Nat.dvd_sub h (h'.trans period)
        rw [show n-(n-1)=1 by omega] at d
        exact (not_le.mpr hq) (Nat.le_of_dvd (by decide) d)
      simpa [protect,mask,h] using (fun e => bad (Nat.dvd_of_mod_eq_zero e))
    · have he : p≠q := by rintro rfl; exact h div
      simp [protect,mask,h,he]
  simp [allowed,pass 13 (by decide),pass 37 (by decide),pass 61 (by decide)]

/-- All excess weight occurs at a finite index in the corresponding residue class. -/
theorem progression_of_classes {n : ℕ} (hn : 1<n) (cl : ∀ b : Bool, ∀ p ∈ part n b, p≠3 → p%12=(if b then 11 else 1)) (hc : Cond n)
    (pos : Bool) :
    (∑ p ∈ (part n pos).erase 3, excess p) ≤
      block (score pos (mask n 13) (mask n 37) (mask n 61)) 0 length := by
  classical
  let S := ((part n pos).erase 3).filter (· < cutoff)
  let f := score pos (mask n 13) (mask n 37) (mask n 61)
  have hlarge (p : ℕ) (h : cutoff ≤ p) : excess p = 0 := by
    have hp : 0 < p := lt_of_lt_of_le (by decide : 0<cutoff) h
    have cmp : scale + p - 1 < (baseline+1)*p := by
      change 68719476736+p-1 < 262145*p
      change 262144 ≤ p at h
      omega
    unfold excess
    have := (Nat.div_lt_iff_lt_mul hp).mpr cmp
    omega
  have reduce : (∑ p ∈ (part n pos).erase 3, excess p) = ∑ p ∈ S, excess p := by
    apply (sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)).symm
    intro p hp
    have hs := (mem_sdiff.mp hp)
    exact hlarge p (by by_contra! h; exact hs.2 (mem_filter.mpr ⟨hs.1,h⟩))
  have hindex (p : ℕ) (hp : p ∈ S) :
      p = primeAt pos (p/12) ∧ p/12 < length ∧ f (p/12) = excess p := by
    obtain ⟨mem,small⟩ := mem_filter.mp hp
    obtain ⟨ne,pm⟩ := mem_erase.mp mem
    have residue := cl pos p pm ne
    have e : p = primeAt pos (p/12) := by cases pos <;> simp [primeAt] at residue ⊢ <;> omega
    have screen := screen_prime (Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1)
    refine ⟨e,by change p/12 < 21846; change p < 262144 at small; omega,?_⟩
    cases pos with
    | true => simp [f,score,← e,screen]
    | false => simp [f,score,← e,screen,eligible hn hc pm]
  rw [reduce,← sum_range_block]
  let g := fun p : ℕ => p/12
  calc
    _ = ∑ p ∈ S, f (g p) := sum_congr rfl fun p hp => (hindex p hp).2.2.symm
    _ = ∑ j ∈ S.image g, f j := (sum_image (by
        intro p hp q hq eq
        exact (hindex p hp).1.trans ((congrArg (primeAt pos) eq).trans (hindex q hq).1.symm))).symm
    _ ≤ ∑ j ∈ range length, f j := sum_le_sum_of_subset (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (hindex p hp).2.1)

end ChebThree

namespace ChebThreeTable0

open ChebThree

private def f := score false false false false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 9053537426 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1417307010 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 10470844436 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 724276470 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 575869582 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1300146052 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 11770990488 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 415236381 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 282083327 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 697319708 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 273032850 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 219917822 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 492950672 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1190270380 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 12961260868 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 202312648 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 170466960 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 372779608 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 140986578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 140565727 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 281552305 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 654331913 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 113903905 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 102316537 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 216220442 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 102714760 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 91575125 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 194289885 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 410510327 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 1064842240 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 14026103108 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 85178075 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 82680817 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 167858892 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 80811809 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 61411472 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 142223281 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 310082173 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 68745517 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 59743275 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 128488792 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 50425234 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 62999318 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 113424552 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 241913344 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 551995517 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 50993315 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 55888541 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 106881856 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 49236234 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 45969393 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 95205627 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 202087483 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 46694586 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 40232505 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 86927091 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 33518933 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 38583877 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 72102810 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 159029901 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 361117384 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 913112901 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 14939216009 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 36946049 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 26645770 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 63591819 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 35504875 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 31420619 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 66925494 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 130517313 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 28908096 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 26554423 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 55462519 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 25561144 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 27022976 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 52584120 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 108046639 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 238563952 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 26024992 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 20748580 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 46773572 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 26408751 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 23939399 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 50348150 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 97121722 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 21134507 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 22364879 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 43499386 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 21599885 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 18220992 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 39820877 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 83320263 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 180441985 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 419005937 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 20180834 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 21192576 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 41373410 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 15690438 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 16718146 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 32408584 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 73781994 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 16609378 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 13883255 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 30492633 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 15207500 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 12658695 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 27866195 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 58358828 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 132140822 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 14942023 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 14135126 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 29077149 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 12460607 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 12378465 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 24839072 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 53916221 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 13161435 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 12468499 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 25629934 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 11528592 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 12269533 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 23798125 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 49428059 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 103344280 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 235485102 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 654491039 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 15593707048 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 11614447 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 8771287 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 20385734 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 13344903 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 7983388 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 21328291 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 41714025 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 12071136 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 9487709 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 21558845 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 9209940 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 9118866 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 18328806 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 39887651 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 81601676 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 9034742 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 7769992 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 16804734 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 8486005 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 8562303 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 17048308 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 33853042 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 7239219 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 6825838 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 14065057 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 6613689 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 6386077 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 12999766 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 27064823 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 60917865 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 142519541 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6960376 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6436472 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 13396848 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5922831 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5725317 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 11648148 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 25044996 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 5140912 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 5212494 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 10353406 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5539473 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 6195294 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 11734767 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 22088173 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 47133169 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 4080003 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 4401009 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 8481012 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 5219486 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 4393902 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 9613388 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 18094400 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4422023 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3872334 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 8294357 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4283803 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3747809 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 8031612 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 16325969 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 34420369 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 81553538 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 224073079 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3844047 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3696057 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 7540104 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 3217715 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 3082724 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 6300439 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 13840543 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2731911 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 3015365 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5747276 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2743925 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2362132 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 5106057 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 10853333 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 24693876 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2483623 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2455448 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4939071 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2165923 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 2005554 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 4171477 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 9110548 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1752806 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1899990 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3652796 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1706209 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1857757 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3563966 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 7216762 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 16327310 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 41021186 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1518974 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1407887 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2926861 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 1080787 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 991381 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 2072168 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4999029 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 984186 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 978790 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1962976 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 817001 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 841618 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1658619 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3621595 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 8620624 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 721296 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 594677 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1315973 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 393063 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 421796 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 814859 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 2130832 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 368723 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 199514 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 568237 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 121167 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 40053 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 161220 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 729457 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2860289 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 11480913 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 52502099 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 276575178 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 15870282226 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false false false false) 0 length = 15870282226 := part_0_21846

end ChebThreeTable0

namespace ChebThreeTable1

open ChebThree

private def f := score false true false false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 13608036677 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1230796506 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 14838833183 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 672355825 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 536600350 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1208956175 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 16047789358 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 386202276 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 251993725 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 638196001 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 253785362 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 203209130 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 456994492 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1095190493 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 17142979851 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 183755861 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 154133485 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 337889346 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 131969795 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 127472450 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 259442245 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 597331591 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 109044923 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 93413231 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 202458154 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 98566519 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 85757784 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 184324303 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 386782457 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 984114048 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 18127093899 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 76296842 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 71124529 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 147421371 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 74603666 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 57063941 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 131667607 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 279088978 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 65996184 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 53301325 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 119297509 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 50425234 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 55979757 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 106404991 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 225702500 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 504791478 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 46516586 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 51608062 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 98124648 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 45219373 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 44050655 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 89270028 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 187394676 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 43033529 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 36723486 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 79757015 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 31860561 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 36181982 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 68042543 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 147799558 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 335194234 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 839985712 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 18967079611 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 33862007 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 25161561 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 59023568 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 31266425 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 29361803 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 60628228 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 119651796 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 28256623 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 24033381 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 52290004 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 24344811 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 23504613 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 47849424 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 100139428 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 219791224 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 23749824 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 18570821 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 42320645 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 23774517 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 21896129 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 45670646 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 87991291 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 19670195 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 20453930 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 40124125 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 20673119 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 16883301 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 37556420 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 77680545 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 165671836 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 385463060 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 17605400 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 19109287 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 36714687 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 14075864 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 15555775 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 29631639 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 66346326 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 15480960 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 12792931 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 28273891 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 13436605 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 11285696 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 24722301 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 52996192 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 119342518 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 12946324 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13498130 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 26444454 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11832712 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 11772726 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 23605438 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 50049892 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 11992593 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 11617626 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 23610219 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 10704348 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 11729350 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 22433698 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 46043917 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 96093809 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 215436327 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 600899387 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 19567978998 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 10322761 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 8018951 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 18341712 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 12126697 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 7284653 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 19411350 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 37753062 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 11157299 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 8604555 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 19761854 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8566906 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 8290709 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 16857615 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 36619469 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 74372531 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 8234682 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 6991002 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 15225684 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 7919983 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 7466700 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 15386683 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 30612367 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 6713074 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 6311733 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 13024807 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 5785892 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 5904030 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 11689922 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 24714729 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 55327096 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 129699627 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6340978 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6288137 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 12629115 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5200436 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5308699 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 10509135 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 23138250 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 4597980 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4692217 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 9290197 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5163417 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 5587331 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 10750748 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 20040945 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 43179195 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3495807 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 3835220 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 7331027 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 5001327 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 3973983 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 8975310 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 16306337 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4017252 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3485611 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 7502863 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4095382 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3301192 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7396574 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 14899437 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 31205774 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 74384969 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 204084596 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3504538 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3367120 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 6871658 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 2825454 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2779687 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 5605141 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 12476799 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2516795 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2672957 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5189752 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2546945 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2174574 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 4721519 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 9911271 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 22388070 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2248758 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2231474 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4480232 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2006027 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1754346 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 3760373 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 8240605 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1658027 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1724632 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3382659 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1579448 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1662510 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3241958 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 6624617 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 14865222 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 37253292 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1445822 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1238751 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2684573 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 895106 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 906179 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 1801285 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4485858 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 881028 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 860719 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1741747 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 753294 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 785320 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1538614 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3280361 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 7766219 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 637430 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 580320 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1217750 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 371374 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 383801 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 755175 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 1972925 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 330793 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 172395 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 503188 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 114930 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 36136 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 151066 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 654254 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2627179 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 10393398 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 47646690 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 251731286 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 19819710284 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false true false false) 0 length = 19819710284 := part_0_21846

end ChebThreeTable1

namespace ChebThreeTable2

open ChebThree

private def f := score false false true false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 9969457886 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1366258948 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 11335716834 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 695710633 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 547857565 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1243568198 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 12579285032 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 408185608 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 264398818 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 672584426 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 268483042 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 215900245 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 484383287 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1156967713 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 13736252745 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 198622898 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 167224617 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 365847515 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 138163395 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 135207512 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 273370907 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 639218422 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 113903905 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 100006170 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 213910075 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 100601779 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 89631398 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 190233177 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 404143252 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 1043361674 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 14779614419 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 83434455 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 77674540 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 161108995 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 77679802 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 61411472 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 139091274 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 300200269 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 66016683 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 57176863 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 123193546 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 49172431 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 60621476 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 109793907 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 232987453 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 533187722 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 48793785 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 53759467 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 102553252 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 48210362 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 45969393 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 94179755 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 196733007 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 43913689 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 37608812 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 81522501 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 32676848 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 37779825 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 70456673 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 151979174 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 348712181 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 881899903 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 15661514322 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 36946049 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 25175012 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 62121061 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 35504875 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 30739966 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 66244841 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 128365902 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 27607900 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 24654036 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 52261936 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 24959424 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 26444710 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 51404134 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 103666070 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 232031972 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 24890958 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 20748580 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 45639538 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 25350914 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 22921065 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 48271979 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 93911517 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 21134507 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 22364879 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 43499386 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 20671988 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 18220992 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 38892980 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 82392366 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 176303883 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 408335855 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 19318012 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 20357139 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 39675151 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 15291620 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 16333146 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 31624766 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 71299917 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 16229745 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 13152605 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 29382350 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 14848473 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 12658695 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 27507168 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 56889518 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 128189435 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 14609260 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13817950 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 28427210 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11841234 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 12078132 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 23919366 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 52346576 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 13161435 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 12187890 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 25349325 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 10984235 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 12000109 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 22984344 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 48333669 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 100680245 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 228869680 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 637205535 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 16298719857 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 11095306 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 8022735 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 19118041 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 13101522 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 7511268 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 20612790 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 39730831 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 12071136 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 9264919 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 21336055 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8997557 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 9118866 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 18116423 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 39452478 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 79183309 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 8632664 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 7384279 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 16016943 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 8298440 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 8382444 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 16680884 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 32697827 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 7061870 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 6485859 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 13547729 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 6447292 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 6066138 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 12513430 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 26061159 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 58758986 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 137942295 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6803266 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6287164 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 13090430 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5779982 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5725317 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 11505299 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 24595729 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 5140912 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4821910 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 9962822 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5415806 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 6072586 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 11488392 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 21451214 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 46046943 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3844961 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 4401009 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 8245970 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 4890198 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 4289426 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 9179624 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 17425594 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4321839 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3872334 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 8194173 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4191907 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3657525 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7849432 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 16043605 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 33469199 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 79516142 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 217458437 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3759292 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3531947 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 7291239 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 3217715 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2931383 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 6149098 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 13440337 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2659166 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2947616 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5606782 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2743925 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2362132 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 5106057 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 10712839 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 24153176 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2363911 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2399235 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4763146 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2060619 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1954495 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 4015114 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 8778260 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1705504 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1811509 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3517013 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1706209 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1819465 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3525674 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 7042687 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 15820947 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 39974123 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1518974 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1341052 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2860026 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 1048776 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 991381 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 2040157 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4900183 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 959268 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 978790 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1938058 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 817001 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 821927 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1638928 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3576986 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 8477169 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 672359 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 594677 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1267036 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 380865 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 402697 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 783562 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 2050598 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 352941 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 199514 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 552455 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 118815 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 40053 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 158868 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 711323 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2761921 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 11239090 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 51213213 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 268671650 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 16567391507 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false false true false) 0 length = 16567391507 := part_0_21846

end ChebThreeTable2

namespace ChebThreeTable3

open ChebThree

private def f := score false true true false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 14523957137 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1179748444 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 15703705581 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 643789988 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 518532558 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1162322546 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 16866028127 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 379151503 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 234309216 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 613460719 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 249235554 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 199191553 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 448427107 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1061887826 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 17927915953 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 180066111 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 150891142 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 330957253 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 129146612 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 124709569 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 253856181 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 584813434 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 109044923 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 91102864 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 200147787 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 96453538 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 83814057 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 180267595 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 380415382 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 965228816 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 18893144769 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 74553222 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 67786811 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 142340033 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 71471659 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 57063941 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 128535600 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 270875633 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 63267350 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 50734913 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 114002263 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 49172431 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 54797638 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 103970069 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 217972332 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 488847965 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 44317056 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 49478988 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 93796044 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 44193501 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 44050655 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 88244156 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 182040200 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 40252632 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 34099793 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 74352425 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 31018476 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 36181982 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 67200458 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 141552883 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 323593083 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 812441048 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 19705585817 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 33862007 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 23690803 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 57552810 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 31266425 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 28681150 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 59947575 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 117500385 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 26956427 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 22775090 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 49731517 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 23743091 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 23504613 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 47247704 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 96979221 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 214479606 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 22615790 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 18570821 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 41186611 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 23239534 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 20877795 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 44117329 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 85303940 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 19670195 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 20453930 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 40124125 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 19745222 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 16883301 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 36628523 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 76752648 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 162056588 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 376536194 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 16742578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 18273850 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 35016428 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 13677046 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 15170775 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 28847821 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 63864249 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 15101327 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 12062281 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 27163608 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 13436605 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 11285696 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 24722301 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 51885909 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 115750158 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 12613561 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13180954 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 25794515 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11213339 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 11772726 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 22986065 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 48780580 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 11992593 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 11337017 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 23329610 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 10159991 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 11459926 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 21619917 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 44949527 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 93730107 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 209480265 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 586016459 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 20291602276 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 9803620 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 7522173 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 17325793 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 11883316 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 6812533 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 18695849 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 36021642 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 11157299 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 8381765 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 19539064 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8354523 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 8290709 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 16645232 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 36184296 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 72205938 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 7832604 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 6605289 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 14437893 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 7732418 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 7286841 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 15019259 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 29457152 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 6535725 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 5971754 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 12507479 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 5619495 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 5744636 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 11364131 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 23871610 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 53328762 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 125534700 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6183868 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6138829 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 12322697 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5057587 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5308699 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 10366286 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 22688983 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 4597980 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4434155 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 9032135 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5039750 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 5464623 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 10504373 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 19536508 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 42225491 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3260765 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 3835220 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 7095985 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 4672039 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 3869507 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 8541546 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 15637531 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 3917068 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3485611 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 7402679 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4003486 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3210908 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7214394 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 14617073 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 30254604 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 72480095 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 198014795 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3419783 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3203010 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 6622793 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 2825454 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2704754 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 5530208 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 12153001 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2444050 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2605208 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5049258 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2546945 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2174574 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 4721519 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 9770777 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 21923778 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2129046 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2175261 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4304307 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 1900723 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1703287 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 3604010 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 7908317 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1610725 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1636151 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3246876 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1579448 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1624218 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3203666 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 6450542 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 14358859 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 36282637 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1445822 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1206180 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2652002 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 863095 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 906179 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 1769274 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4421276 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 856110 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 860719 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1716829 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 753294 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 765629 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1518923 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3235752 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 7657028 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 588493 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 580320 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1168813 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 359176 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 364702 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 723878 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 1892691 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 322431 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 172395 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 494826 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 112578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 36136 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 148714 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 643540 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2536231 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 10193259 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 46475896 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 244490691 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 20536092967 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false true true false) 0 length = 20536092967 := part_0_21846

end ChebThreeTable3

namespace ChebThreeTable4

open ChebThree

private def f := score false false false true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 10099524118 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1395030788 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 11494554906 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 709311608 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 565888846 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1275200454 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 12769755360 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 415236381 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 270172774 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 685409155 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 263490706 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 215744448 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 479235154 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1164644309 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 13934399669 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 202312648 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 170466960 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 372779608 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 140986578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 140565727 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 281552305 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 654331913 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 111496398 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 102316537 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 213812935 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 96486339 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 91575125 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 188061464 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 401874399 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 1056206312 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 14990605981 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 85178075 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 79384608 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 164562683 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 80811809 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 59907820 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 140719629 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 305282312 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 65984321 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 57172368 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 123156689 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 49201133 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 61820832 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 111021965 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 234178654 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 539460966 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 50993315 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 54812715 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 105806030 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 48249409 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 45969393 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 94218802 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 200024832 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 46694586 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 40232505 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 86927091 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 31838285 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 37793155 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 69631440 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 156558531 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 356583363 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 896044329 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 15886650310 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 36178425 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 26645770 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 62824195 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 34066452 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 31420619 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 65487071 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 128311266 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 28908096 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 25293187 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 54201283 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 25561144 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 26440620 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 52001764 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 106203047 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 234514313 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 25457561 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 20748580 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 46206141 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 25889645 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 23939399 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 49829044 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 96035185 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 20646610 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 21882927 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 42529537 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 21146298 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 18220992 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 39367290 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 81896827 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 177932012 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 412446325 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 20180834 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 20780133 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 40960967 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 15287552 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 15944538 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 31232090 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 72193057 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 15857774 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 13883255 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 29741029 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 15207500 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 12658695 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 27866195 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 57607224 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 129800281 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 14610616 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13490773 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 28101389 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 12460607 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 12075635 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 24536242 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 52637631 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 12579074 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 12188507 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 24767581 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 11254790 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 12269533 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 23524323 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 48291904 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 100929535 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 230729816 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 643176141 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 16529826451 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 11352610 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 8520893 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 19873503 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 13102768 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 7280949 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 20383717 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 40257220 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 12071136 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 9263849 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 21334985 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8993512 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 8707469 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 17700981 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 39035966 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 79293186 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 9034742 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 7769992 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 16804734 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 8297165 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 8195322 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 16492487 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 33297221 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 7239219 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 6485521 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 13724740 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 6613689 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 6386077 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 12999766 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 26724506 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 60021727 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 139314913 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6495989 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6287164 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 12783153 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5777098 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5725317 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 11502415 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 24285568 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 5140912 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4950077 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 10090989 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5539473 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 6074516 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 11613989 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 21704978 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 45990546 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 4080003 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 4286378 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 8366381 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 5112267 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 4289567 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 9401834 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 17768215 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4422023 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3775015 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 8197038 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4097320 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3747809 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7845129 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 16042167 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 33810382 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 79800928 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 219115841 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3844047 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3615783 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 7459830 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 3217715 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 3007374 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 6225089 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 13684919 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2658970 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2947141 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5606111 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2743925 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2362132 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 5106057 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 10712168 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 24397087 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2423341 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2342542 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4765883 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2114263 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1954940 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 4069203 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 8835086 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1752806 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1810015 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3562821 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1706209 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1820126 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3526335 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 7089156 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 15924242 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 40321329 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1518974 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1373100 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2892074 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 1049710 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 991381 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 2041091 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4933165 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 984186 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 978790 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1962976 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 795664 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 841618 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1637282 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3600258 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 8533423 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 704175 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 594677 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1298852 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 381638 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 421796 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 803434 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 2102286 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 354503 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 194322 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 548825 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 121167 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 38614 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 159781 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 708606 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2810892 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 11344315 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 51665644 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 270781485 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 16800607936 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false false false true) 0 length = 16800607936 := part_0_21846

end ChebThreeTable4

namespace ChebThreeTable5

open ChebThree

private def f := score false true false true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 14654023369 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1208520284 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 15862543653 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 657390963 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 526619614 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1184010577 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 17046554230 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 386202276 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 240083172 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 626285448 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 244243218 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 199035756 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 443278974 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1069564422 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 18116118652 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 183755861 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 154133485 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 337889346 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 131969795 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 127472450 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 259442245 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 597331591 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 106637416 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 93413231 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 200050647 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 94356493 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 85757784 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 180114277 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 380164924 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 977496515 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 19093615167 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 76296842 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 67828320 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 144125162 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 74603666 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 55560289 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 130163955 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 274289117 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 63234988 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 50730418 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 113965406 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 49201133 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 54801271 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 104002404 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 217967810 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 492256927 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 46516586 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 50532236 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 97048822 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 44232548 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 44050655 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 88283203 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 185332025 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 43033529 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 36723486 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 79757015 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 30179913 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 35391260 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 65571173 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 145328188 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 330660213 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 822917140 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 19916532307 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 33094383 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 25161561 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 58255944 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 29828002 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 29361803 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 59189805 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 117445749 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 28256623 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 23394274 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 51650897 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 24344811 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 22922257 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 47267068 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 98917965 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 216363714 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 23182393 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 18570821 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 41753214 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 23255411 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 21896129 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 45151540 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 86904754 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 19182298 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 19971978 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 39154276 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 20219532 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 16883301 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 37102833 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 76257109 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 163161863 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 379525577 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 17605400 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 18696844 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 36302244 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 13672978 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 15166728 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 28839706 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 65141950 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 14729356 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 12792931 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 27522287 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 13436605 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 11285696 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 24722301 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 52244588 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 117386538 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 12946324 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 12853777 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 25800101 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11832712 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 11469896 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 23302608 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 49102709 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 11410232 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 11337634 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 22747866 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 10430546 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 11729350 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 22159896 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 44907762 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 94010471 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 211397009 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 590922586 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 20507454893 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 10060924 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 7768557 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 17829481 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 11884562 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 6582214 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 18466776 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 36296257 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 11157299 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 8380695 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 19537994 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8350478 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 7879312 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 16229790 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 35767784 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 72064041 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 8234682 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 6991002 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 15225684 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 7731143 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 7284267 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 15015410 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 30241094 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 6713074 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 5971416 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 12684490 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 5785892 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 5904030 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 11689922 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 24374412 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 54615506 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 126679547 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 5876591 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6138829 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 12015420 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5054703 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5308699 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 10363402 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 22378822 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 4597980 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4429800 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 9027780 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5163417 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 5466553 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 10629970 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 19657750 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 42036572 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3495807 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 3835220 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 7331027 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 4894108 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 3869648 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 8763756 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 16094783 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4017252 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3388292 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 7405544 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 3908899 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3301192 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7210091 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 14615635 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 30710418 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 72746990 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 199426537 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3504538 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3286846 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 6791384 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 2825454 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2704337 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 5529791 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 12321175 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2443854 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2604733 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5048587 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2546945 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2174574 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 4721519 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 9770106 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 22091281 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2188476 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2118568 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4307044 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 1954367 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1703732 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 3658099 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 7965143 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1658027 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1634657 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3292684 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1579448 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1624879 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3204327 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 6497011 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 14462154 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 36553435 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1445822 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1203964 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2649786 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 864029 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 906179 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 1770208 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4419994 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 881028 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 860719 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1741747 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 731957 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 785320 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1517277 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3259024 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 7679018 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 620309 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 580320 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1200629 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 359949 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 383801 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 743750 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 1944379 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 316573 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 167203 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 483776 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 114930 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 34697 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 149627 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 633403 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2577782 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 10256800 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 46810235 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 246236772 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 20753691665 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false true false true) 0 length = 20753691665 := part_0_21846

end ChebThreeTable5

namespace ChebThreeTable6

open ChebThree

private def f := score false false true true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 11015444578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1343982726 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 12359427304 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 695710633 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 537876829 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1233587462 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 13593014766 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 408185608 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 252488265 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 660673873 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 258940898 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 211726871 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 470667769 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1131341642 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 14724356408 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 198622898 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 167224617 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 365847515 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 138163395 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 135207512 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 273370907 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 639218422 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 111496398 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 100006170 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 211502568 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 94373358 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 89631398 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 184004756 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 395507324 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 1034725746 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 15759082154 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 83434455 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 74378331 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 157812786 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 77679802 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 59907820 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 137587622 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 295400408 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 63255487 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 54605956 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 117861443 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 47948330 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 59442990 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 107391320 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 225252763 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 520653171 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 48793785 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 52683641 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 101477426 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 47223537 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 45969393 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 93192930 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 194670356 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 43913689 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 37608812 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 81522501 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 30996200 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 36989103 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 67985303 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 149507804 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 344178160 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 864831331 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 16623913485 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 36178425 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 25175012 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 61353437 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 34066452 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 30739966 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 64806418 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 126159855 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 27607900 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 23392800 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 51000700 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 24959424 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 25862354 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 50821778 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 101822478 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 227982333 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 24323527 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 20748580 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 45072107 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 24831808 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 22921065 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 47752873 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 92824980 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 20646610 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 21882927 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 42529537 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 20218401 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 18220992 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 38439393 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 80968930 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 173793910 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 401776243 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 19318012 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 19944696 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 39262708 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 14888734 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 15559538 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 30448272 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 69710980 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 15478141 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 13152605 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 28630746 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 14848473 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 12658695 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 27507168 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 56137914 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 125848894 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 14277853 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13173597 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 27451450 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11841234 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 11775302 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 23616536 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 51067986 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 12579074 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 11907898 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 24486972 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 10710433 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 12000109 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 22710542 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 47197514 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 98265500 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 224114394 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 625890637 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 17249804122 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 10833469 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 7772341 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 18605810 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 12859387 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 6808829 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 19668216 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 38274026 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 12071136 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 9041059 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 21112195 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8781129 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 8707469 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 17488598 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 38600793 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 76874819 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 8632664 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 7384279 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 16016943 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 8109600 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 8015463 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 16125063 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 32142006 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 7061870 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 6145542 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 13207412 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 6447292 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 6066138 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 12513430 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 25720842 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 57862848 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 134737667 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6338879 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6287164 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 12626043 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 5634249 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5725317 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 11359566 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 23985609 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 5140912 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4559493 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 9700405 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5415806 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 5951808 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 11367614 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 21068019 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 45053628 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3844961 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 4286378 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 8131339 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 4782979 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 4185091 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 8968070 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 17099409 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 4321839 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3775015 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 8096854 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 4097320 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3657525 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7754845 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 15851699 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 32951108 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 78004736 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 212742403 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3759292 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3451673 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 7210965 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 3217715 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2856033 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 6073748 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 13284713 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2586225 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2879392 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 5465617 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2743925 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2362132 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 5106057 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 10571674 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 23856387 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2303629 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2286329 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4589958 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2008959 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1903881 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 3912840 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 8502798 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1705504 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1721534 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3427038 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1706209 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1781834 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3488043 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 6915081 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 15417879 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 39274266 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1518974 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1306265 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2825239 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 1017699 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 991381 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 2009080 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4834319 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 959268 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 978790 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1938058 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 795664 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 821927 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1617591 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3555649 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 8389968 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 655238 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 594677 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1249915 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 369440 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 402697 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 772137 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 2022052 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 338721 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 194322 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 533043 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 118815 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 38614 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 157429 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 690472 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2712524 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 11102492 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 50376758 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 263119161 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 17512923283 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false false true true) 0 length = 17512923283 := part_0_21846

end ChebThreeTable6

namespace ChebThreeTable7

open ChebThree

private def f := score false true true true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 15569943829 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1157472222 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 16727416051 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 643789988 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 508551822 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1152341810 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 17879757861 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 379151503 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 222398663 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 601550166 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 239693410 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 195018179 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 434711589 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1036261755 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 18916019616 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 180066111 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 150891142 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 330957253 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 129146612 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 124709569 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 253856181 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 584813434 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 106637416 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 91102864 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 197740280 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 92243512 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 83814057 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 176057569 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 373797849 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 958611283 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 19874630899 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 74553222 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 64490602 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 139043824 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 71471659 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 55560289 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 127031948 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 266075772 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 60506154 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 48164006 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 108670160 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 47948330 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 53619152 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 101567482 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 210237642 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 476313414 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 44317056 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 48403162 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 92720218 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 43206676 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 44050655 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 87257331 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 179977549 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 40252632 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 34099793 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 74352425 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 29337828 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 35391260 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 64729088 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 139081513 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 319059062 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 795372476 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 20670003375 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 33094383 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 23690803 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 56785186 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 29828002 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 28681150 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 58509152 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 115294338 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 26956427 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 22135983 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 49092410 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 23743091 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 22922257 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 46665348 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 95757758 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 211052096 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 22048359 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 18570821 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 40619180 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 22720428 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 20877795 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 43598223 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 84217403 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 19182298 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 19971978 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 39154276 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 19291635 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 16883301 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 36174936 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 75329212 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 159546615 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 370598711 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 16742578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 17861407 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 34603985 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 13274160 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 14781728 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 28055888 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 62659873 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 14349723 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 12062281 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 26412004 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 13436605 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 11285696 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 24722301 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 51134305 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 113794178 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 12613561 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 12536601 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 25150162 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 11213339 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 11469896 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 22683235 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 47833397 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 11410232 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 11057025 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 22467257 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 9886189 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 11459926 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 21346115 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 43813372 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 91646769 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 205440947 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 576039658 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 21246043033 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 9541783 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 7271779 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 16813562 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 11641181 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 6110094 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 17751275 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 34564837 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 11157299 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 8157905 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 19315204 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 8138095 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 7879312 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 16017407 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 35332611 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 69897448 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 7832604 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 6605289 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 14437893 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 7543578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 7104408 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 14647986 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 29085879 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 6535725 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 5631437 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 12167162 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 5619495 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 5744636 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 11364131 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 23531293 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 52617172 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 122514620 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 5719481 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6138829 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 11858310 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 4911854 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 5308699 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 10220553 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 22078863 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 4597980 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4171738 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 8769718 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5039750 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 5343845 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 10383595 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 19153313 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 41232176 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 3260765 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 3835220 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 7095985 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 4564820 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 3765172 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 8329992 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 15425977 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 3917068 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3388292 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 7305360 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 3908899 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3210908 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7119807 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 14425167 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 29851144 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 71083320 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 193597940 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3419783 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3122736 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 6542519 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 2825454 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 2629404 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 5454858 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 11997377 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 2371109 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2536984 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 4908093 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 2546945 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2174574 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 4721519 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 9629612 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 21626989 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2068764 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2062355 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4131119 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 1849063 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1652673 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 3501736 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 7632855 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1610725 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1546176 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3156901 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1579448 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1586587 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3166035 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 6322936 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 13955791 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 35582780 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1445822 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1171393 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2617215 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 832018 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 906179 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 1738197 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 4355412 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 856110 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 860719 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 1716829 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 731957 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 765629 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1497586 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3214415 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 7569827 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 571372 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 580320 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1151692 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 347751 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 364702 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 712453 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 1864145 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 308211 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 167203 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 475414 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 112578 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 34697 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 147275 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 622689 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2486834 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 10056661 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 45639441 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 239237381 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 21485280414 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score false true true true) 0 length = 21485280414 := part_0_21846

end ChebThreeTable7

namespace ChebThreeTable8

open ChebThree

private def f := score true false false false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_0_170 : block f 0 170 = 22118983106 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_170_171 : block f 170 171 = 1468211793 := by decide +kernel

private theorem part_0_341 : block f 0 341 = 23587194899 := join_blocks part_0_170 part_170_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_341_170 : block f 341 170 = 768399689 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_511_171 : block f 511 171 = 553886191 := by decide +kernel

private theorem part_341_341 : block f 341 341 = 1322285880 := join_blocks part_341_170 part_511_171

private theorem part_0_682 : block f 0 682 = 24909480779 := join_blocks part_0_341 part_341_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_682_170 : block f 682 170 = 408324909 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_852_171 : block f 852 171 = 327740586 := by decide +kernel

private theorem part_682_341 : block f 682 341 = 736065495 := join_blocks part_682_170 part_852_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1023_171 : block f 1023 171 = 250602620 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1194_171 : block f 1194 171 = 232967327 := by decide +kernel

private theorem part_1023_342 : block f 1023 342 = 483569947 := join_blocks part_1023_171 part_1194_171

private theorem part_682_683 : block f 682 683 = 1219635442 := join_blocks part_682_341 part_1023_342

private theorem part_0_1365 : block f 0 1365 = 26129116221 := join_blocks part_0_682 part_682_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1365_170 : block f 1365 170 = 188825739 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1535_171 : block f 1535 171 = 150864804 := by decide +kernel

private theorem part_1365_341 : block f 1365 341 = 339690543 := join_blocks part_1365_170 part_1535_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1706_170 : block f 1706 170 = 161803161 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_1876_171 : block f 1876 171 = 141280346 := by decide +kernel

private theorem part_1706_341 : block f 1706 341 = 303083507 := join_blocks part_1706_170 part_1876_171

private theorem part_1365_682 : block f 1365 682 = 642774050 := join_blocks part_1365_341 part_1706_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2047_170 : block f 2047 170 = 104290450 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2217_171 : block f 2217 171 = 126810351 := by decide +kernel

private theorem part_2047_341 : block f 2047 341 = 231100801 := join_blocks part_2047_170 part_2217_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2388_171 : block f 2388 171 = 90458172 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2559_171 : block f 2559 171 = 95323201 := by decide +kernel

private theorem part_2388_342 : block f 2388 342 = 185781373 := join_blocks part_2388_171 part_2559_171

private theorem part_2047_683 : block f 2047 683 = 416882174 := join_blocks part_2047_341 part_2388_342

private theorem part_1365_1365 : block f 1365 1365 = 1059656224 := join_blocks part_1365_682 part_2047_683

private theorem part_0_2730 : block f 0 2730 = 27188772445 := join_blocks part_0_1365 part_1365_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2730_170 : block f 2730 170 = 95760413 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_2900_171 : block f 2900 171 = 86151013 := by decide +kernel

private theorem part_2730_341 : block f 2730 341 = 181911426 := join_blocks part_2730_170 part_2900_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3071_170 : block f 3071 170 = 71256666 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3241_171 : block f 3241 171 = 70161339 := by decide +kernel

private theorem part_3071_341 : block f 3071 341 = 141418005 := join_blocks part_3071_170 part_3241_171

private theorem part_2730_682 : block f 2730 682 = 323329431 := join_blocks part_2730_341 part_3071_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3412_170 : block f 3412 170 = 64596889 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3582_171 : block f 3582 171 = 63552291 := by decide +kernel

private theorem part_3412_341 : block f 3412 341 = 128149180 := join_blocks part_3412_170 part_3582_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3753_171 : block f 3753 171 = 51601470 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_3924_171 : block f 3924 171 = 59522794 := by decide +kernel

private theorem part_3753_342 : block f 3753 342 = 111124264 := join_blocks part_3753_171 part_3924_171

private theorem part_3412_683 : block f 3412 683 = 239273444 := join_blocks part_3412_341 part_3753_342

private theorem part_2730_1365 : block f 2730 1365 = 562602875 := join_blocks part_2730_682 part_3412_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4095_170 : block f 4095 170 = 54399978 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4265_171 : block f 4265 171 = 52840722 := by decide +kernel

private theorem part_4095_341 : block f 4095 341 = 107240700 := join_blocks part_4095_170 part_4265_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4436_171 : block f 4436 171 = 44215756 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4607_171 : block f 4607 171 = 48805006 := by decide +kernel

private theorem part_4436_342 : block f 4436 342 = 93020762 := join_blocks part_4436_171 part_4607_171

private theorem part_4095_683 : block f 4095 683 = 200261462 := join_blocks part_4095_341 part_4436_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4778_170 : block f 4778 170 = 43912868 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_4948_171 : block f 4948 171 = 38510730 := by decide +kernel

private theorem part_4778_341 : block f 4778 341 = 82423598 := join_blocks part_4778_170 part_4948_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5119_171 : block f 5119 171 = 40285987 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5290_171 : block f 5290 171 = 36983159 := by decide +kernel

private theorem part_5119_342 : block f 5119 342 = 77269146 := join_blocks part_5119_171 part_5290_171

private theorem part_4778_683 : block f 4778 683 = 159692744 := join_blocks part_4778_341 part_5119_342

private theorem part_4095_1366 : block f 4095 1366 = 359954206 := join_blocks part_4095_683 part_4778_683

private theorem part_2730_2731 : block f 2730 2731 = 922557081 := join_blocks part_2730_1365 part_4095_1366

private theorem part_0_5461 : block f 0 5461 = 28111329526 := join_blocks part_0_2730 part_2730_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5461_170 : block f 5461 170 = 37710651 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5631_171 : block f 5631 171 = 38476459 := by decide +kernel

private theorem part_5461_341 : block f 5461 341 = 76187110 := join_blocks part_5461_170 part_5631_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5802_170 : block f 5802 170 = 27717765 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_5972_171 : block f 5972 171 = 29384362 := by decide +kernel

private theorem part_5802_341 : block f 5802 341 = 57102127 := join_blocks part_5802_170 part_5972_171

private theorem part_5461_682 : block f 5461 682 = 133289237 := join_blocks part_5461_341 part_5802_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6143_170 : block f 6143 170 = 32199529 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6313_171 : block f 6313 171 = 28436119 := by decide +kernel

private theorem part_6143_341 : block f 6143 341 = 60635648 := join_blocks part_6143_170 part_6313_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6484_171 : block f 6484 171 = 23750531 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6655_171 : block f 6655 171 = 26458920 := by decide +kernel

private theorem part_6484_342 : block f 6484 342 = 50209451 := join_blocks part_6484_171 part_6655_171

private theorem part_6143_683 : block f 6143 683 = 110845099 := join_blocks part_6143_341 part_6484_342

private theorem part_5461_1365 : block f 5461 1365 = 244134336 := join_blocks part_5461_682 part_6143_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6826_170 : block f 6826 170 = 23218557 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_6996_171 : block f 6996 171 = 25157695 := by decide +kernel

private theorem part_6826_341 : block f 6826 341 = 48376252 := join_blocks part_6826_170 part_6996_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7167_171 : block f 7167 171 = 24757082 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7338_171 : block f 7338 171 = 22366992 := by decide +kernel

private theorem part_7167_342 : block f 7167 342 = 47124074 := join_blocks part_7167_171 part_7338_171

private theorem part_6826_683 : block f 6826 683 = 95500326 := join_blocks part_6826_341 part_7167_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7509_170 : block f 7509 170 = 21163525 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7679_171 : block f 7679 171 = 22331424 := by decide +kernel

private theorem part_7509_341 : block f 7509 341 = 43494949 := join_blocks part_7509_170 part_7679_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_7850_171 : block f 7850 171 = 18857431 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8021_171 : block f 8021 171 = 19114088 := by decide +kernel

private theorem part_7850_342 : block f 7850 342 = 37971519 := join_blocks part_7850_171 part_8021_171

private theorem part_7509_683 : block f 7509 683 = 81466468 := join_blocks part_7509_341 part_7850_342

private theorem part_6826_1366 : block f 6826 1366 = 176966794 := join_blocks part_6826_683 part_7509_683

private theorem part_5461_2731 : block f 5461 2731 = 421101130 := join_blocks part_5461_1365 part_6826_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8192_170 : block f 8192 170 = 18499950 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8362_171 : block f 8362 171 = 21618742 := by decide +kernel

private theorem part_8192_341 : block f 8192 341 = 40118692 := join_blocks part_8192_170 part_8362_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8533_170 : block f 8533 170 = 16082937 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8703_171 : block f 8703 171 = 19474744 := by decide +kernel

private theorem part_8533_341 : block f 8533 341 = 35557681 := join_blocks part_8533_170 part_8703_171

private theorem part_8192_682 : block f 8192 682 = 75676373 := join_blocks part_8192_341 part_8533_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_8874_170 : block f 8874 170 = 15828036 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9044_171 : block f 9044 171 = 13885191 := by decide +kernel

private theorem part_8874_341 : block f 8874 341 = 29713227 := join_blocks part_8874_170 part_9044_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9215_171 : block f 9215 171 = 16622683 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9386_171 : block f 9386 171 = 15076652 := by decide +kernel

private theorem part_9215_342 : block f 9215 342 = 31699335 := join_blocks part_9215_171 part_9386_171

private theorem part_8874_683 : block f 8874 683 = 61412562 := join_blocks part_8874_341 part_9215_342

private theorem part_8192_1365 : block f 8192 1365 = 137088935 := join_blocks part_8192_682 part_8874_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9557_170 : block f 9557 170 = 15568011 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9727_171 : block f 9727 171 = 13507012 := by decide +kernel

private theorem part_9557_341 : block f 9557 341 = 29075023 := join_blocks part_9557_170 part_9727_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_9898_171 : block f 9898 171 = 14018923 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10069_171 : block f 10069 171 = 15109116 := by decide +kernel

private theorem part_9898_342 : block f 9898 342 = 29128039 := join_blocks part_9898_171 part_10069_171

private theorem part_9557_683 : block f 9557 683 = 58203062 := join_blocks part_9557_341 part_9898_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10240_170 : block f 10240 170 = 12877955 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10410_171 : block f 10410 171 = 12767955 := by decide +kernel

private theorem part_10240_341 : block f 10240 341 = 25645910 := join_blocks part_10240_170 part_10410_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10581_171 : block f 10581 171 = 13174579 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10752_171 : block f 10752 171 = 10387378 := by decide +kernel

private theorem part_10581_342 : block f 10581 342 = 23561957 := join_blocks part_10581_171 part_10752_171

private theorem part_10240_683 : block f 10240 683 = 49207867 := join_blocks part_10240_341 part_10581_342

private theorem part_9557_1366 : block f 9557 1366 = 107410929 := join_blocks part_9557_683 part_10240_683

private theorem part_8192_2731 : block f 8192 2731 = 244499864 := join_blocks part_8192_1365 part_9557_1366

private theorem part_5461_5462 : block f 5461 5462 = 665600994 := join_blocks part_5461_2731 part_8192_2731

private theorem part_0_10923 : block f 0 10923 = 28776930520 := join_blocks part_0_5461 part_5461_5462

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_10923_170 : block f 10923 170 = 11102103 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11093_171 : block f 11093 171 = 10514560 := by decide +kernel

private theorem part_10923_341 : block f 10923 341 = 21616663 := join_blocks part_10923_170 part_11093_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11264_170 : block f 11264 170 = 10653061 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11434_171 : block f 11434 171 = 11058925 := by decide +kernel

private theorem part_11264_341 : block f 11264 341 = 21711986 := join_blocks part_11264_170 part_11434_171

private theorem part_10923_682 : block f 10923 682 = 43328649 := join_blocks part_10923_341 part_11264_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11605_170 : block f 11605 170 = 9342927 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11775_171 : block f 11775 171 = 9948180 := by decide +kernel

private theorem part_11605_341 : block f 11605 341 = 19291107 := join_blocks part_11605_170 part_11775_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_11946_171 : block f 11946 171 = 9185492 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12117_171 : block f 12117 171 = 7870578 := by decide +kernel

private theorem part_11946_342 : block f 11946 342 = 17056070 := join_blocks part_11946_171 part_12117_171

private theorem part_11605_683 : block f 11605 683 = 36347177 := join_blocks part_11605_341 part_11946_342

private theorem part_10923_1365 : block f 10923 1365 = 79675826 := join_blocks part_10923_682 part_11605_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12288_170 : block f 12288 170 = 7016711 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12458_171 : block f 12458 171 = 8755982 := by decide +kernel

private theorem part_12288_341 : block f 12288 341 = 15772693 := join_blocks part_12288_170 part_12458_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12629_170 : block f 12629 170 = 8488615 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12799_171 : block f 12799 171 = 7833036 := by decide +kernel

private theorem part_12629_341 : block f 12629 341 = 16321651 := join_blocks part_12629_170 part_12799_171

private theorem part_12288_682 : block f 12288 682 = 32094344 := join_blocks part_12288_341 part_12629_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_12970_170 : block f 12970 170 = 7586463 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13140_171 : block f 13140 171 = 7502596 := by decide +kernel

private theorem part_12970_341 : block f 12970 341 = 15089059 := join_blocks part_12970_170 part_13140_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13311_171 : block f 13311 171 = 6934631 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13482_171 : block f 13482 171 = 6244452 := by decide +kernel

private theorem part_13311_342 : block f 13311 342 = 13179083 := join_blocks part_13311_171 part_13482_171

private theorem part_12970_683 : block f 12970 683 = 28268142 := join_blocks part_12970_341 part_13311_342

private theorem part_12288_1365 : block f 12288 1365 = 60362486 := join_blocks part_12288_682 part_12970_683

private theorem part_10923_2730 : block f 10923 2730 = 140038312 := join_blocks part_10923_1365 part_12288_1365

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13653_170 : block f 13653 170 = 6508398 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13823_171 : block f 13823 171 = 6879816 := by decide +kernel

private theorem part_13653_341 : block f 13653 341 = 13388214 := join_blocks part_13653_170 part_13823_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_13994_170 : block f 13994 170 = 6069812 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14164_171 : block f 14164 171 = 6434523 := by decide +kernel

private theorem part_13994_341 : block f 13994 341 = 12504335 := join_blocks part_13994_170 part_14164_171

private theorem part_13653_682 : block f 13653 682 = 25892549 := join_blocks part_13653_341 part_13994_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14335_170 : block f 14335 170 = 5541068 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14505_171 : block f 14505 171 = 4822113 := by decide +kernel

private theorem part_14335_341 : block f 14335 341 = 10363181 := join_blocks part_14335_170 part_14505_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14676_171 : block f 14676 171 = 5033812 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_14847_171 : block f 14847 171 = 4854931 := by decide +kernel

private theorem part_14676_342 : block f 14676 342 = 9888743 := join_blocks part_14676_171 part_14847_171

private theorem part_14335_683 : block f 14335 683 = 20251924 := join_blocks part_14335_341 part_14676_342

private theorem part_13653_1365 : block f 13653 1365 = 46144473 := join_blocks part_13653_682 part_14335_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15018_170 : block f 15018 170 = 4913928 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15188_171 : block f 15188 171 = 4853088 := by decide +kernel

private theorem part_15018_341 : block f 15018 341 = 9767016 := join_blocks part_15018_170 part_15188_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15359_171 : block f 15359 171 = 5318397 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15530_171 : block f 15530 171 = 3973923 := by decide +kernel

private theorem part_15359_342 : block f 15359 342 = 9292320 := join_blocks part_15359_171 part_15530_171

private theorem part_15018_683 : block f 15018 683 = 19059336 := join_blocks part_15018_341 part_15359_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15701_170 : block f 15701 170 = 3725050 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_15871_171 : block f 15871 171 = 3771093 := by decide +kernel

private theorem part_15701_341 : block f 15701 341 = 7496143 := join_blocks part_15701_170 part_15871_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16042_171 : block f 16042 171 = 3995879 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16213_171 : block f 16213 171 = 3567371 := by decide +kernel

private theorem part_16042_342 : block f 16042 342 = 7563250 := join_blocks part_16042_171 part_16213_171

private theorem part_15701_683 : block f 15701 683 = 15059393 := join_blocks part_15701_341 part_16042_342

private theorem part_15018_1366 : block f 15018 1366 = 34118729 := join_blocks part_15018_683 part_15701_683

private theorem part_13653_2731 : block f 13653 2731 = 80263202 := join_blocks part_13653_1365 part_15018_1366

private theorem part_10923_5461 : block f 10923 5461 = 220301514 := join_blocks part_10923_2730 part_13653_2731

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16384_170 : block f 16384 170 = 3596447 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16554_171 : block f 16554 171 = 3362976 := by decide +kernel

private theorem part_16384_341 : block f 16384 341 = 6959423 := join_blocks part_16384_170 part_16554_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16725_170 : block f 16725 170 = 2995824 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_16895_171 : block f 16895 171 = 3379683 := by decide +kernel

private theorem part_16725_341 : block f 16725 341 = 6375507 := join_blocks part_16725_170 part_16895_171

private theorem part_16384_682 : block f 16384 682 = 13334930 := join_blocks part_16384_341 part_16725_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17066_170 : block f 17066 170 = 3728735 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17236_171 : block f 17236 171 = 2393449 := by decide +kernel

private theorem part_17066_341 : block f 17066 341 = 6122184 := join_blocks part_17066_170 part_17236_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17407_171 : block f 17407 171 = 3061682 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17578_171 : block f 17578 171 = 2548240 := by decide +kernel

private theorem part_17407_342 : block f 17407 342 = 5609922 := join_blocks part_17407_171 part_17578_171

private theorem part_17066_683 : block f 17066 683 = 11732106 := join_blocks part_17066_341 part_17407_342

private theorem part_16384_1365 : block f 16384 1365 = 25067036 := join_blocks part_16384_682 part_17066_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17749_170 : block f 17749 170 = 2653621 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_17919_171 : block f 17919 171 = 2295304 := by decide +kernel

private theorem part_17749_341 : block f 17749 341 = 4948925 := join_blocks part_17749_170 part_17919_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18090_171 : block f 18090 171 = 2433357 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18261_171 : block f 18261 171 = 1903825 := by decide +kernel

private theorem part_18090_342 : block f 18090 342 = 4337182 := join_blocks part_18090_171 part_18261_171

private theorem part_17749_683 : block f 17749 683 = 9286107 := join_blocks part_17749_341 part_18090_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18432_170 : block f 18432 170 = 1931313 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18602_171 : block f 18602 171 = 1727929 := by decide +kernel

private theorem part_18432_341 : block f 18432 341 = 3659242 := join_blocks part_18432_170 part_18602_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18773_171 : block f 18773 171 = 1990978 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_18944_171 : block f 18944 171 = 1669386 := by decide +kernel

private theorem part_18773_342 : block f 18773 342 = 3660364 := join_blocks part_18773_171 part_18944_171

private theorem part_18432_683 : block f 18432 683 = 7319606 := join_blocks part_18432_341 part_18773_342

private theorem part_17749_1366 : block f 17749 1366 = 16605713 := join_blocks part_17749_683 part_18432_683

private theorem part_16384_2731 : block f 16384 2731 = 41672749 := join_blocks part_16384_1365 part_17749_1366

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19115_170 : block f 19115 170 = 1411136 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19285_171 : block f 19285 171 = 1512409 := by decide +kernel

private theorem part_19115_341 : block f 19115 341 = 2923545 := join_blocks part_19115_170 part_19285_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19456_170 : block f 19456 170 = 1174354 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19626_171 : block f 19626 171 = 1139570 := by decide +kernel

private theorem part_19456_341 : block f 19456 341 = 2313924 := join_blocks part_19456_170 part_19626_171

private theorem part_19115_682 : block f 19115 682 = 5237469 := join_blocks part_19115_341 part_19456_341

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19797_170 : block f 19797 170 = 1138361 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_19967_171 : block f 19967 171 = 988017 := by decide +kernel

private theorem part_19797_341 : block f 19797 341 = 2126378 := join_blocks part_19797_170 part_19967_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20138_171 : block f 20138 171 = 989374 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20309_171 : block f 20309 171 = 722257 := by decide +kernel

private theorem part_20138_342 : block f 20138 342 = 1711631 := join_blocks part_20138_171 part_20309_171

private theorem part_19797_683 : block f 19797 683 = 3838009 := join_blocks part_19797_341 part_20138_342

private theorem part_19115_1365 : block f 19115 1365 = 9075478 := join_blocks part_19115_682 part_19797_683

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20480_170 : block f 20480 170 = 618035 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20650_171 : block f 20650 171 = 575682 := by decide +kernel

private theorem part_20480_341 : block f 20480 341 = 1193717 := join_blocks part_20480_170 part_20650_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20821_171 : block f 20821 171 = 590807 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_20992_171 : block f 20992 171 = 337218 := by decide +kernel

private theorem part_20821_342 : block f 20821 342 = 928025 := join_blocks part_20821_171 part_20992_171

private theorem part_20480_683 : block f 20480 683 = 2121742 := join_blocks part_20480_341 part_20821_342

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21163_170 : block f 21163 170 = 326003 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21333_171 : block f 21333 171 = 185584 := by decide +kernel

private theorem part_21163_341 : block f 21163 341 = 511587 := join_blocks part_21163_170 part_21333_171

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21504_171 : block f 21504 171 = 143612 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem part_21675_171 : block f 21675 171 = 42474 := by decide +kernel

private theorem part_21504_342 : block f 21504 342 = 186086 := join_blocks part_21504_171 part_21675_171

private theorem part_21163_683 : block f 21163 683 = 697673 := join_blocks part_21163_341 part_21504_342

private theorem part_20480_1366 : block f 20480 1366 = 2819415 := join_blocks part_20480_683 part_21163_683

private theorem part_19115_2731 : block f 19115 2731 = 11894893 := join_blocks part_19115_1365 part_20480_1366

private theorem part_16384_5462 : block f 16384 5462 = 53567642 := join_blocks part_16384_2731 part_19115_2731

private theorem part_10923_10923 : block f 10923 10923 = 273869156 := join_blocks part_10923_5461 part_16384_5462

private theorem part_0_21846 : block f 0 21846 = 29050799676 := join_blocks part_0_10923 part_10923_10923

theorem total : block (score true false false false) 0 length = 29050799676 := part_0_21846

end ChebThreeTable8

namespace ChebThree
theorem table (x y z : Bool) : block (score false x y z) 0 length ≤ 21485280414 := by
  cases x <;> cases y <;> cases z
  · rw [ChebThreeTable0.total]; decide
  · rw [ChebThreeTable4.total]; decide
  · rw [ChebThreeTable2.total]; decide
  · rw [ChebThreeTable6.total]; decide
  · rw [ChebThreeTable1.total]; decide
  · rw [ChebThreeTable5.total]; decide
  · rw [ChebThreeTable3.total]; decide
  · rw [ChebThreeTable7.total]
end ChebThree

namespace ChebThree
open Finset

theorem bound_of_classes {n : ℕ} (hn : 1<n) (cl : ∀ b : Bool, ∀ p ∈ part n b, p≠3 → p%12=(if b then 11 else 1))
    (hc : Cond n) (pos : Bool) (cap : ℕ)
    (cert : block (score pos (mask n 13) (mask n 37) (mask n 61)) 0 length ≤ cap) :
    scale * (∑ p ∈ (part n pos).erase 3, n/p) ≤ n*(n.primeFactors.card*baseline+cap) := by
  let S := (part n pos).erase 3
  have point (p : ℕ) (hp : p ∈ S) : scale*(n/p) ≤ n*(baseline+excess p) := by
    have pm := (mem_filter.mp (mem_erase.mp hp).2).1
    have pp := (Nat.prime_of_mem_primeFactors pm).pos
    have he := Nat.mod_add_div (scale+p-1) p
    have hr := Nat.mod_lt (scale+p-1) pp
    have upper : scale ≤ p*((scale+p-1)/p) := by omega
    have ceil : (scale+p-1)/p ≤ baseline+excess p := by unfold excess; omega
    calc
      _ ≤ (p*(baseline+excess p))*(n/p) :=
        Nat.mul_le_mul_right _ (upper.trans (Nat.mul_le_mul_left _ ceil))
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors pm)]
  have hsum := (progression_of_classes hn cl hc pos).trans cert
  have hcard : S.card ≤ n.primeFactors.card := (card_erase_le).trans (card_filter_le ..)
  change scale*(∑ p ∈ S, n/p) ≤ _
  calc
    _ ≤ ∑ p ∈ S, n*(baseline+excess p) := by rw [mul_sum]; exact sum_le_sum point
    _ = n*(S.card*baseline + ∑ p ∈ S, excess p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hcard) hsum)

theorem large_support {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n)
    (three : 3 ∣ n) (least : 5 ≤ n.primeFactors.card) (hc : Cond n)
    (negTable : ∀ x y z, block (score false x y z) 0 length ≤ 21485280414)
    (posTable : block (score true false false false) 0 length = 29050799676) :
    5421 < n.primeFactors.card := by
  by_contra! small
  let P := ∑ p ∈ part n true, n/p
  let N := ∑ p ∈ part n false, n/p
  let R := ∑ p ∈ (part n true).erase 3, n/p
  have split : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = (P:ℤ)-N := by
    dsimp only [P,N,part]
    rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p-1 ∣ n-1 <;> simp [h,sign]
  have d := integral sq hc
  rw [split] at d
  have hthree := (basic hn odd three hc).1
  have add : P = n/3+R := (add_sum_erase _ _ hthree).symm
  have hfalse : 3 ∉ part n false := by
    intro mem
    have h := (mem_filter.mp mem).2
    rw [(mem_filter.mp hthree).2] at h
    exact Bool.noConfusion h
  have allpos : score true (mask n 13) (mask n 37) (mask n 61) = score true false false false := by
    funext j; simp [score]
  have pbound := bound_of_classes hn (fun b p mem other => classes (p := p) hn odd (basic hn odd three hc).2 (by omega) hc b mem other) hc true 29050799676 (by rw [allpos,posTable])
  change scale*R ≤ _ at pbound
  have nbound := bound_of_classes hn (fun b p mem other => classes (p := p) hn odd (basic hn odd three hc).2 (by omega) hc b mem other) hc false 21485280414 (negTable _ _ _)
  rw [erase_eq_of_notMem hfalse] at nbound
  change scale*N ≤ _ at nbound
  have limitN := nbound.trans (Nat.mul_le_mul_left n (Nat.add_le_add_right
    (Nat.mul_le_mul_right baseline small) 21485280414))
  have limitP := pbound.trans (Nat.mul_le_mul_left n (Nat.add_le_add_right
    (Nat.mul_le_mul_right baseline small) 29050799676))
  have triple : 3*(n/3)=n := Nat.mul_div_cancel' three
  have psmall : P < n := by norm_num only [scale,baseline,Nat.reduceMul,Nat.reduceAdd] at limitP; omega
  have prodMin : 3^n.primeFactors.card ≤ n := by
    have lower (p : ℕ) (h : p ∈ n.primeFactors) : 3 ≤ p := by
      have pp := Nat.prime_of_mem_primeFactors h
      have op := (Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)).symm ▸ odd)).2
      have lb := pp.two_le
      rw [Nat.odd_iff] at op
      omega
    have prod := Finset.prod_le_prod' lower
    simpa only [prod_const,Nat.prod_primeFactors_of_squarefree sq] using prod
  have gap : N+1 < n/3 := by
    by_cases big : 13 ≤ n.primeFactors.card
    · have size := (Nat.pow_le_pow_right (by decide : 0<3) big).trans prodMin
      norm_num only [scale,baseline,Nat.reduceMul,Nat.reduceAdd] at limitN
      norm_num at size
      omega
    · have mid : n.primeFactors.card ≤ 12 := by omega
      have ls := nbound.trans (Nat.mul_le_mul_left n (Nat.add_le_add_right
        (Nat.mul_le_mul_right baseline mid) 21485280414))
      have size := (Nat.pow_le_pow_right (by decide : 0<3) least).trans prodMin
      norm_num only [scale,baseline,Nat.reduceMul,Nat.reduceAdd] at ls
      norm_num at size
      omega
  have hab : 0 < (P:ℤ)-N-1 := by omega
  have hle := Int.le_of_dvd hab d
  omega


/-- A prime in one residue class modulo 12 has a reduced residue modulo the
wheel, except for primes dividing the wheel itself. -/
theorem wheel_count {S : Finset ℕ} {r T w : ℕ}
    (pr : ∀ p ∈ S, Nat.Prime p) (res : ∀ p ∈ S, p%12=r)
    (hw : 0<w) (cp : Nat.Coprime 12 w) (dw : w ∣ Nat.factorial 31) :
    (S.filter (· < T)).card ≤ (T/(12*w)+1)*w.totient+32 := by
  classical
  let A := (S.filter (· < T)).filter (· ∣ w)
  let B := (S.filter (· < T)).filter (fun p => ¬p ∣ w)
  have split : (S.filter (· < T)).card = A.card+B.card :=
    (card_filter_add_card_filter_not ..).symm
  have small : A.card ≤ 32 := by
    apply card_le_card_of_injOn (t := range 32) id _ (Set.injOn_id _)
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    apply mem_range.mpr
    change p < 32
    have := (pr p (mem_filter.mp hm).1).dvd_factorial.mp (hd.trans dw)
    omega
  let U := (range w).filter (w.Coprime ·)
  let f := fun p : ℕ => (p/(12*w), p%w)
  have big : B.card ≤ ((range (T/(12*w)+1)) ×ˢ U).card := by
    apply card_le_card_of_injOn f
    · intro p h
      obtain ⟨hmem,hd⟩ := mem_filter.mp h
      obtain ⟨hs,ht⟩ := mem_filter.mp hmem
      have cop := ((pr p hs).coprime_iff_not_dvd.mpr hd)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw), by change w.Coprime (p%w); exact ((ZMod.coprime_mod_iff_coprime p w).mpr cop).symm⟩⟩
    · intro p hp q hq h
      have eq₁ := congrArg Prod.fst h
      have eq₂ := congrArg Prod.snd h
      change p/(12*w)=q/(12*w) at eq₁
      change p%w=q%w at eq₂
      have eq₃ := (res p (mem_filter.mp (mem_filter.mp hp).1).1).trans
        (res q (mem_filter.mp (mem_filter.mp hq).1).1).symm
      have m : p%(12*w)=q%(12*w) := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨eq₃,eq₂⟩
      have a := Nat.mod_add_div p (12*w)
      rw [m,eq₁,Nat.mod_add_div] at a
      exact a.symm
  rw [card_product,card_range] at big
  change B.card ≤ _ * w.totient at big
  omega

/-- Integer ceiling of the scaled reciprocal, with the common floor weight removed. -/
private def tailWeight (w p : ℕ) := (scale+p-1)/p-w

theorem lower_weight {S : Finset ℕ} {v w T C : ℕ} (ht : scale ≤ T*w)
    (cnt : (S.filter (· < T)).card ≤ C) :
    (∑ p ∈ S, tailWeight w p) ≤ (∑ p ∈ S, tailWeight v p) + C*(v-w) := by
  have point (p : ℕ) (hp : p ∈ S) :
      tailWeight w p ≤ tailWeight v p + (if p<T then v-w else 0) := by
    by_cases h : p<T
    · simp only [h,if_true,tailWeight]; omega
    · have pp : 0<p := by
        by_contra! z
        have e : T=0 := by omega
        simp [e,scale] at ht
      have mul := ht.trans (Nat.mul_le_mul_right w (Nat.le_of_not_gt h))
      have a : scale+p-1 < (w+1)*p := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w]; omega
      have bound := (Nat.div_lt_iff_lt_mul pp).mpr a
      simp only [h,if_false,add_zero,tailWeight]
      omega
  have h := Finset.sum_le_sum point
  rw [sum_add_distrib] at h
  rw [← sum_filter] at h
  simp only [sum_const, smul_eq_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (v-w) cnt) _)



private theorem phi5 : Nat.totient 5 = 4 := Nat.totient_prime (by decide : Nat.Prime 5)
private theorem phi35 : Nat.totient 35 = 24 := by
  change Nat.totient (5*7) = _
  rw [Nat.totient_mul (by decide), phi5, Nat.totient_prime (by decide : Nat.Prime 7)]

private theorem phi385 : Nat.totient 385 = 240 := by
  change Nat.totient (35*11) = _
  rw [Nat.totient_mul (by decide), phi35, Nat.totient_prime (by decide : Nat.Prime 11)]

private theorem phi5005 : Nat.totient 5005 = 2880 := by
  change Nat.totient (385*13) = _
  rw [Nat.totient_mul (by decide), phi385, Nat.totient_prime (by decide : Nat.Prime 13)]

private theorem phi85085 : Nat.totient 85085 = 46080 := by
  change Nat.totient (5005*17) = _
  rw [Nat.totient_mul (by decide), phi5005, Nat.totient_prime (by decide : Nat.Prime 17)]

private theorem phi1616615 : Nat.totient 1616615 = 829440 := by
  change Nat.totient (85085*19) = _
  rw [Nat.totient_mul (by decide), phi85085, Nat.totient_prime (by decide : Nat.Prime 19)]

private theorem phi37182145 : Nat.totient 37182145 = 18247680 := by
  change Nat.totient (1616615*23) = _
  rw [Nat.totient_mul (by decide), phi1616615, Nat.totient_prime (by decide : Nat.Prime 23)]

private def countCap (T : ℕ) : ℕ :=
  min ((T/4620+1)*240+32) (min ((T/60060+1)*2880+32) (min ((T/1021020+1)*46080+32) (min ((T/19399380+1)*829440+32) ((T/446185740+1)*18247680+32) )))

theorem count_cap {S : Finset ℕ} {r T : ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (res : ∀ p ∈ S, p%12=r) : (S.filter (· < T)).card ≤ countCap T := by
  unfold countCap
  apply le_min
  · simpa only [phi385] using wheel_count (T:=T) (w:=385) pr res (by decide) (by decide) (by decide)
  apply le_min
  · simpa only [phi5005] using wheel_count (T:=T) (w:=5005) pr res (by decide) (by decide) (by decide)
  apply le_min
  · simpa only [phi85085] using wheel_count (T:=T) (w:=85085) pr res (by decide) (by decide) (by decide)
  apply le_min
  · simpa only [phi1616615] using wheel_count (T:=T) (w:=1616615) pr res (by decide) (by decide) (by decide)
  simpa only [phi37182145] using wheel_count (T:=T) (w:=37182145) pr res (by decide) (by decide) (by decide)

/-- Each stage lowers the common upper bound used beyond its reciprocal cutoff. -/
private def stages : ℕ → ℕ → ℕ × ℕ
  | 0, v => (v, 0)
  | j+1, v =>
    let w := max 1 (v-max 1 (v/64))
    let t := scale/w+1
    let later := stages j w
    (later.1, (v-w)*countCap t+later.2)

theorem stage_bound {S : Finset ℕ} {r : ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (res : ∀ p ∈ S, p%12=r) (j v : ℕ) :
    (∑ p ∈ S, tailWeight (stages j v).1 p) ≤
      (∑ p ∈ S, tailWeight v p) + (stages j v).2 := by
  induction j generalizing v with
  | zero => simp [stages]
  | succ j ih =>
    let w := max 1 (v-max 1 (v/64))
    let T := scale/w+1
    have wp : 0<w := Nat.lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
    have enough : scale ≤ T*w := by
      have eq := Nat.mod_add_div scale w
      have lt := Nat.mod_lt scale wp
      dsimp [T]
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (scale/w)]
      omega
    have first := lower_weight (v:=v) enough (count_cap (T:=T) pr res)
    have rest := ih w
    change (∑ p ∈ S, tailWeight (stages j w).1 p) ≤
      (∑ p ∈ S, tailWeight v p) + ((v-w)*countCap T + (stages j w).2)
    rw [Nat.mul_comm (v-w)]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem stage_total : stages 625 baseline = (3,36264256832) := by decide +kernel



theorem tail_bound_of_classes {n : ℕ} (hn : 1<n) (cl : ∀ b : Bool, ∀ p ∈ part n b, p≠3 → p%12=(if b then 11 else 1))
    (hc : Cond n) (pos : Bool) (cap : ℕ)
    (cert : block (score pos (mask n 13) (mask n 37) (mask n 61)) 0 length ≤ cap) :
    scale * (∑ p ∈ (part n pos).erase 3, n/p) ≤ n*(n.primeFactors.card*3+(cap+36264256832)) := by
  let S := (part n pos).erase 3
  have point (p : ℕ) (hp : p ∈ S) : scale*(n/p) ≤ n*(3+tailWeight 3 p) := by
    have pm := (mem_filter.mp (mem_erase.mp hp).2).1
    have pp := (Nat.prime_of_mem_primeFactors pm).pos
    have he := Nat.mod_add_div (scale+p-1) p
    have hr := Nat.mod_lt (scale+p-1) pp
    have upper : scale ≤ p*((scale+p-1)/p) := by omega
    have ceil : (scale+p-1)/p ≤ 3+tailWeight 3 p := by unfold tailWeight; omega
    calc
      _ ≤ (p*(3+tailWeight 3 p))*(n/p) :=
        Nat.mul_le_mul_right _ (upper.trans (Nat.mul_le_mul_left _ ceil))
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors pm)]
  have prime p (hp : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_erase.mp hp).2).1
  have res p (hp : p ∈ S) := cl pos p (mem_erase.mp hp).2 (mem_erase.mp hp).1
  have shift := stage_bound prime res 625 baseline
  rw [stage_total] at shift
  have initial := (progression_of_classes hn cl hc pos).trans cert
  change (∑ p ∈ S, tailWeight baseline p) ≤ cap at initial
  have hsum : (∑ p ∈ S, tailWeight 3 p) ≤ cap+36264256832 :=
    shift.trans (Nat.add_le_add_right initial _)
  have hcard : S.card ≤ n.primeFactors.card := (card_erase_le).trans (card_filter_le ..)
  change scale*(∑ p ∈ S, n/p) ≤ _
  calc
    _ ≤ ∑ p ∈ S, n*(3+tailWeight 3 p) := by rw [mul_sum]; exact sum_le_sum point
    _ = n*(S.card*3 + ∑ p ∈ S, tailWeight 3 p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hcard) hsum)

theorem quotient_bound {n : ℕ} (hn : 1<n) (odd : Odd n)
    (r : n%12=11) (hc : Cond n) (t : ℤ)
    (ht : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1+(n:ℤ)*t) :
    68719476736*|t| < 3*(n.primeFactors.card:ℤ)+65315056508 := by
  let P := ∑ p ∈ part n true, n/p
  let N := ∑ p ∈ part n false, n/p
  have split : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = (P:ℤ)-N := by
    dsimp only [P,N,part]
    rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p-1 ∣ n-1 <;> simp [h,sign]
  rw [split] at ht
  have none (b : Bool) : 3 ∉ part n b := by
    intro mem
    have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp mem).1
    omega
  have cl := fun b p mem other => classes (p := p) hn odd (by omega) (by omega) hc b mem other
  have eqpos : score true (mask n 13) (mask n 37) (mask n 61) = score true false false false := by
    funext j; simp [score]
  have hp := tail_bound_of_classes hn cl hc true 29050799676 (by rw [eqpos,ChebThreeTable8.total])
  have hq := tail_bound_of_classes hn cl hc false 21485280414 (table _ _ _)
  rw [erase_eq_of_notMem (none true)] at hp
  rw [erase_eq_of_notMem (none false)] at hq
  change scale*P ≤ _ at hp
  change scale*N ≤ _ at hq
  let k : ℤ := n.primeFactors.card
  have hp' : 68719476736*(P:ℤ) ≤ (n:ℤ)*(3*k+65315056508) := by
    dsimp [k]; exact_mod_cast (by simpa [scale,Nat.mul_comm] using hp :
      68719476736*P ≤ n*(3*n.primeFactors.card+65315056508))
  have hq' : 68719476736*(N:ℤ) ≤ (n:ℤ)*(3*k+57749537246) := by
    dsimp [k]; exact_mod_cast (by simpa [scale,Nat.mul_comm] using hq :
      68719476736*N ≤ n*(3*n.primeFactors.card+57749537246))
  have size : (11:ℤ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
  change 68719476736*|t| < 3*k+65315056508
  apply lt_of_mul_lt_mul_left (a := (n:ℤ)) _ (by positivity)
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [hp',ht,(Nat.cast_nonneg N : (0:ℤ) ≤ N)]
  · rw [abs_of_nonpos h]
    nlinarith only [hq',ht,(Nat.cast_nonneg P : (0:ℤ) ≤ P),size]

theorem billion_eleven_exact {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n)
    (r : n%12=11) (hc : Cond n) (small : n.primeFactors.card ≤ 1134806742) :
    (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ))=1 := by
  obtain ⟨t,ht⟩ := integral sq hc
  have sum : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1+(n:ℤ)*t := by omega
  have bound := quotient_bound hn odd r hc t sum
  have z : t=0 := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at bound; omega
    · rw [abs_of_nonpos h] at bound; omega
  simpa [z] using sum

end ChebThree

namespace SignedGiuga

theorem pair_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (f : ℕ → ℕ → ℤ) :
    (∏ p ∈ insert a s, ∏ q ∈ (insert a s).erase p, f p q) = (∏ p ∈ s, ∏ q ∈ s.erase p, f p q) * ∏ p ∈ s, (f a p * f p a) := by
  classical
  rw [Finset.prod_insert ha, Finset.erase_insert ha]
  have h (p : ℕ) (hp : p ∈ s) : (insert a s).erase p = insert a (s.erase p) := by
    exact Finset.erase_insert_of_ne (show a ≠ p from fun h => ha (h ▸ hp))
  have hr : (∏ p ∈ s, ∏ q ∈ (insert a s).erase p, f p q) =
      ∏ p ∈ s, (f p a * ∏ q ∈ s.erase p, f p q) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [h p hp, Finset.prod_insert (fun hh => ha (Finset.mem_of_mem_erase hh))]
  rw [hr, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem pair_sign {s : Finset ℕ} (f : ℕ → ℕ → ℤ)
    (hr : ∀ a ∈ s, ∀ p ∈ s, a ≠ p → f a p * f p a =
      if a % 4 = 3 ∧ p % 4 = 3 then -1 else 1) :
    (∏ p ∈ s, ∏ q ∈ s.erase p, f p q) = (-1 : ℤ) ^ ((s.filter (fun p => p % 4 = 3)).card).choose 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [pair_insert ha, ih (fun x hx y hy => hr x (by simp [hx]) y (by simp [hy]))]
    have he := Finset.prod_congr (s₁ := s) rfl (fun p hp =>
      hr a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp)))
    rw [he]
    by_cases h : a % 4 = 3
    · have heq : ((insert a s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card + 1 := by simp [ Finset.filter_insert, h,ha]
      rw [heq, Nat.choose_succ_succ, pow_add]
      simp only [h,true_and,Nat.choose_one_right]
      rw [← Finset.prod_filter]
      simp [ mul_comm]
    · simp [ Finset.filter_insert,h]

theorem reciprocity_pair {a p : ℕ} (ha : a.Prime) (hp : p.Prime)
    (ha2 : a ≠ 2) (hp2 : p ≠ 2) (hd : a ≠ p) :
    jacobiSym (a : ℤ) p * jacobiSym (p : ℤ) a =
      if a % 4 = 3 ∧ p % 4 = 3 then -1 else 1 := by
  let : Fact a.Prime := ⟨ha⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.quadratic_reciprocity ha2 hp2 hd]
  have hao := (ha.eq_two_or_odd.resolve_left ha2)
  have hpo := (hp.eq_two_or_odd.resolve_left hp2)
  rw [pow_mul]
  by_cases aa : a % 4 = 3
  · have hh : Odd (a/2) := by rw [Nat.odd_iff]; omega
    rw [hh.neg_one_pow]
    by_cases pp : p % 4 = 3
    · have hh' : Odd (p/2) := by rw [Nat.odd_iff]; omega
      simp [aa,pp,hh'.neg_one_pow]
    · have hh' : Even (p/2) := by rw [Nat.even_iff]; omega
      simp [aa,pp,hh'.neg_one_pow]
  · have hh : Even (a/2) := by rw [Nat.even_iff]; omega
    simp [aa,hh.neg_one_pow]

theorem product_row (s : Finset ℕ) (p : ℕ) :
    (∏ q ∈ s, jacobiSym (q : ℤ) p) = jacobiSym ((∏ q ∈ s, q : ℕ) : ℤ) p := by
  induction s using Finset.induction with
  | empty => simp [jacobiSym.one_left]
  | insert a s ha ih => simp [Finset.prod_insert ha,ih,jacobiSym.mul_left]

theorem reciprocity_support {n : ℕ} (hs : Squarefree n) (ho : Odd n) :
    (∏ p ∈ n.primeFactors, jacobiSym ((n / p : ℕ) : ℤ) p) =
      (-1 : ℤ) ^ ((n.primeFactors.filter (fun p => p % 4 = 3)).card).choose 2 := by
  have pair := pair_sign (s := n.primeFactors) (fun p q => jacobiSym (q : ℤ) p)
    (fun a ha p hp hap => by
      have A := Nat.mem_primeFactors.mp ha
      have P := Nat.mem_primeFactors.mp hp
      rw [mul_comm]
      exact reciprocity_pair A.1 P.1 (fun h => (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr (h ▸ A.2.1))) (fun h => (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr (h ▸ P.2.1))) hap)
  rw [← pair]
  apply Finset.prod_congr rfl
  intro p hp
  rw [product_row]
  have H := Finset.prod_erase_mul n.primeFactors (fun q => q) hp
  rw [Nat.prod_primeFactors_of_squarefree hs] at H
  have div : n / p = ∏ q ∈ n.primeFactors.erase p, q := by
    nth_rw 1 [← H]
    exact Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [div]

theorem residue_count (s : Finset ℕ) (h : ∀ p ∈ s, Odd p) :
    (∏ p ∈ s, p) % 4 = if (s.filter (fun p => p % 4 = 3)).card % 2 = 0 then 1 else 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    have ih' := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have ho := Nat.odd_iff.mp (h p (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hp, Nat.mul_mod,ih']
    by_cases hh : p % 4 = 3
    · have ht : ((insert p s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card + 1 := by simp [Finset.filter_insert,hh,hp]
      rw [ht,hh]; split_ifs <;> omega
    · have ht : ((insert p s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card := by simp [Finset.filter_insert,hh]
      have hh' : p % 4 = 1 := by omega
      rw [ht,hh']; split_ifs <;> decide

theorem choose_mod_four (t : ℕ) (h : (-1 : ℤ) ^ t.choose 2 = 1) : t % 4 < 2 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hs : t < 4
    · interval_cases t <;> norm_num [Nat.choose] at *
    · obtain ⟨k, rfl⟩ : ∃ k, t = k+4 := ⟨t-4, by omega⟩
      have hd : (k+4).choose 2 = k.choose 2 + 2*(2*k+3) := by
        have step (m : ℕ) : (m+1).choose 2 = m + m.choose 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
        rw [step (k+3),step (k+2),step (k+1),step k]
        ring
      rw [hd,pow_add,pow_mul] at h
      norm_num at h
      have hh := ih k (by omega) h
      omega

/-- For n = 3 mod 4, reciprocity forces one mod four prime factors that are three mod four. -/
theorem support_mod_four {n : ℕ} (hs : Squarefree n) (hn : n % 4 = 3)
    (hc : ∀ p ∈ n.primeFactors,
      Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1 ∨
      ((p+1) ∣ (n-1) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1))) :
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1 := by
  have ho : Odd n := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hn)
  have hodd (p : ℕ) (hp : p ∈ n.primeFactors) : Odd p := by
    exact ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hw (p : ℕ) (hp : p ∈ n.primeFactors) : jacobiSym ((n/p : ℕ) : ℤ) p = 1 := by
    rcases hc p hp with h | ⟨hd,h⟩
    · exact (jacobiSym.mod_left' h).trans (jacobiSym.one_left p)
    · have h3 : p % 4 ≠ 3 := by
        intro h3
        have h₄ : 4 ∣ p + 1 := by omega
        have := h₄.trans hd
        omega
      have h1 : p % 4 = 1 := by have := Nat.odd_iff.mp (hodd p hp); omega
      rw [jacobiSym.mod_left' h, jacobiSym.at_neg_one (hodd p hp)]
      exact ZMod.χ₄_nat_one_mod_four h1
  have he := reciprocity_support hs ho
  rw [Finset.prod_eq_one hw] at he
  have hlt := choose_mod_four _ he.symm
  have hm := residue_count _ hodd
  rw [Nat.prod_primeFactors_of_squarefree hs,hn] at hm
  split_ifs at hm <;> omega

end SignedGiuga
namespace SignedReconstruction

theorem reconstruct {m p : ℕ} (hm : Squarefree m) (hp : p < m) (s : Finset ℕ)
    (h : ∀ q ∈ m.primeFactors, Int.ModEq (q : ℤ) ((p : ℤ) * ((m/q : ℕ) : ℤ))
      (if q ∈ s then 1 else -1)) : let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
    ((d : ZMod m)⁻¹).val = p := by
  intro d
  have divis : (m : ℤ) ∣ 1 - d * p := by
    have pro : (∏ q ∈ m.primeFactors, (q : ℤ)) = m := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hm]
    conv_lhs => rw [← pro]
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hh
      exact ((Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
        (fun hab => hh ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors ha)
          (Nat.prime_of_mem_primeFactors hb)).mp hab))).isCoprime
    · intro q hq
      apply Int.ModEq.dvd
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      push_cast
      dsimp only [d]
      push_cast
      rw [Finset.sum_eq_single_of_mem q hq]
      · have hh := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h q hq)
        push_cast at hh
        by_cases hs : q ∈ s
        · simpa [hs,mul_comm] using hh
        · simp [hs] at hh ⊢
          linear_combination -hh
      · intro a ha hne
        have cop := (Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
          (fun h => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors ha)
            (Nat.prime_of_mem_primeFactors hq)).mp h))
        have dv : q ∣ m/a := Nat.dvd_div_of_mul_dvd (cop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors hq))
        rw [← Int.natCast_ediv, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr dv,mul_zero]
  have eqn := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_of_dvd divis)
  push_cast at eqn
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ eqn,ZMod.val_natCast_of_lt hp]

end SignedReconstruction
namespace SignedReconstruction

theorem plus_period (p m : ℤ) : p-1 ∣ p*m-1 ↔ p-1 ∣ m-1 := by
  rw [show p*m-1 = (p-1)*m+(m-1) by ring, dvd_add_right (dvd_mul_right _ _)]

theorem minus_period (p m : ℤ) : p+1 ∣ p*m-1 ↔ p+1 ∣ m+1 := by
  rw [show p*m-1 = (p+1)*m+(-(m+1)) by ring, dvd_add_right (dvd_mul_right _ _),dvd_neg]

theorem positive_lift {p m : ℤ} (per : p-1 ∣ p*m-1) (r : Int.ModEq p m 1) :
    p*(p-1) ∣ m-1 := by
  have cp : IsCoprime p (p-1) := ⟨1,-1,by ring⟩
  exact cp.mul_dvd r.symm.dvd ((plus_period p m).mp per)

theorem negative_lift {p m : ℤ} (per : p+1 ∣ p*m-1) (r : Int.ModEq p m (-1)) :
    p*(p+1) ∣ m+1 := by
  have cp : IsCoprime p (p+1) := ⟨-1,1,by ring⟩
  exact cp.mul_dvd (by simpa using r.symm.dvd) ((minus_period p m).mp per)

end SignedReconstruction

namespace ChebCountLift
open Finset

/-- For two numbers that are one modulo d, multiplication linearizes modulo d². -/
theorem linear_pair {d a b : ℤ} (ha : Int.ModEq d 1 a) (hb : Int.ModEq d 1 b) :
    Int.ModEq (d*d) (a+b-1) (a*b) := by
  obtain ⟨u,hu⟩ := ha.dvd
  obtain ⟨v,hv⟩ := hb.dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*v, ?_⟩
  calc
    a*b-(a+b-1) = (a-1)*(b-1) := by ring
    _ = _ := by rw [hu,hv]; ring

theorem product_linear {ι : Type*} (I : Finset ι) (a : ι → ℤ) (d : ℤ)
    (h : ∀ i ∈ I, Int.ModEq d 1 (a i)) :
    Int.ModEq (d*d) (1 + ∑ i ∈ I, (a i-1)) (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hI (j) (hj : j ∈ I) := h j (mem_insert_of_mem hj)
    have hp : Int.ModEq d 1 (∏ j ∈ I, a j) := by
      simpa using Int.ModEq.prod hI
    have hl := linear_pair (h i (mem_insert_self ..)) hp
    rw [sum_insert hi,prod_insert hi]
    have ht := ((ih hI).add_left (a i-1))
    convert ht.trans (by convert hl using 1 <;> ring) using 1 <;> ring

/-- The sum of the complementary factors linearizes even if its value is unknown. -/
theorem sum_linear {ι : Type*} (I : Finset ι) (a y : ι → ℤ) (d T : ℤ)
    (ha : ∀ i ∈ I, Int.ModEq d 1 (a i))
    (hy : ∀ i ∈ I, Int.ModEq d 1 (y i))
    (hm : ∀ i ∈ I, a i * y i = T) (hp : ∏ i ∈ I, a i = T) :
    Int.ModEq (d*d) (∑ i ∈ I, y i) (1+((I.card:ℤ)-1)*T) := by
  have term (i) (h : i ∈ I) : Int.ModEq (d*d) ((a i-1)+y i) T := by
    have v := linear_pair (ha i h) (hy i h)
    rw [hm i h] at v
    convert v using 1 <;> ring
  have total := Int.ModEq.sum term
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have P := product_linear I a d ha
  rw [hp] at P
  have v := (total.sub P).add_right 1
  convert v using 1 <;> ring

end ChebCountLift

namespace ChebCountLift
open Finset

private def sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

theorem signed_linear {n : ℕ} (sq : Squarefree n) (d : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    : Int.ModEq (d*d) (∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ))
        (1+((n.primeFactors.card:ℤ)-1)*(-(n:ℤ))) := by
  let a (p : ℕ) := -sign n p * (p:ℤ)
  let y (p : ℕ) := sign n p * ((n/p:ℕ):ℤ)
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : a p*y p = -(n:ℤ) := by
    have prod : (p:ℤ)*((n/p:ℕ):ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    dsimp only [a,y,sign]
    split <;> simp_all
  have ab : |∏ p ∈ n.primeFactors, a p| = (n:ℤ) := by
    rw [Finset.abs_prod]
    calc
      _ = ∏ p ∈ n.primeFactors, (p:ℤ) := by
        apply prod_congr rfl; intro p _
        dsimp only [a,sign]
        split <;> simp
      _ = _ := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
  have hp : ∏ p ∈ n.primeFactors, a p = -(n:ℤ) := by
    rcases eq_or_eq_neg_of_abs_eq ab with eq | eq
    · exfalso; apply hne
      have hprod : Int.ModEq d 1 (∏ p ∈ n.primeFactors, a p) := by
        simpa [a] using Int.ModEq.prod cong
      rwa [eq] at hprod
    · exact eq
  apply sum_linear n.primeFactors a y d (-(n:ℤ)) cong _ hm hp
  intro p hmem
  have h := (cong p hmem).mul_right (y p)
  change Int.ModEq d (1*y p) (a p*y p) at h
  rw [one_mul,hm p hmem] at h
  exact hn.trans h.symm

theorem signed_quotient {n : ℕ} (sq : Squarefree n) (d t : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    (sum : ∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ) = 1+(n:ℤ)*t) :
    Int.ModEq (d*d) (1-(n.primeFactors.card:ℤ)) t := by
  have v := signed_linear sq d hn hne cong
  rw [sum] at v
  let z : ℤ := t-(1-(n.primeFactors.card:ℤ))
  have nz : d*d ∣ (n:ℤ)*z := by
    convert v.symm.dvd using 1 <;> dsimp [z] <;> ring
  have nd : d ∣ ((n:ℤ)+1) := by
    convert hn.symm.dvd using 1 <;> ring
  have one : d*d ∣ (((n:ℤ)+1)*((n:ℤ)+1))*z := dvd_mul_of_dvd_left (mul_dvd_mul nd nd) _
  have two : d*d ∣ ((n:ℤ)+2)*((n:ℤ)*z) := dvd_mul_of_dvd_right nz _
  apply Int.modEq_iff_dvd.mpr
  change d*d ∣ z
  have eq : (((n:ℤ)+1)*((n:ℤ)+1))*z - ((n:ℤ)+2)*((n:ℤ)*z) = z := by ring
  have h := dvd_sub one two
  rwa [eq] at h

theorem signed_count {n : ℕ} (sq : Squarefree n) (d : ℤ)
    (hn : Int.ModEq d 1 (-(n:ℤ))) (hne : ¬Int.ModEq d 1 (n:ℤ))
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d 1 (-sign n p * p))
    (sum : ∑ p ∈ n.primeFactors, sign n p*((n/p:ℕ):ℤ) = 1) :
    Int.ModEq (d*d) 1 (n.primeFactors.card:ℤ) := by
  have v := signed_quotient sq d 0 hn hne cong (by simpa using sum)
  convert v.add_right (n.primeFactors.card:ℤ) using 1 <;> ring

private abbrev Periods (n : ℕ) := ∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∨ p+1 ∣ n-1

theorem signed_three {n p : ℕ} (hn : 1<n) (r : n%3=2) (hp : p ∈ n.primeFactors)
    (hs : Periods n) : Int.ModEq 3 1 (-sign n p * p) := by
  have div := Nat.dvd_of_mem_primeFactors hp
  have no : ¬3 ∣ p := fun h => (by omega : ¬3 ∣ n) (h.trans div)
  have small := (Nat.prime_of_mem_primeFactors hp).two_le
  have k : ¬3 ∣ n-1 := by omega
  by_cases h : p-1 ∣ n-1
  · have bad : ¬3 ∣ p-1 := fun v => k (v.trans h)
    simp only [sign,if_pos h,neg_one_mul,Int.ModEq]; omega
  · have bad : ¬3 ∣ p+1 := fun v => k (v.trans ((hs p hp).resolve_left h))
    simp only [sign,if_neg h,neg_neg,one_mul,Int.ModEq]; omega

theorem signed_four {n p : ℕ} (hn : 1<n) (odd : Odd n) (r : n%4=3)
    (hp : p ∈ n.primeFactors) (hs : Periods n) : Int.ModEq 4 1 (-sign n p * p) := by
  have op := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have small := (Nat.prime_of_mem_primeFactors hp).two_le
  have k : ¬4 ∣ n-1 := by omega
  by_cases h : p-1 ∣ n-1
  · have bad : ¬4 ∣ p-1 := fun v => k (v.trans h)
    simp only [sign,if_pos h,neg_one_mul,Int.ModEq]; omega
  · have bad : ¬4 ∣ p+1 := fun v => k (v.trans ((hs p hp).resolve_left h))
    simp only [sign,if_neg h,neg_neg,one_mul,Int.ModEq]; omega

/-- An unrestricted residue condition for the number of prime factors. -/
theorem count_envelope {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n)
    (r : n%12=11) (cond : ChebThree.Cond n) :
    ∃ t : ℤ, Int.ModEq 144 (1-(n.primeFactors.card:ℤ)) t ∧
      68719476736*|t| < 3*(n.primeFactors.card:ℤ)+65315056508 := by
  obtain ⟨t,ht⟩ := ChebThree.integral sq cond
  have total : (∑ p ∈ n.primeFactors, ChebThree.sign n p*((n/p:ℕ):ℤ)) = 1+(n:ℤ)*t := by omega
  have per := fun q hq => (cond q hq).imp And.left And.left
  have t3 := ChebCountLift.signed_quotient sq 3 t (by simp only [Int.ModEq]; omega)
    (by simp only [Int.ModEq]; omega) (fun q hq => ChebCountLift.signed_three hn (by omega) hq per) total
  have t4 := ChebCountLift.signed_quotient sq 4 t (by simp only [Int.ModEq]; omega)
    (by simp only [Int.ModEq]; omega) (fun q hq => ChebCountLift.signed_four hn odd (by omega) hq per) total
  refine ⟨t,?_,ChebThree.quotient_bound hn odd r cond t total⟩
  simp only [Int.ModEq] at t3 t4 ⊢
  omega

end ChebCountLift

namespace OMA.R_mse_2615963_R3_H2_R3

open SignedReconstruction

/-- Test each signed cofactor by modular inversion. In the positive branch the corrected
cofactor m-1 must have both p and p-1 as coprime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Squarefree m → Odd m → 4 ≤ m.primeFactors.card →
    ∀ s ∈ m.primeFactors.powerset,
      let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
      let p := ((d : ZMod m)⁻¹).val
      let n := p*m
      (p.Prime ∧ (∀ q ∈ m.primeFactors, q < p) ∧
        (n % 4 = 3 → (n.primeFactors.filter (fun q => q % 4 = 3)).card % 4 = 1) ∧
        ∀ q ∈ m.primeFactors, if q ∈ s then (q-1) ∣ (n-1) ∧ ¬(q+1) ∣ (n-1)
          else (q+1) ∣ (n-1) ∧ ¬(q-1) ∣ (n-1)) →
      (3 ∣ n → 5421 < n.primeFactors.card) →
      (n%12=11 → ∃ t : ℤ, Int.ModEq 144 (1-(n.primeFactors.card:ℤ)) t ∧
        68719476736*|t| < 3*(n.primeFactors.card:ℤ)+65315056508) →
      (n.primeFactors.card ≤ 650 → Odd n.primeFactors.card ∧
        (n%3=2 → n.primeFactors.card%9=1) ∧
        (n%4=3 → n.primeFactors.card%16=1) ∧
        (p:ℤ)*d + (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 ∧
        (p:ℤ)-(if p-1 ∣ n-1 then (1:ℤ) else -1) ∣ d) →
      ¬ ((p : ℤ)*(p-1) ∣ (m : ℤ)-1 ∧ ¬ ((p : ℤ)+1) ∣ (m : ℤ)+1)

/-- In the negative branch the recovered p and its successor must both divide m+1. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Squarefree m → Odd m → 4 ≤ m.primeFactors.card →
    ∀ s ∈ m.primeFactors.powerset,
      let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
      let p := ((d : ZMod m)⁻¹).val
      let n := p*m
      (p.Prime ∧ (∀ q ∈ m.primeFactors, q < p) ∧
        (n % 4 = 3 → (n.primeFactors.filter (fun q => q % 4 = 3)).card % 4 = 1) ∧
        ∀ q ∈ m.primeFactors, if q ∈ s then (q-1) ∣ (n-1) ∧ ¬(q+1) ∣ (n-1)
          else (q+1) ∣ (n-1) ∧ ¬(q-1) ∣ (n-1)) →
      (3 ∣ n → 5421 < n.primeFactors.card) →
      (n%12=11 → ∃ t : ℤ, Int.ModEq 144 (1-(n.primeFactors.card:ℤ)) t ∧
        68719476736*|t| < 3*(n.primeFactors.card:ℤ)+65315056508) →
      (n.primeFactors.card ≤ 650 → Odd n.primeFactors.card ∧
        (n%3=2 → n.primeFactors.card%9=1) ∧
        (n%4=3 → n.primeFactors.card%16=1) ∧
        (p:ℤ)*d + (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 ∧
        (p:ℤ)-(if p-1 ∣ n-1 then (1:ℤ) else -1) ∣ d) →
      ¬ ((p : ℤ)*(p+1) ∣ (m : ℤ)+1 ∧ ¬ ((p : ℤ)-1) ∣ (m : ℤ)-1)

theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  classical
  intro h₁ h₂ n hn hnp sq odd hc cond
  let P := n.primeFactors
  have ne : P.Nonempty := Finset.card_pos.mp (by dsimp [P]; omega)
  let p := P.max' ne
  have hpm : p ∈ n.primeFactors := Finset.max'_mem P ne
  have pp := Nat.prime_of_mem_primeFactors hpm
  let m := n / p
  have prod : p*m = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpm)
  have md : m ∣ n := ⟨p, by rw [← prod, Nat.mul_comm]⟩
  have hm : 1 < m := by
    by_contra! small
    interval_cases m <;> simp_all
  have square : Squarefree m := sq.squarefree_of_dvd md
  have om : Odd m := odd.of_dvd_nat md
  have oddp : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)
  have p3 : 3 ≤ p := by have := pp.two_le; have := Nat.odd_iff.mp oddp; omega
  have cm : 4 ≤ m.primeFactors.card := by
    have he : n.primeFactors = {p} ∪ m.primeFactors := by
      rw [← prod, Nat.primeFactors_mul pp.ne_zero (by omega : m ≠ 0), pp.primeFactors]
    have bound := Finset.card_union_le ({p} : Finset ℕ) m.primeFactors
    rw [he] at hc
    simp only [Finset.card_singleton] at bound
    omega
  have inclusion : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono md (by omega)
  have below (q : ℕ) (hq : q ∈ m.primeFactors) : q < p := by
    apply lt_of_le_of_ne (Finset.le_max' P q (inclusion hq))
    intro eq
    have hpdm : p ∣ m := Eq.mp (congrArg (fun a : ℕ => a ∣ m) eq) (Nat.dvd_of_mem_primeFactors hq)
    have cp := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) by rwa [prod])
    exact pp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hpdm)
  have castN : ((n-1 : ℕ) : ℤ) = (p : ℤ)*m-1 := by
    rw [Int.natCast_sub hn.le,← Nat.cast_mul,prod]
    rfl
  have positivePeriod :
      (p-1 ∣ n-1) ↔ ((p : ℤ)-1 ∣ (p : ℤ)*m-1) := by
    rw [← Int.natCast_dvd_natCast,castN,Int.natCast_sub pp.one_lt.le]
    rfl
  have negativePeriod :
      (p+1 ∣ n-1) ↔ ((p : ℤ)+1 ∣ (p : ℤ)*m-1) := by
    rw [← Int.natCast_dvd_natCast,castN, Nat.cast_add]
    rfl
  have last :
      ((p : ℤ)*((p : ℤ)-1) ∣ (m : ℤ)-1 ∧ ¬((p : ℤ)+1) ∣ (m : ℤ)+1) ∨
      ((p : ℤ)*((p : ℤ)+1) ∣ (m : ℤ)+1 ∧ ¬((p : ℤ)-1) ∣ (m : ℤ)-1) := by
    rcases cond p hpm with h | h
    · exact Or.inl ⟨positive_lift (positivePeriod.mp h.1) h.2.2,
        fun z => h.2.1 (negativePeriod.mpr ((minus_period _ _).mpr z))⟩
    · exact Or.inr ⟨negative_lift (negativePeriod.mp h.1) h.2.2,
        fun z => h.2.1 (positivePeriod.mpr ((plus_period _ _).mpr z))⟩
  have small : p < m := by
    have pz : (3 : ℤ) ≤ p := by exact_mod_cast p3
    have mz : (1 : ℤ) < m := by exact_mod_cast hm
    have hz : (p : ℤ) < m := by
      rcases last with h | h
      · have := Int.le_of_dvd (by omega : 0 < (m : ℤ)-1) h.1
        nlinarith [sq_nonneg ((p : ℤ)-2)]
      · have := Int.le_of_dvd (by omega : 0 < (m : ℤ)+1) h.1
        nlinarith [sq_nonneg ((p : ℤ)-2)]
    exact_mod_cast hz
  let s := m.primeFactors.filter fun q => q-1 ∣ n-1
  have spos : s ∈ m.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let recover (m : ℕ) (s : Finset ℕ) := ((((∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)) : ℤ) : ZMod m)⁻¹).val
  have recov : recover m s = p := by
    apply reconstruct square small
    intro q hq
    have eqn : (p : ℤ)*((m/q : ℕ) : ℤ) = ((n/q : ℕ) : ℤ) := by
      exact_mod_cast ((Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hq)).symm.trans
        (congrArg (fun x => x / q) prod))
    rw [eqn]
    rcases cond q (inclusion hq) with h | h
    · simpa [s, hq,h.1] using h.2.2
    · simpa [s, hq,h.2.1] using h.2.2
  have good : (recover m s).Prime ∧ (∀ q ∈ m.primeFactors, q < recover m s) ∧
      ((recover m s*m) % 4 = 3 → ((recover m s*m).primeFactors.filter (fun q => q%4=3)).card%4 = 1) ∧
      ∀ q ∈ m.primeFactors, if q ∈ s then
        (q-1) ∣ (recover m s*m-1) ∧ ¬(q+1) ∣ (recover m s*m-1)
      else (q+1) ∣ (recover m s*m-1) ∧ ¬(q-1) ∣ (recover m s*m-1) := by
    rw [recov,prod]
    refine ⟨pp, below, fun h3 => SignedGiuga.support_mod_four sq h3 (fun q hq => ?_), ?_⟩
    · rcases cond q hq with h | h
      · exact Or.inl h.2.2
      · exact Or.inr ⟨h.1,h.2.2⟩
    · intro q hq
      rcases cond q (inclusion hq) with h | h
      · simpa [s,hq,h.1] using h.2.1
      · simpa [s,hq,h.2.1] using h.1
  have shortRule : (recover m s * m).primeFactors.card ≤ 650 →
      Odd (recover m s * m).primeFactors.card ∧
        ((recover m s * m)%3=2 → (recover m s * m).primeFactors.card%9=1) ∧
        ((recover m s * m)%4=3 → (recover m s * m).primeFactors.card%16=1) ∧
        ((recover m s : ℕ):ℤ)*(∑ q ∈ m.primeFactors,
          (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)) +
          (if recover m s-1 ∣ recover m s*m-1 then (1:ℤ) else -1)*m=1 ∧
        ((recover m s : ℕ):ℤ)-(if recover m s-1 ∣ recover m s*m-1 then (1:ℤ) else -1) ∣
          ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ) := by
    rw [recov,prod]
    intro short
    obtain ⟨identity,parity⟩ := ChebyshevSupport.exact_and_odd hn sq odd hc short cond
    have filterEq := ChebyshevSupport.split_identity pp (by omega) prod sq s
      (fun q hq => by simp [s,hq]) identity
    have periods := fun q hq => (cond q hq).imp And.left And.left
    have three (r : n%3=2) : n.primeFactors.card%9=1 := by
      have t := ChebCountLift.signed_count sq 3 (by simp only [Int.ModEq]; omega)
        (by simp only [Int.ModEq]; omega) (fun q hq => ChebCountLift.signed_three hn r hq periods) identity
      simp only [Int.ModEq] at t; omega
    have four (r : n%4=3) : n.primeFactors.card%16=1 := by
      have t := ChebCountLift.signed_count sq 4 (by simp only [Int.ModEq]; omega)
        (by simp only [Int.ModEq]; omega) (fun q hq => ChebCountLift.signed_four hn odd r hq periods) identity
      simp only [Int.ModEq] at t; omega
    refine ⟨parity,three,four,filterEq,?_⟩
    have pnz : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
    rcases cond p hpm with pos|neg
    · simp only [if_pos pos.1,one_mul] at filterEq ⊢
      exact (ChebyshevSupport.signed_period pnz).1 filterEq
        (positive_lift (positivePeriod.mp pos.1) pos.2.2)
    · simp only [if_neg neg.2.1,neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add] at filterEq ⊢
      exact (ChebyshevSupport.signed_period pnz).2 filterEq
        (negative_lift (negativePeriod.mp neg.1) neg.2.2)
  have threeRule : 3 ∣ recover m s * m → 5421 < (recover m s * m).primeFactors.card := by
    rw [recov,prod]
    intro three
    exact ChebThree.large_support hn sq odd three hc cond ChebThree.table ChebThreeTable8.total
  have wideRule : (recover m s * m)%12=11 → ∃ t : ℤ,
      Int.ModEq 144 (1-((recover m s * m).primeFactors.card:ℤ)) t ∧
      68719476736*|t| < 3*((recover m s * m).primeFactors.card:ℤ)+65315056508 := by
    rw [recov,prod]
    intro r
    exact ChebCountLift.count_envelope hn sq odd r cond
  rcases last with h | h
  · exact h₁ m hm square om cm s spos good threeRule wideRule shortRule (by rw [← recov] at h; exact h)
  · exact h₂ m hm square om cm s spos good threeRule wideRule shortRule (by rw [← recov] at h; exact h)

end OMA.R_mse_2615963_R3_H2_R3
