import OMAReductions.R_oeis_a175931_R1

/-!
For 3995 of the 4090 center sums one can exhibit two different strictly
unequal pairs and apply the reduction's theorem `excludes`. For the other
95 center sums this file computes the exact partition counts at the
neighboring indices. A gcd test certifies the prime bit table. The lists of possible smaller
parts are compared to their definitions in the kernel.
-/
namespace TwinPrimePlateaus

open OMA.S_oeis_a175931 OMA.R_oeis_a175931_R1

private def allBelow (n : ℕ) (f : ℕ → Bool) := (List.range n).all f

private theorem below {n i : ℕ} {f : ℕ → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- Above 156 every composite below 24576 has a prime factor in 156!. -/
private def factorial156 : ℕ := 747106292628289444708380937293831544659502112248691679154935029028947927533099589206864815366798234329153235562080607562019236871366935959116501738803666174537810867225241796085310597754619259343815926673638047312709851500780194770609766400000000000000000000000000000000000000

private theorem factorial_value : factorial156 = Nat.factorial 156 := by decide +kernel

private def primeTest (p : ℕ) : Bool :=
  if p ≤ 156 then decide p.Prime else decide (p.Coprime factorial156)

private theorem primeTest_iff {p : ℕ} (hp : p < 24576) : primeTest p = true ↔ p.Prime := by
  by_cases h : p ≤ 156
  · simp [primeTest, h]
  simp only [primeTest, if_neg h, decide_eq_true_eq, factorial_value]
  constructor
  · intro cop
    have lower := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp cop
    by_contra hcomposite
    have upper := Nat.minFac_sq_le_self (by omega : 0 < p) hcomposite
    have sq : 157^2 ≤ p.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · intro prime
    exact prime.coprime_factorial_of_lt (by omega)


private def primeAt (p : ℕ) := (0x800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac : ℕ).testBit p

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_0 : allBelow 256 (fun j => primeAt (0*256+j) == primeTest (0*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_1 : allBelow 256 (fun j => primeAt (1*256+j) == primeTest (1*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_2 : allBelow 256 (fun j => primeAt (2*256+j) == primeTest (2*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_3 : allBelow 256 (fun j => primeAt (3*256+j) == primeTest (3*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_4 : allBelow 256 (fun j => primeAt (4*256+j) == primeTest (4*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_5 : allBelow 256 (fun j => primeAt (5*256+j) == primeTest (5*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_6 : allBelow 256 (fun j => primeAt (6*256+j) == primeTest (6*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_7 : allBelow 256 (fun j => primeAt (7*256+j) == primeTest (7*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_8 : allBelow 256 (fun j => primeAt (8*256+j) == primeTest (8*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_9 : allBelow 256 (fun j => primeAt (9*256+j) == primeTest (9*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_10 : allBelow 256 (fun j => primeAt (10*256+j) == primeTest (10*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_11 : allBelow 256 (fun j => primeAt (11*256+j) == primeTest (11*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_12 : allBelow 256 (fun j => primeAt (12*256+j) == primeTest (12*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_13 : allBelow 256 (fun j => primeAt (13*256+j) == primeTest (13*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_14 : allBelow 256 (fun j => primeAt (14*256+j) == primeTest (14*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_15 : allBelow 256 (fun j => primeAt (15*256+j) == primeTest (15*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_16 : allBelow 256 (fun j => primeAt (16*256+j) == primeTest (16*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_17 : allBelow 256 (fun j => primeAt (17*256+j) == primeTest (17*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_18 : allBelow 256 (fun j => primeAt (18*256+j) == primeTest (18*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_19 : allBelow 256 (fun j => primeAt (19*256+j) == primeTest (19*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_20 : allBelow 256 (fun j => primeAt (20*256+j) == primeTest (20*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_21 : allBelow 256 (fun j => primeAt (21*256+j) == primeTest (21*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_22 : allBelow 256 (fun j => primeAt (22*256+j) == primeTest (22*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_23 : allBelow 256 (fun j => primeAt (23*256+j) == primeTest (23*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_24 : allBelow 256 (fun j => primeAt (24*256+j) == primeTest (24*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_25 : allBelow 256 (fun j => primeAt (25*256+j) == primeTest (25*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_26 : allBelow 256 (fun j => primeAt (26*256+j) == primeTest (26*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_27 : allBelow 256 (fun j => primeAt (27*256+j) == primeTest (27*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_28 : allBelow 256 (fun j => primeAt (28*256+j) == primeTest (28*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_29 : allBelow 256 (fun j => primeAt (29*256+j) == primeTest (29*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_30 : allBelow 256 (fun j => primeAt (30*256+j) == primeTest (30*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_31 : allBelow 256 (fun j => primeAt (31*256+j) == primeTest (31*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_32 : allBelow 256 (fun j => primeAt (32*256+j) == primeTest (32*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_33 : allBelow 256 (fun j => primeAt (33*256+j) == primeTest (33*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_34 : allBelow 256 (fun j => primeAt (34*256+j) == primeTest (34*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_35 : allBelow 256 (fun j => primeAt (35*256+j) == primeTest (35*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_36 : allBelow 256 (fun j => primeAt (36*256+j) == primeTest (36*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_37 : allBelow 256 (fun j => primeAt (37*256+j) == primeTest (37*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_38 : allBelow 256 (fun j => primeAt (38*256+j) == primeTest (38*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_39 : allBelow 256 (fun j => primeAt (39*256+j) == primeTest (39*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_40 : allBelow 256 (fun j => primeAt (40*256+j) == primeTest (40*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_41 : allBelow 256 (fun j => primeAt (41*256+j) == primeTest (41*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_42 : allBelow 256 (fun j => primeAt (42*256+j) == primeTest (42*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_43 : allBelow 256 (fun j => primeAt (43*256+j) == primeTest (43*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_44 : allBelow 256 (fun j => primeAt (44*256+j) == primeTest (44*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_45 : allBelow 256 (fun j => primeAt (45*256+j) == primeTest (45*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_46 : allBelow 256 (fun j => primeAt (46*256+j) == primeTest (46*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_47 : allBelow 256 (fun j => primeAt (47*256+j) == primeTest (47*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_48 : allBelow 256 (fun j => primeAt (48*256+j) == primeTest (48*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_49 : allBelow 256 (fun j => primeAt (49*256+j) == primeTest (49*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_50 : allBelow 256 (fun j => primeAt (50*256+j) == primeTest (50*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_51 : allBelow 256 (fun j => primeAt (51*256+j) == primeTest (51*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_52 : allBelow 256 (fun j => primeAt (52*256+j) == primeTest (52*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_53 : allBelow 256 (fun j => primeAt (53*256+j) == primeTest (53*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_54 : allBelow 256 (fun j => primeAt (54*256+j) == primeTest (54*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_55 : allBelow 256 (fun j => primeAt (55*256+j) == primeTest (55*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_56 : allBelow 256 (fun j => primeAt (56*256+j) == primeTest (56*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_57 : allBelow 256 (fun j => primeAt (57*256+j) == primeTest (57*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_58 : allBelow 256 (fun j => primeAt (58*256+j) == primeTest (58*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_59 : allBelow 256 (fun j => primeAt (59*256+j) == primeTest (59*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_60 : allBelow 256 (fun j => primeAt (60*256+j) == primeTest (60*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_61 : allBelow 256 (fun j => primeAt (61*256+j) == primeTest (61*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_62 : allBelow 256 (fun j => primeAt (62*256+j) == primeTest (62*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_63 : allBelow 256 (fun j => primeAt (63*256+j) == primeTest (63*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_64 : allBelow 256 (fun j => primeAt (64*256+j) == primeTest (64*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_65 : allBelow 256 (fun j => primeAt (65*256+j) == primeTest (65*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_66 : allBelow 256 (fun j => primeAt (66*256+j) == primeTest (66*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_67 : allBelow 256 (fun j => primeAt (67*256+j) == primeTest (67*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_68 : allBelow 256 (fun j => primeAt (68*256+j) == primeTest (68*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_69 : allBelow 256 (fun j => primeAt (69*256+j) == primeTest (69*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_70 : allBelow 256 (fun j => primeAt (70*256+j) == primeTest (70*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_71 : allBelow 256 (fun j => primeAt (71*256+j) == primeTest (71*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_72 : allBelow 256 (fun j => primeAt (72*256+j) == primeTest (72*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_73 : allBelow 256 (fun j => primeAt (73*256+j) == primeTest (73*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_74 : allBelow 256 (fun j => primeAt (74*256+j) == primeTest (74*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_75 : allBelow 256 (fun j => primeAt (75*256+j) == primeTest (75*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_76 : allBelow 256 (fun j => primeAt (76*256+j) == primeTest (76*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_77 : allBelow 256 (fun j => primeAt (77*256+j) == primeTest (77*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_78 : allBelow 256 (fun j => primeAt (78*256+j) == primeTest (78*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_79 : allBelow 256 (fun j => primeAt (79*256+j) == primeTest (79*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_80 : allBelow 256 (fun j => primeAt (80*256+j) == primeTest (80*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_81 : allBelow 256 (fun j => primeAt (81*256+j) == primeTest (81*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_82 : allBelow 256 (fun j => primeAt (82*256+j) == primeTest (82*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_83 : allBelow 256 (fun j => primeAt (83*256+j) == primeTest (83*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_84 : allBelow 256 (fun j => primeAt (84*256+j) == primeTest (84*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_85 : allBelow 256 (fun j => primeAt (85*256+j) == primeTest (85*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_86 : allBelow 256 (fun j => primeAt (86*256+j) == primeTest (86*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_87 : allBelow 256 (fun j => primeAt (87*256+j) == primeTest (87*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_88 : allBelow 256 (fun j => primeAt (88*256+j) == primeTest (88*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_89 : allBelow 256 (fun j => primeAt (89*256+j) == primeTest (89*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_90 : allBelow 256 (fun j => primeAt (90*256+j) == primeTest (90*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_91 : allBelow 256 (fun j => primeAt (91*256+j) == primeTest (91*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_92 : allBelow 256 (fun j => primeAt (92*256+j) == primeTest (92*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_93 : allBelow 256 (fun j => primeAt (93*256+j) == primeTest (93*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_94 : allBelow 256 (fun j => primeAt (94*256+j) == primeTest (94*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock_95 : allBelow 256 (fun j => primeAt (95*256+j) == primeTest (95*256+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem primeBlock (b : ℕ) (hb : b < 96) : allBelow 256 (fun j => primeAt (b*256+j) == primeTest (b*256+j)) = true := by
  interval_cases b
  · exact primeBlock_0
  · exact primeBlock_1
  · exact primeBlock_2
  · exact primeBlock_3
  · exact primeBlock_4
  · exact primeBlock_5
  · exact primeBlock_6
  · exact primeBlock_7
  · exact primeBlock_8
  · exact primeBlock_9
  · exact primeBlock_10
  · exact primeBlock_11
  · exact primeBlock_12
  · exact primeBlock_13
  · exact primeBlock_14
  · exact primeBlock_15
  · exact primeBlock_16
  · exact primeBlock_17
  · exact primeBlock_18
  · exact primeBlock_19
  · exact primeBlock_20
  · exact primeBlock_21
  · exact primeBlock_22
  · exact primeBlock_23
  · exact primeBlock_24
  · exact primeBlock_25
  · exact primeBlock_26
  · exact primeBlock_27
  · exact primeBlock_28
  · exact primeBlock_29
  · exact primeBlock_30
  · exact primeBlock_31
  · exact primeBlock_32
  · exact primeBlock_33
  · exact primeBlock_34
  · exact primeBlock_35
  · exact primeBlock_36
  · exact primeBlock_37
  · exact primeBlock_38
  · exact primeBlock_39
  · exact primeBlock_40
  · exact primeBlock_41
  · exact primeBlock_42
  · exact primeBlock_43
  · exact primeBlock_44
  · exact primeBlock_45
  · exact primeBlock_46
  · exact primeBlock_47
  · exact primeBlock_48
  · exact primeBlock_49
  · exact primeBlock_50
  · exact primeBlock_51
  · exact primeBlock_52
  · exact primeBlock_53
  · exact primeBlock_54
  · exact primeBlock_55
  · exact primeBlock_56
  · exact primeBlock_57
  · exact primeBlock_58
  · exact primeBlock_59
  · exact primeBlock_60
  · exact primeBlock_61
  · exact primeBlock_62
  · exact primeBlock_63
  · exact primeBlock_64
  · exact primeBlock_65
  · exact primeBlock_66
  · exact primeBlock_67
  · exact primeBlock_68
  · exact primeBlock_69
  · exact primeBlock_70
  · exact primeBlock_71
  · exact primeBlock_72
  · exact primeBlock_73
  · exact primeBlock_74
  · exact primeBlock_75
  · exact primeBlock_76
  · exact primeBlock_77
  · exact primeBlock_78
  · exact primeBlock_79
  · exact primeBlock_80
  · exact primeBlock_81
  · exact primeBlock_82
  · exact primeBlock_83
  · exact primeBlock_84
  · exact primeBlock_85
  · exact primeBlock_86
  · exact primeBlock_87
  · exact primeBlock_88
  · exact primeBlock_89
  · exact primeBlock_90
  · exact primeBlock_91
  · exact primeBlock_92
  · exact primeBlock_93
  · exact primeBlock_94
  · exact primeBlock_95


private theorem primeAt_iff {p : ℕ} (hp : p < 24576) : primeAt p = true ↔ p.Prime := by
  have hb := primeBlock (p/256) (by omega)
  have hj := below hb (show p%256 < 256 by omega)
  change (primeAt (p/256*256+p%256) == primeTest (p/256*256+p%256)) = true at hj
  rw [show p/256*256+p%256=p by omega] at hj
  rw [beq_iff_eq.mp hj, primeTest_iff hp]

private def twinAt (p : ℕ) : Bool :=
  primeAt p && (primeAt (p + 2) || (decide (2 ≤ p) && primeAt (p - 2)))

private theorem twinAt_iff {p : ℕ} (hp : p < 24574) :
    twinAt p = true ↔ IsTwinPrimeMember p := by
  simp only [twinAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    primeAt_iff (by omega : p < 24576), primeAt_iff (by omega : p + 2 < 24576),
    primeAt_iff (by omega : p - 2 < 24576), IsTwinPrimeMember]

private def memberGroups : Array (List ℕ) := #[[3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, 71, 73, 101, 103, 107, 109, 137, 139, 149, 151, 179, 181, 191, 193, 197, 199, 227, 229, 239, 241],
  [269, 271, 281, 283, 311, 313, 347, 349, 419, 421, 431, 433, 461, 463],
  [521, 523, 569, 571, 599, 601, 617, 619, 641, 643, 659, 661],
  [809, 811, 821, 823, 827, 829, 857, 859, 881, 883, 1019, 1021],
  [1031, 1033, 1049, 1051, 1061, 1063, 1091, 1093, 1151, 1153, 1229, 1231, 1277, 1279],
  [1289, 1291, 1301, 1303, 1319, 1321, 1427, 1429, 1451, 1453, 1481, 1483, 1487, 1489],
  [1607, 1609, 1619, 1621, 1667, 1669, 1697, 1699, 1721, 1723, 1787, 1789],
  [1871, 1873, 1877, 1879, 1931, 1933, 1949, 1951, 1997, 1999, 2027, 2029],
  [2081, 2083, 2087, 2089, 2111, 2113, 2129, 2131, 2141, 2143, 2237, 2239, 2267, 2269],
  [2309, 2311, 2339, 2341, 2381, 2383, 2549, 2551],
  [2591, 2593, 2657, 2659, 2687, 2689, 2711, 2713, 2729, 2731, 2789, 2791, 2801, 2803],
  [2969, 2971, 2999, 3001],
  [3119, 3121, 3167, 3169, 3251, 3253, 3257, 3259, 3299, 3301],
  [3329, 3331, 3359, 3361, 3371, 3373, 3389, 3391, 3461, 3463, 3467, 3469, 3527, 3529, 3539, 3541, 3557, 3559, 3581, 3583],
  [3671, 3673, 3767, 3769, 3821, 3823],
  [3851, 3853, 3917, 3919, 3929, 3931, 4001, 4003, 4019, 4021, 4049, 4051, 4091, 4093],
  [4127, 4129, 4157, 4159, 4217, 4219, 4229, 4231, 4241, 4243, 4259, 4261, 4271, 4273, 4337, 4339],
  [4421, 4423, 4481, 4483, 4517, 4519, 4547, 4549],
  [4637, 4639, 4649, 4651, 4721, 4723, 4787, 4789, 4799, 4801],
  [4931, 4933, 4967, 4969, 5009, 5011, 5021, 5023, 5099, 5101],
  [5231, 5233, 5279, 5281],
  [5417, 5419, 5441, 5443, 5477, 5479, 5501, 5503, 5519, 5521],
  [5639, 5641, 5651, 5653, 5657, 5659, 5741, 5743, 5849, 5851, 5867, 5869, 5879, 5881],
  [6089, 6091, 6131, 6133],
  [6197, 6199, 6269, 6271, 6299, 6301, 6359, 6361],
  [6449, 6451, 6551, 6553, 6569, 6571],
  [6659, 6661, 6689, 6691, 6701, 6703, 6761, 6763, 6779, 6781, 6791, 6793, 6827, 6829, 6869, 6871],
  [6947, 6949, 6959, 6961, 7127, 7129],
  [7211, 7213, 7307, 7309, 7331, 7333, 7349, 7351],
  [7457, 7459, 7487, 7489, 7547, 7549, 7559, 7561, 7589, 7591],
  [7757, 7759, 7877, 7879],
  [7949, 7951, 8009, 8011, 8087, 8089],
  [8219, 8221, 8231, 8233, 8291, 8293, 8387, 8389, 8429, 8431],
  [8537, 8539, 8597, 8599, 8627, 8629],
  [8819, 8821, 8837, 8839, 8861, 8863],
  [8969, 8971, 8999, 9001, 9011, 9013, 9041, 9043],
  [9239, 9241, 9281, 9283, 9341, 9343, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463],
  [9629, 9631, 9677, 9679, 9719, 9721],
  [9767, 9769, 9857, 9859, 9929, 9931],
  [10007, 10009, 10037, 10039, 10067, 10069, 10091, 10093, 10139, 10141],
  [10271, 10273, 10301, 10303, 10331, 10333, 10427, 10429, 10457, 10459],
  [10499, 10501, 10529, 10531, 10709, 10711],
  [10859, 10861, 10889, 10891, 10937, 10939],
  [11057, 11059, 11069, 11071, 11117, 11119, 11159, 11161, 11171, 11173],
  [11351, 11353, 11489, 11491],
  [11549, 11551, 11699, 11701, 11717, 11719],
  [11777, 11779, 11831, 11833, 11939, 11941, 11969, 11971],
  [12041, 12043, 12071, 12073, 12107, 12109, 12161, 12163, 12239, 12241, 12251, 12253]]
private def groupMembers (b : ℕ) := memberGroups[b]!
private def members := (List.range 48).flatMap groupMembers

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_0 : ((List.range 256).map (fun j => 0*256+j)).filter twinAt = groupMembers 0 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_1 : ((List.range 256).map (fun j => 1*256+j)).filter twinAt = groupMembers 1 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_2 : ((List.range 256).map (fun j => 2*256+j)).filter twinAt = groupMembers 2 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_3 : ((List.range 256).map (fun j => 3*256+j)).filter twinAt = groupMembers 3 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_4 : ((List.range 256).map (fun j => 4*256+j)).filter twinAt = groupMembers 4 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_5 : ((List.range 256).map (fun j => 5*256+j)).filter twinAt = groupMembers 5 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_6 : ((List.range 256).map (fun j => 6*256+j)).filter twinAt = groupMembers 6 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_7 : ((List.range 256).map (fun j => 7*256+j)).filter twinAt = groupMembers 7 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_8 : ((List.range 256).map (fun j => 8*256+j)).filter twinAt = groupMembers 8 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_9 : ((List.range 256).map (fun j => 9*256+j)).filter twinAt = groupMembers 9 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_10 : ((List.range 256).map (fun j => 10*256+j)).filter twinAt = groupMembers 10 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_11 : ((List.range 256).map (fun j => 11*256+j)).filter twinAt = groupMembers 11 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_12 : ((List.range 256).map (fun j => 12*256+j)).filter twinAt = groupMembers 12 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_13 : ((List.range 256).map (fun j => 13*256+j)).filter twinAt = groupMembers 13 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_14 : ((List.range 256).map (fun j => 14*256+j)).filter twinAt = groupMembers 14 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_15 : ((List.range 256).map (fun j => 15*256+j)).filter twinAt = groupMembers 15 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_16 : ((List.range 256).map (fun j => 16*256+j)).filter twinAt = groupMembers 16 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_17 : ((List.range 256).map (fun j => 17*256+j)).filter twinAt = groupMembers 17 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_18 : ((List.range 256).map (fun j => 18*256+j)).filter twinAt = groupMembers 18 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_19 : ((List.range 256).map (fun j => 19*256+j)).filter twinAt = groupMembers 19 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_20 : ((List.range 256).map (fun j => 20*256+j)).filter twinAt = groupMembers 20 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_21 : ((List.range 256).map (fun j => 21*256+j)).filter twinAt = groupMembers 21 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_22 : ((List.range 256).map (fun j => 22*256+j)).filter twinAt = groupMembers 22 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_23 : ((List.range 256).map (fun j => 23*256+j)).filter twinAt = groupMembers 23 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_24 : ((List.range 256).map (fun j => 24*256+j)).filter twinAt = groupMembers 24 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_25 : ((List.range 256).map (fun j => 25*256+j)).filter twinAt = groupMembers 25 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_26 : ((List.range 256).map (fun j => 26*256+j)).filter twinAt = groupMembers 26 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_27 : ((List.range 256).map (fun j => 27*256+j)).filter twinAt = groupMembers 27 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_28 : ((List.range 256).map (fun j => 28*256+j)).filter twinAt = groupMembers 28 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_29 : ((List.range 256).map (fun j => 29*256+j)).filter twinAt = groupMembers 29 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_30 : ((List.range 256).map (fun j => 30*256+j)).filter twinAt = groupMembers 30 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_31 : ((List.range 256).map (fun j => 31*256+j)).filter twinAt = groupMembers 31 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_32 : ((List.range 256).map (fun j => 32*256+j)).filter twinAt = groupMembers 32 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_33 : ((List.range 256).map (fun j => 33*256+j)).filter twinAt = groupMembers 33 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_34 : ((List.range 256).map (fun j => 34*256+j)).filter twinAt = groupMembers 34 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_35 : ((List.range 256).map (fun j => 35*256+j)).filter twinAt = groupMembers 35 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_36 : ((List.range 256).map (fun j => 36*256+j)).filter twinAt = groupMembers 36 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_37 : ((List.range 256).map (fun j => 37*256+j)).filter twinAt = groupMembers 37 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_38 : ((List.range 256).map (fun j => 38*256+j)).filter twinAt = groupMembers 38 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_39 : ((List.range 256).map (fun j => 39*256+j)).filter twinAt = groupMembers 39 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_40 : ((List.range 256).map (fun j => 40*256+j)).filter twinAt = groupMembers 40 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_41 : ((List.range 256).map (fun j => 41*256+j)).filter twinAt = groupMembers 41 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_42 : ((List.range 256).map (fun j => 42*256+j)).filter twinAt = groupMembers 42 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_43 : ((List.range 256).map (fun j => 43*256+j)).filter twinAt = groupMembers 43 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_44 : ((List.range 256).map (fun j => 44*256+j)).filter twinAt = groupMembers 44 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_45 : ((List.range 256).map (fun j => 45*256+j)).filter twinAt = groupMembers 45 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_46 : ((List.range 256).map (fun j => 46*256+j)).filter twinAt = groupMembers 46 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock_47 : ((List.range 256).map (fun j => 47*256+j)).filter twinAt = groupMembers 47 := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem memberBlock (b : ℕ) (hb : b < 48) : ((List.range 256).map (fun j => b*256+j)).filter twinAt = groupMembers b := by
  interval_cases b
  · exact memberBlock_0
  · exact memberBlock_1
  · exact memberBlock_2
  · exact memberBlock_3
  · exact memberBlock_4
  · exact memberBlock_5
  · exact memberBlock_6
  · exact memberBlock_7
  · exact memberBlock_8
  · exact memberBlock_9
  · exact memberBlock_10
  · exact memberBlock_11
  · exact memberBlock_12
  · exact memberBlock_13
  · exact memberBlock_14
  · exact memberBlock_15
  · exact memberBlock_16
  · exact memberBlock_17
  · exact memberBlock_18
  · exact memberBlock_19
  · exact memberBlock_20
  · exact memberBlock_21
  · exact memberBlock_22
  · exact memberBlock_23
  · exact memberBlock_24
  · exact memberBlock_25
  · exact memberBlock_26
  · exact memberBlock_27
  · exact memberBlock_28
  · exact memberBlock_29
  · exact memberBlock_30
  · exact memberBlock_31
  · exact memberBlock_32
  · exact memberBlock_33
  · exact memberBlock_34
  · exact memberBlock_35
  · exact memberBlock_36
  · exact memberBlock_37
  · exact memberBlock_38
  · exact memberBlock_39
  · exact memberBlock_40
  · exact memberBlock_41
  · exact memberBlock_42
  · exact memberBlock_43
  · exact memberBlock_44
  · exact memberBlock_45
  · exact memberBlock_46
  · exact memberBlock_47

private theorem mem_members (p : ℕ) :
    p ∈ members ↔ p < 12288 ∧ IsTwinPrimeMember p := by
  simp only [members, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨b, hb, hp⟩
    rw [← memberBlock b hb, List.mem_filter, List.mem_map] at hp
    obtain ⟨⟨j, hj, rfl⟩, ht⟩ := hp
    have hj' := List.mem_range.mp hj
    exact ⟨by omega, (twinAt_iff (by omega)).mp ht⟩
  · rintro ⟨hi, ht⟩
    refine ⟨p/256, by omega, ?_⟩
    rw [← memberBlock (p/256) (by omega), List.mem_filter, List.mem_map]
    exact ⟨⟨p%256, List.mem_range.mpr (by omega), by omega⟩, (twinAt_iff (by omega)).mpr ht⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem nodup_members : members.Nodup := by decide +kernel

private def prefixMembers (n : ℕ) :=
  (List.range (n/256+1)).flatMap groupMembers

private theorem prefix_sublist {n : ℕ} (hn : n ≤ 12269) :
    (prefixMembers n).Sublist members :=
  (List.range_sublist.mpr (show n/256+1 ≤ 48 by omega)).flatMap groupMembers

private theorem prefix_mem {n p : ℕ} (hn : n ≤ 12269) (hp : p ≤ n) :
    p ∈ prefixMembers n ↔ IsTwinPrimeMember p := by
  constructor
  · intro h
    exact ((mem_members p).mp ((prefix_sublist hn).subset h)).2
  · intro h
    unfold prefixMembers
    apply List.mem_flatMap.mpr
    refine ⟨p/256, List.mem_range.mpr (by omega), ?_⟩
    rw [← memberBlock (p/256) (by omega), List.mem_filter, List.mem_map]
    exact ⟨⟨p%256, List.mem_range.mpr (by omega), by omega⟩, (twinAt_iff (by omega)).mpr h⟩

private def count (n : ℕ) :=
  ((prefixMembers n).filter fun p => decide (p ≤ n) && twinAt (2*n-p)).length

private theorem count_eq (n : ℕ) (hn : n ≤ 12269) : A129363 n = count n := by
  classical
  unfold A129363 count
  have parts : ((Finset.range (n+1)).filter (fun p =>
      IsTwinPrimeMember p ∧ IsTwinPrimeMember (2*n-p))) =
      ((prefixMembers n).filter fun p => decide (p ≤ n) && twinAt (2*n-p)).toFinset := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, ht, hq⟩
      exact ⟨(prefix_mem hn (by omega)).mpr ht, by omega, (twinAt_iff (by omega)).mpr hq⟩
    · rintro ⟨ht, hle, hq⟩
      exact ⟨by omega, (prefix_mem hn hle).mp ht, (twinAt_iff (by omega)).mp hq⟩
  have hd : (prefixMembers n).Nodup := List.Nodup.sublist (prefix_sublist hn) nodup_members
  rw [parts, List.toFinset_card_of_nodup (hd.filter _)]

private def listed (n : ℕ) : Bool :=
  [8,9,48,54,198,201,258,348,393,453,558,573,633,678,1623,2103].contains n

private theorem listed_iff (n : ℕ) : listed n = true ↔
    n ∈ ({8,9,48,54,198,201,258,348,393,453,558,573,633,678,1623,2103} : Set ℕ) := by
  simp [listed]

private def plateau (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ count (n-1) = count n ∧ count n = count (n+1))

private theorem plateau_iff {n : ℕ} (hn : n < 12269) : plateau n = true ↔ n ∈ S := by
  simp only [plateau, decide_eq_true_eq, S, Set.mem_ofPred_eq,
    count_eq (n-1) (by omega), count_eq n (by omega), count_eq (n+1) (by omega)]

private def centerAt (u : ℕ) := primeAt (6*u-1) && primeAt (6*u+1)

private theorem center_iff {u : ℕ} (hu : u < 4090) :
    centerAt u = true ↔ (6*u-1).Prime ∧ (6*u+1).Prime := by
  simp only [centerAt, Bool.and_eq_true, primeAt_iff (by omega : 6*u-1 < 24576),
    primeAt_iff (by omega : 6*u+1 < 24576)]

private def pairOK (m u v : ℕ) : Bool :=
  decide (2 ≤ m ∧ u ≠ v ∧ 2*u < m ∧ 2*v < m) &&
    (centerAt u && (centerAt (m-u) && (centerAt v && centerAt (m-v))))

private def around (m : ℕ) (f : ℕ → Bool) :=
  f (3*m-1) && (f (3*m) && f (3*m+1))

private theorem at_neighbor {m n : ℕ} {f : ℕ → Bool} (h : around m f = true)
    (lo : 3*m-1 ≤ n) (hi : n ≤ 3*m+1) : f n = true := by
  simp only [around, Bool.and_eq_true] at h
  rcases (by omega : n = 3*m-1 ∨ n = 3*m ∨ n = 3*m+1) with e|e|e
  · exact e ▸ h.1
  · exact e ▸ h.2.1
  · exact e ▸ h.2.2

-- The two witnesses for m occupy adjacent 12-bit fields.
private def pair (m : ℕ) : ℕ × ℕ :=
  let w := (0x3a0120190110f808a0640171420d908a08703400c0ee08f01200a06b01110c0ee02f00708a03a02d00509300c08700300a00212a0010340280f200711602605f00511b08f02f00306b00202100104d02011608a06701e0b105706e0280640480d50260460191c40ac0d501706b05f0670211420200b604d01e0120dc01117514d06b06405704803a01904600c06701705f00a1650ac08f0640340071bb01201100506b04d05f00302f0020f800102d00c0930480ee00a06404612a06702800713803402600505f04d0ee00304800202f00104602102d02000000003a01e0930570af0aa0ac02811b0ee0260190b60340460171420d911603a06e02102f02003a01201e0111c017a04d0340ac0480d706701900c0d503a01700a1380f704602d02f00712a11601200502001102800301e00202600102f02818d00c02d02601900a03a02102001703400702101e02000508a02601200301100201900104d02d02101702001905700c01e01702800a0ee01202601108900701901201100502601700c00302000200a00101e00c02101200a00705704801e0050190070ee0030050020c000100a00303400201700101200704d0110640050ac02f01200301100200c00106405f04600a15213902800c03400702600a0aa00514d0ee00700302f00200500102d02008f00301e0020b100111b0ee05f0280f808a0260190ac03408701706b04d1c008f04802102f02004601201e0110ee08a04804614209308704601900c11b0d501700a09304d24c0af0d900711603a01200502001103a00301e00203a00108a03408900c06e06701900a11b10c02f0170b10070af02d02f0050d506701200301100202800108704811b02604602803400c02802605700a02602109302002f00702101e02000508f02101e00306b00201900104d02808a0170260190b606b01901704803401701202101109302015c01201e01108f01201100c0ac06b04600a01900c12a08a00a00708905700a00504d0070ee00300500201100100500302000200300101e00200c0010d706e02f00a0d508f02d01904800710e01704600506703a02800304800201200104601121f17508f0340f204d02802102000c0d502601e00a06b0480dc02d02f00706702101900513803401700306400202600108902803402f01901202d01102101703a0200d902f02101e02000c0ee01201100a05703404601902800706701700c00502f02000a00301e00201200101100704d02001200501901103a00300c00204800104600a01900c12a11600a00702001108a00501e00706700300500200c00102d00300a00203a00103a01700c00705f02800a00508f02601200300700204600104d00508a02102000300c00201e00102d00a15212a0930460480070280190280050260170260030930020ee00109306b0210120200110f202003a01e23201e0ee08f02f00c0f208901900a03401908a01701700709303402800510e02f0120030110020110010af08705702d06702102000c08900c01e00a02800a10c0ee02600708900701900502000501700300300200200102800104801e0260120190110b106b06401706b01908f02101700c0f20ac01200a06401108a06701200726401101900505f00c01700300a00200c00105f04600a00708a01201100505700705f00300500210c00100c0030b600200a00106405f0d503a02800709304d02600505f04d11b00303400204800106e0210460201160d502f01e08905704602d0aa08706703a04801916504d02801715b1450f802603a03404d04803a01204601103a02102f02004803402d01e03400c0ee03a03400a09302f02801902d00702601702d0050b609302d00302800201200102001106b03402601e0af08711602602100c02f02001900a02001e02101701e00714202f01e0050280190120030110020d90010190170b602803a01701200c02001101200a01e01101701201100702000c06700500c00a01200300a00200700102d00a00700508a06700500301100200300104600200300100700200c00102d00505700a02100302000200700102801e00a00508a02603a00300700201900104d00502101702000303400201e0010af04812a01204601104d02f05f01908902d15201704800c04d04804600a04602806701201100706b04803a00514204611b00300c00202000105f00a03401e06703a03a00716514206400502f01906700301700203400105f0460dc0d710c08a02801202f01102d02606b02d47224c05704d02f00c02802102000a03a02602601e04d00715c04602800508f02101900302000201700104601e0f808a02f0210c002001901201901103a0170480170d90c004602801900c02601201100a09301115206404d00703a02100c00501100c00a00300a00203a00103400700c00701900500a00501700300300200200102d0010280050210120110030ac00201e0010aa04806702602100c05702001900a03401e02101702000711f0b601e00502f01901200301100204d00101e0190af06e24201701200c04801101900a04603401701201100708900c02100502000a01200300c00200700106e00a05f00527413900700308900200500109308706700300700203400101200502001102600301e00202f00105f02802d00c02602101900a0c004d01e0170280071c002102000506b04801200301100201700102f02106b02002d01901e00c01701201100a0b106b18102801900702601200c0050ac08900a00305f00202100100c00703401100a00506b05f08a00300700200c00101900502d00a0170030640020070011c00af02800521f0120110030480020aa0010640462f61c002100c04802002d00a04601e1bb0f808f00706b0480280050460190260030170020570010d506e06404d0ee02102001203401108f01e05f04815206704603a02f00c06401902d00a08f01708f08702f00718105f02800508a01201100302f00203a00102d02817a17502100c04d02008a00a02801e1750d502100704802016300501e01913900301700202000110c0cd01e0194a415c01701202f01104602602d0191c017a01701201100c06702102000a15212a01e01200c00717a14d00a00506703a01900300700201700100a00517a15203400300700201200101100514d11b01700304800202d00104600c14d11601200a02001108f02801e00713902610c00513800c08a00300a00202100102001704d00715c01e06e00515213901200301100201900104d04612a0170d706702f00c0d503a02d00a28d01204601109300713911602800508f03a00c0030f200200a00105f02f11b08a02100703402003a00506b01e0ee00302800202f00102d02602d01915211b0640170c004d02802102802010c02601e0120480113431bb0b604611602102001902000c01e01701e00a14d10c0d50af0b10070190120110050d501701700306b0020ee00104d00c06701201100a03401106401704800715c11600c00502f00c00a00300a0020ee0010ee00702f00710e00500c0050f800300300200200103a0010280071160ee02100509302008f00301e0020ee00102802104d02008a02601e01911b10c02d0170890480460210200190f80d50170120b10110aa02610e0af13911b01901201100c02101702000a0d503a03a01e00c0070d701200a0050f80d501900300700201700100c00512a10c00a00302f00201200101100712a0ee08f0050ac06b02800300c00202600102600a0930892350d706400708a0210200050b102001e00301e0020ee0010aa08a0ac0890aa0190570191160170b10171650570d70af1630f20d50120120110930110af0aa09304d12a10c08f00c04d00c08f00a04800a2f12d304600704800706e0050460050d500300300200200108f00106e06408f0670b108f21e06b06403a08905f0d508a06703a1d308908705f0640340ee08f0af09305703410e0cd05f02f08f08a05702d09302f0af08706e02d28d08a06e02805704d08702606b0282421c004d0260890480670210460201bb11b02101e04d02006e04605f01e0d508f05f01906b04806701704601908a06703a0171b00570640120570110ee03a05f01203401106e05f05f00c08f06703400a02f00c10c06400a00708a06702f00503400702d0030050021bb00102600302f00202800104d02d08f02604d02104d0200d706e02801e08a02102602016004803a01e04601908f06702101703402006401903401e08a01704801202f01104603a02d01903a01201701104d00c17504602800a28d06701200c01100702600a02f00517a03a00700300c00200500101e00a03a00301e00200700102802601900506702601700326400201700104d02008a02101e01202001101e01201e01106702604601902f00c01901700c00a02101701700a09300701e01200700502101200500301100200300100c00201700100c00a02000c01900a00a0070170120070050f200700500300500200300100300200200100a0010b104d06702100c00718d01100a00504801103a00300700200c00101900500c00a01700300a00200700118105f00700502101200500306b00200300102800215200102600c1420f201200a03401102601702100716502002d00501e00c01200300a0020c000102801e01900706702600c0050f205700a00303400201700101200709301101e00502f02001200301100200c00110c0190af00a03a01701900c04800701700a04600521f0120070030b10020050010200110f800300c0020ac00102800a04d00c06702600a0074c634501700504800702100300500203400101200301100202100106402009302f01e01902d00c03a01705700a0b606b03a01902800701701201100509308908f00303400201200101100c0ac02002d00a02f01e2420d500c0070b608900a00504d0190260030070020570010260050af04802100301200201100102101e0aa0200f803a0cd01e04d00c0d701905700a0d501703401904800703a0170460050ee01201100311f0020120010340111bb14d08a00c08906b02800a02f00c10c02600a0072c30930af00506400702100300500203400101e00305f0023870010af08a08902f02101902d0200d50170aa01e05704d13912a0340280f80120190110b10480af01704602f1bb17502100c04d02001200a01e01112a0ee0280070b604802600501900c08f00300a0020b10010d70210200070d508a01200503401103a0030aa00211b00103a01902f00c08a01702d00a15c1160930870340070af0120110050d508f02600302f0020aa00102d00c10c08a02100a04802008702601e00717514d02600528209302100301900211b00101e01704d0201450f80cd01e1160670190120480110640170460192510f809301703400c05f01201100a10c08f06401201100718606e00c0050ee08a00a00300c00208700100a00717506702600503400706400300500212a00102100302000205f00102d01e14d0f809304809306b0d504602801921f08f0260172550570d703a0640480d508a02101202001108706e03401e11603a06b04d04d00c1630cd01900a08f06702d01704800704603a04600510c08a0120030110020260010870341c014d0c008f04d00c02802102000a03a02602d01e04800714506e04600514d0210190030340020170010b60ac0f806704d02f2aa02f01901202001111b01703a01e18d11f04602802800c02601201100a06b03415201711f00706702100c00502f02000a00301100203a0010b600716506b01900501900c01700300a00204d00108f08a06400712a01201100502001102d00301e00208f00108700c2aa00c02800a01900a08a02601700704d00708700508900502100300300200200101e00116304610c0ee0f803403400c0f80190f700a15201706e02f02f00710e02d02d00503a01201100315b00202800106b02808a02602600c13803406700a14210e0f802102000702f02001e00502d01e06700305f0020340010280190280190260170260170d902f0cd05f05702d0210120120110200110d501e02801e00000002600c0f700c01900a01900a12a0170170070200070dc00501e00501200300300200200106400104d0190d508f01700c0c000c03a00a04800a11b08a01200701100703a0050340050d50030030020020010aa00102f00a13903a10e02d0ac0070cd03a02f00517a10c0280030ac0020260010aa03417511b02f0281380f702602102f02012a11602d01e1c40f202802110e02039102601e01924121e02601721e0f703a0210200190c009301701202001111b08a03401e11f09301901201100c0ee01701900a0b608902d01700c00714d01200a0050b108901200300700202600100c0050f20ac00a00300c00202100100a00721e1c401e0050b100708f00300500221e0010190030ac00201700108906b3362aa0ee0870dc06e0670120cd0110c006b0cd0640d706e08a03a06700c09306b05f00a06b06412a0ee0340070f20b606700506405f0d500302f0020890010ee02d08705f0000000d705f0ac05706e0280b60aa11b02606b04d0c00570dc08a0890570670210480200c004d04601e0dc0ac11b0d50aa06b04d04805f01904d0460670170d70d50b10480cd06404804603a01204601109306b0d505f0af0aa15210c03400c1420ac0af00a0aa06414d11b02f00708903402d00506b05f0f800304800202f00104602803402d08f02606404d05702f10e08a02d02808a0210260200b609304601e0b602812a03a02602104d02002601905701e0ee0170340210480201ef02101e01903a01201701108906b0dc02d04d0190f808a01200c13801101700a0640480d502601200701100c01200501100a02100302000200700102801e00a00506702600a00300700201900100700502101700500306b00200300102800201200102601106b04d06e01905702f10c01702100c04802008a00a04601e0670120110071380f702600504d01915c00300c00205700102100a0480201bb0ee0120070570110460051861380f800301900200c0010af01706e00a14d0670ac06e02f00703a0120110050ee03a04d00304800205f00102800c2f621f02600a0f70d906704602f0072100d50210050f202002d00301e00208f00103a02805703402802605701903a02604d01703402f08702102d02008f02101e01202f01103a01e02d02812a08a02601904800c01901702800a15201702602102000702801201100502601201100302000218100101900c08f02100c00a0f20b101e00a01900711608a00700503401100500302000200300101200200c00106402802d00a02601201901100c00705f01700a00506702100c00300700200a00101100528d24200700302000200500101e00c01700300a00202000106e02101900708f0120110052550ac01700301900206700101200c08901101200a08701111b0ee01200701100c01200500c00a08f00300a00200700112a04600700508a03a00500300700200300100500210c0010050030930020030010c000203a00104d02f2320b106e02d0af06e1390d504803408906b0460280aa08706702606702f2c80f206402d0b10640f80210af0202c321e02801e0ac05f03a0260aa06b0f70d910c0190d90d70210170340200f205706401e1d318612a01202f0110f209302d0190cd06e11b01704d00c06b04d02800a0f70d702601201100708904804600506404602100300c0020c000101e00a0c005f10c0d504d0072aa0d90190050d708901700303a0020570010cd0460d70b610c0120340110b103417510c0b10af21f17502f00c04d02f02d00a06e02d0f803a09300706b0480280050460280260030260020b10011160d50af06408a0210210200ac02002d01e05f01e2101750b103a27d0b60280190dc0190260170640170570340ee0aa0af09302101201201102f01108f01e0aa02d1bb15208a00c04d00c01900a02800a0d501702600704800706e0050460050120030030020020010cd00104d01e0d506708a00c0c008906400a04801915208f01700726409305f0051380f208a0030120020110010ee08718d06e24212a06e05702f00c14503a02d00a31e2d308a06708900711b06702800521012a0260030f700208f00105f02f13911b02d02106b02008a04608901e2b51160670282eb05706e0260570191c011b06b0170000000aa02105f02006703a01e01204d01114d06406e04d17a17503401904800c05f01704600a17510c04602f08900702d01201100511b08f05700304d00202800105f00c08a02603a00a05704806703a04600708f02102000505703401e00303400208a00105f04804d02f04601902f02d15c01703a02d04d04810c0ee0460280ee01202601104803410c02605704614d03a02100c02f02002100a02001e14d0f801e00715b0b108f00502801906700301700203400102d0170890481c00ee02101202001102801201e01106702613810e02f00c06403a00c00a13902101700a04d00703a01e00700517a17500500301100200300101e00201700102d02102000c11b0d701900a0d50120170110ac00704602601900530525100c00301100200a00104d02015c11b01200701100c02100502000a03a00301900200700106701700a00515211601900300700201200101100510c03a02600309300201200101100c14d10c02100a11f02008f02800c00714d02600a00508906b02d00300700202100101700526413801e00304d0020260010280121b001102601905f04802101704602026400c02101e02000a08a01201e0110570070870190340050ee01700c00318d00200a00106e02f12a01201100706b04d01200503401108f00300c00204800102600a02f00c11b08a00a0070f70f20210050200070670030050020f200102600306b0020d500103a01924105702101705702010c06706401e18d0340640120c001112a10c05701904d02f05f01702d00c24c10c0c000a0d904806e0120110073052b00260050f70d908f00300c00206700102100a0f202006404601e0071160f803a00531315b03a0030190020ee0010460170c00340670461630340ee03a05701202f0111520aa02f02d1160ee03402d0b600c0d503a02800a24c03a0280260b100702d02603400511b10c02100302000202100102001e0d502602d01e0b10ac06702d04801908f0210190171380ac01e0170aa04803a02604601214201101901202001102101702001e0c000c03a01e00c00a12a01201100a0930070190170070050ee01700500309300200300101100201200101100709308906700502f00c02100300a00208900101e00a0870071160ee00700515b08900500302000200300101e00211f00103a02105702006701201901127d1d305f01705703424221f01900c16511f01200a02f0112b524c02d00709306b01200501100c0d500300a00206b00111b02600c0070f808f00a00508906b02100300700208a00101e0051380f203a00305f00208a0010480192aa05703a01705f03414d08a0b10890f705708701202f01117a03a06e02d05704d0aa08f02f00c17503a02800a04d04806702604600721f1bb02800504d04802100302000208f00102f01e23204802802104602006702601e01924118d02801705f0570260210200190d90340170120d701106702103a02003402f01901201100c08a01705700a03402f05f01900c00701701200a00504d02f06700300700201200100c00504802000a00301e00208a00100c0070ac02000a00501e01906700300700202000104600501e01910c00301200201100105f04602f01912a03a01701201100c1810ee04d00a06703a02801200c00706402600a00517a03a02f00300700202100100a00511b0f801e00300700202800109300506702601900302000201700106b01e02602108902024108901e01201901102602102001714209301e01902f00c02101701200a0c001101e01904d00701701201100508900c01900300a00201200101100c0b600702100a02000503a01200700306b00200500106e04d02600300700206b00100a0050640480210030070020ac00101200503401103a0030640020c000102801902f00c02601702d00a06b05715203a0c00070210120110050b605701e0030340022f10010b600c06b04d01900a02f02002601701e00704d0480af00504d04601200301100204800101e01704804600000004600c2aa08901200a0200110d501701e00705704d08a00508900c01200300a00203400103a01704600713911600c00503402f00a00301100217500102f00704802f02d00502800c08f00300a00206b00108f02802800708a02602100503402002600301e00202100102102002f02002101e01e0192b01bb01e0170d903403a0190280190f801701701202f0110aa01703402d11601201201101100c1bb01201100a1520ee02600c00c00706e00a00a00510c08f00700300700200500100700506700300300200200100300101900208a00101e01715b00c08705f04800a15c08f0190120110070d70170c00050d508a03a00300c00201200101100a13912a0f20dc02f0070cd03a00c00514d0ee00a00302f00206e0010280070000000260051420ac04600302800206700102602125502006402613801e08a06702802113802002602101e0190ee03a01e01709303403a0210200190d506701701202f01106401703402d14d11601901201100c01701201100a12a10c02d02600c00702801200a00510c02600a0030070020260010070050d50210050032320020030010070020670010170052c821e0190030ac00201700101901224101104601706e05703a01203401106b00c0af01201100a0ee08a02f00c16000702d00a00c0050ee03a00700306b00200500104800702600300500215b00102800306400202100102f0200f705702d01e0f205f0f802105f02015b0f201e01915b08902601709308705704d06e0190570340170120200111420480cd01e04602f06701201100c0f704d01900a0b604d21f01700c0070f204800a0050480460120030070020d90010210050ac02002600300c0020340010af00a0ac06b08a02101900713802f0170050cd02d0ee00304d00203400101901202801111b0170480260d902f0aa04602d00c06701201100a0c00200aa06401e00728d17a00c0051d31c400a00301900203a0010170070b602002100502001e08f0030120020110010ee08a04801908a0670190170ac00c02d0170aa00a1c008f04d01201100702801201100508a02604800300c00203a00100c00a08a02102000a0b100708701e0070052420ee0050030ac00200300102f00201700104d02d0f209306702106b02014d01201e01121e0f70460260d908908f06701900c0f208901700a08702017a08a01e00728218d01200505701102600301900209300106401705700c06702102000a1420d901e01201100724c21f02f0050f708901900300c00201700104600a0f20d90af02804800702601201100521e06b0460030b600202100102000c1c40c001e00a0b106417a0670480072640c001900505f0340170030480020b600105f04603402f11601202d01106b0570d50aa09302f00000002800c0b10ac02600a06404d08f03a0280070ac04d02100504802002600301e00204800102d02104602006702101e0190ac05701e0170ac0aa1750260930192410c001701208901102101703a02009304d01e01201100c02101201100a04803401e01900c0070ee01700a00508902f00a00300700201200100700509308900500302800200300100c00216000102100a09302011602600c00703402000a00506b01e02100300700202f00101700502d01903a00301700211f00101901202801106701702601206b01108f06404d00c14d01201100a02000c05f02d00a00721f21000c00508900700a00300500202600100700306b00200500105f04d02100301200201100103a01e0570480ee03a04d04605700c06701903400a10c01704803404d0070af04602f00517a01201100304800202d00104804617512a02800c06b04802600a04603403a0260640070ac04d02100502f02002100301e00204800103a01e0480460000000280190f20340190170480340ee01708704603402f02101202001102601201e0110d902f10e03a02800c08a02100c00a04d03401700a0280071bb15200700502f02000500301100200300101e0020200010d708f01900c0d501201100a21e0f70260170190070f80ee00c00502001100a00301100215c00101200701100c02100500c00a0ee00300a00200700115201700700515206700500300700200300100500214d00102600300c00201200100c00a12a0d501e00a0200070dc08f00700515c08f0050030b100200300100700208a0010170050f20ac01200301100211b00104d01205701103a02102000c14d11601e00a09300c04603a00a00717a15c01900504d00701700300500210c00102d00304800201200102001114d03a02801e0ac09306e02604800c13908f01900a0f70b102101702000708a06701e0050ac0890120030110020f800101e01911f0340280170c000c12a02601900a0f702f0170120110070ee02102000509306b01200300c00215200102600a14213808a01900c00708f01700a0050890200260030070020120010110050b106b02100301900206700101700c08905706400a0870640d508a0120070d90110170050d705f03a00305f00200c00103a01201100a15211605703404800714510e00c00514d10c00a00306b00202d00102f00710c0f802800509304d02600304d00202600103a02806b0480260210460200d502102001e08903402101e0570200f806701e01905702f01901705f02d03a01703a01911f0b10170120280110ee01202601104d03408f01201100c10c0ee00c00a02f02002d00a00c00711b0d500700509304d00500300700200300100500204800102600304600202100102001202001102101e02001e08f03a08701e03400c0aa01901900a08a01701901702f00708701702d00503a01201100301100201200102801117a10c02600c02f00c02100a00c00a0f802600a00702000702d0050070050210030030020020010030010190020260010210170c002001901201e01102101702001209301108701e01900c06701201100a06b00c06401900a0070ee01700c00501100700a00300500201200100700300c00200500102d00a08f00300c00200700102100a02000511b08a0070030480020050010480460d500301900202000106701703401e08f0670640480c004d04601201901108f08a02d01706b04805f03a04600c0ee08a01200a03401108702603400712a03a05700502f00c02100300a00215200102d01e0ac0070af0670280050f806701900303400201700108704811b11604602102f02002101201e01108f02606b01e0b604d0aa06e01900c06702101700a09304801e01704600706703a01200502001101200301100201700104d03408900c08a05f00c00a08f01201100a06b00704602d0070050d508a00500301100200300106400202600104d00702f00c02100502000a02100301e00200700104601e02800508a06701900304d00201700106e02f11601702d02104802002d01201e01103a01202801106b04d02802601900c03a02600c00a0ac04802100a02000706702100700508901100500305f00200300101900200c00101901705700a02601704803a02f00702801201100502101201100303400201e00102800c15202100c00a04802f01900a02d00703a01700700504802000500301e00200300101100206b00106704608701908f01201100c05702002d00a06401e0ee08a00c00703401100a00503401902600300700200c00104600502d00a02100301200200700106401e02800517503a02600300c00201900102800a03a01702602102000702602101e00502601201100302000202100101e01908f02101700c08903401700a04d01906702601200702f01101200502d01101700301200200c00101e01200c00a02101201100a00c00701e01900700508a01700500300700200300100500201200100500304800200300101900200300100c00206b00102100a02f02000000000c00702001100a00506401e06700300700200c00101200501100a02600301700200700102101200c00503a02100a00301100201e00100c00708a06700a00508900c01700300700201700102100502000701200300500201200101100302000202800101900c08a02600c00a05703404600a0190070d502100700502f01100500302d00200300101200200c00106701902800a03a01704802600c00704603a00a00503a01201100300700206400101e00500000000c00304d00200a00102801912a03a0170070b604802800504804602600301200201100102802604801e02602102f02002f00c02101e01900a0f802101e01704d00701e01902800502601701200301100201700103402f01701202001102000c01e01201100a10c01201100c08900701900a00c00503a01700700309300200500102000701200300500201100100500301e00200300100c00200c00101700a01900a08a03a01700700000001200501100502600300300200200101200101100c0ee02101900a02000c01701200a00700000000a0050890070120030050020170010050030d900200300100700201200100a00506b01101e00300700200000000c00505700c00a00300a00201700101e0070c000706400502f00501200300300200200101700104d02f00000002800c05704801200a0460110000000280070b108902100502000c0f800300a00204d0010670210200070f80d50190050ac04801700304600208f00104801905703401701203401108f08a0890480c002f03a01201100c0d508a02d00a0000000aa08700c0070ee03a00a00504803402600300700203a00102100502f02002100301e0020d500102801e09308902d0260280190d508f0190170b108902101708702008a02601e01202001102801201e01102602102001902f00c01e01700c00a06702101700a04d00701901200700508a01700500301100200300100c00201200101100a02000c08a02600a0070d501200c00506b00700a00300500208f00100700306b00200500106405f06700300700201100101700506405f00000004800200c00103a01201100a08f0670aa06b0570070aa06400c00506703a00a00304d00205f00102f00700000002100504802002600301e00208f00102f02804d04802602102001908f08a01e01706b0480280210460200670260190120ac01102801706405702602102001903400c01701201100a03a02103a02002f00701901200c00506701700a00302f00201900100c00701701200a00504802f02600300700201200100c00504d02000a00301e00202600100c00704802000a00501e01902100300700202000101700501e01902600301200201100101901201901102101701701201100c04601e00c00a02101201100a00c00701e01900700500000000500300700200300100500201200100700300700200500101e00501200300300200200100a00104d01900000000c00700000000a00501e01103a00300700201100101900501900c01700300a00200c00100000000a00702101201100501100701e00300500203a00100c00300c00200a00103400a02601702100702000702800501e00501200300300200200101e00104601900000001700c00000001900a08705702601701200705701101900505702001200301100200c00100000004d00a03a01201100c02f00701700a02d00500000000700302f00200500102801101200300700206b00102d00502800c02100300a00202000101e00a01e00700000000700500000000500301900200300101700203400100000002f01900000001201102f01103a01902f02d00000001200c01100c02600a02800a00000001100700c00702100500a00502600300300200200100a00101e00506702100700303400200500104601906700301700202f00101701202001100000001e01203401103a01201100c00000001100a02f00c03a01700a00700000000a00502000700a00300500200000000500302f00200300100c00200300100a00202000104602601e00700000001200502001102100301900200000001e01702000c06402101900a00000001701201100705f01701900500000001200300c00201200101100a00000002f01200c00702d01200a00500000000a00300700202800100700500000000500300700200300100500202100100500300000000300101900202100102001700000001e01902001e00000001e01204d01100000003401901701201701103400c03a01702f00a00000001100c01100701200a01100500000000700300c00200500100c00a00000000700200700102100500700502600300300200200100300101e00202100102001900000001e01702001900000001e01700000001901202001100000001901202f01100000002d00c00000001100a02000c01701200a00700000000c00500000000a00300500200000000700302000200500100c00700000000500201100102100300700200000001700502f00c02800300a00202600101701201100700000002800500000001200300c00201200101100a00000002602100c00702601900a00500000000a00300700202100100700500000000500300000000300101900202100101200c00000001700a00000000000001200701100c01200501100a01700300000000700101901200a00501701200a00300700201700100700500000000500301100200300100700200000000700500000000500300a00200300100700200700100000000700500000000300200200100300100700200000000700500000000500300a00200300100700200700100000000a005000000003002002001000000007005000000005003000000003001005002000000000000000000003001000000000000000000000000000000000000000000000000 : ℕ) >>> (24*m)
  (w%4096, (w/4096)%4096)

private def check (m : ℕ) : Bool :=
  if m < 4090 then
    let (u,v) := pair m
    if u = 0 then around m (fun n => plateau n == listed n)
    else pairOK m u v && around m (fun n => !listed n)
  else true

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_0 : allBelow 64 (fun j => check (0*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_1 : allBelow 64 (fun j => check (1*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_2 : allBelow 64 (fun j => check (2*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_3 : allBelow 64 (fun j => check (3*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_4 : allBelow 64 (fun j => check (4*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_5 : allBelow 64 (fun j => check (5*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_6 : allBelow 64 (fun j => check (6*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_7 : allBelow 64 (fun j => check (7*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_8 : allBelow 64 (fun j => check (8*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_9 : allBelow 64 (fun j => check (9*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_10 : allBelow 64 (fun j => check (10*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_11 : allBelow 64 (fun j => check (11*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_12 : allBelow 64 (fun j => check (12*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_13 : allBelow 64 (fun j => check (13*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_14 : allBelow 64 (fun j => check (14*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_15 : allBelow 64 (fun j => check (15*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_16 : allBelow 64 (fun j => check (16*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_17 : allBelow 64 (fun j => check (17*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_18 : allBelow 64 (fun j => check (18*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_19 : allBelow 64 (fun j => check (19*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_20 : allBelow 64 (fun j => check (20*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_21 : allBelow 64 (fun j => check (21*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_22 : allBelow 64 (fun j => check (22*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_23 : allBelow 64 (fun j => check (23*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_24 : allBelow 64 (fun j => check (24*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_25 : allBelow 64 (fun j => check (25*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_26 : allBelow 64 (fun j => check (26*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_27 : allBelow 64 (fun j => check (27*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_28 : allBelow 64 (fun j => check (28*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_29 : allBelow 64 (fun j => check (29*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_30 : allBelow 64 (fun j => check (30*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_31 : allBelow 64 (fun j => check (31*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_32 : allBelow 64 (fun j => check (32*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_33 : allBelow 64 (fun j => check (33*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_34 : allBelow 64 (fun j => check (34*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_35 : allBelow 64 (fun j => check (35*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_36 : allBelow 64 (fun j => check (36*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_37 : allBelow 64 (fun j => check (37*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_38 : allBelow 64 (fun j => check (38*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_39 : allBelow 64 (fun j => check (39*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_40 : allBelow 64 (fun j => check (40*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_41 : allBelow 64 (fun j => check (41*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_42 : allBelow 64 (fun j => check (42*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_43 : allBelow 64 (fun j => check (43*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_44 : allBelow 64 (fun j => check (44*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_45 : allBelow 64 (fun j => check (45*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_46 : allBelow 64 (fun j => check (46*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_47 : allBelow 64 (fun j => check (47*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_48 : allBelow 64 (fun j => check (48*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_49 : allBelow 64 (fun j => check (49*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_50 : allBelow 64 (fun j => check (50*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_51 : allBelow 64 (fun j => check (51*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_52 : allBelow 64 (fun j => check (52*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_53 : allBelow 64 (fun j => check (53*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_54 : allBelow 64 (fun j => check (54*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_55 : allBelow 64 (fun j => check (55*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_56 : allBelow 64 (fun j => check (56*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_57 : allBelow 64 (fun j => check (57*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_58 : allBelow 64 (fun j => check (58*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_59 : allBelow 64 (fun j => check (59*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_60 : allBelow 64 (fun j => check (60*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_61 : allBelow 64 (fun j => check (61*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_62 : allBelow 64 (fun j => check (62*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock_63 : allBelow 64 (fun j => check (63*64+j)) = true := by decide +kernel
set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
private theorem centerBlock (b : ℕ) (hb : b < 64) : allBelow 64 (fun j => check (b*64+j)) = true := by
  interval_cases b
  · exact centerBlock_0
  · exact centerBlock_1
  · exact centerBlock_2
  · exact centerBlock_3
  · exact centerBlock_4
  · exact centerBlock_5
  · exact centerBlock_6
  · exact centerBlock_7
  · exact centerBlock_8
  · exact centerBlock_9
  · exact centerBlock_10
  · exact centerBlock_11
  · exact centerBlock_12
  · exact centerBlock_13
  · exact centerBlock_14
  · exact centerBlock_15
  · exact centerBlock_16
  · exact centerBlock_17
  · exact centerBlock_18
  · exact centerBlock_19
  · exact centerBlock_20
  · exact centerBlock_21
  · exact centerBlock_22
  · exact centerBlock_23
  · exact centerBlock_24
  · exact centerBlock_25
  · exact centerBlock_26
  · exact centerBlock_27
  · exact centerBlock_28
  · exact centerBlock_29
  · exact centerBlock_30
  · exact centerBlock_31
  · exact centerBlock_32
  · exact centerBlock_33
  · exact centerBlock_34
  · exact centerBlock_35
  · exact centerBlock_36
  · exact centerBlock_37
  · exact centerBlock_38
  · exact centerBlock_39
  · exact centerBlock_40
  · exact centerBlock_41
  · exact centerBlock_42
  · exact centerBlock_43
  · exact centerBlock_44
  · exact centerBlock_45
  · exact centerBlock_46
  · exact centerBlock_47
  · exact centerBlock_48
  · exact centerBlock_49
  · exact centerBlock_50
  · exact centerBlock_51
  · exact centerBlock_52
  · exact centerBlock_53
  · exact centerBlock_54
  · exact centerBlock_55
  · exact centerBlock_56
  · exact centerBlock_57
  · exact centerBlock_58
  · exact centerBlock_59
  · exact centerBlock_60
  · exact centerBlock_61
  · exact centerBlock_62
  · exact centerBlock_63

theorem finite_range : OMA.R_oeis_a175931_R1.H1 := by
  intro n hn
  let m := (n+1)/3
  have hm : m < 4090 := by dsimp [m]; omega
  have lo : 3*m-1 ≤ n := by dsimp [m]; omega
  have hi : n ≤ 3*m+1 := by dsimp [m]; omega
  have valid := below (centerBlock (m/64) (by omega)) (show m%64 < 64 by omega)
  change check (m/64*64+m%64) = true at valid
  rw [show m/64*64+m%64=m by omega] at valid
  rw [check, if_pos hm] at valid
  obtain ⟨u,v,hpair⟩ : ∃ u v, pair m = (u,v) :=
    ⟨(pair m).1, (pair m).2, rfl⟩
  rw [hpair] at valid
  by_cases hz : u = 0
  · simp only [hz, if_true] at valid
    have tested : (plateau n == listed n) = true :=
      at_neighbor (f := fun i => plateau i == listed i) valid lo hi
    have same : plateau n = listed n := beq_iff_eq.mp tested
    rw [← listed_iff, ← plateau_iff hn, same]
  · simp only [if_neg hz, Bool.and_eq_true] at valid
    obtain ⟨good, outside⟩ := valid
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨h2, hne, hu, hv⟩, h₁, h₂, h₃, h₄⟩ := good
    obtain ⟨a,b⟩ := (center_iff (by omega)).mp h₁
    obtain ⟨c,d⟩ := (center_iff (by omega)).mp h₂
    obtain ⟨e,f⟩ := (center_iff (by omega)).mp h₃
    obtain ⟨g,h⟩ := (center_iff (by omega)).mp h₄
    have hnot := excludes h2 lo hi ⟨u,v,hne,hu,hv,a,b,c,d,e,f,g,h⟩
    have out : (!listed n) = true := at_neighbor outside lo hi
    constructor
    · intro hS
      exact (hnot hS).elim
    · intro hL
      rw [(listed_iff n).mpr hL] at out
      contradiction

end TwinPrimePlateaus

theorem OMA.solution : OMA.R_oeis_a175931_R1.H1 := TwinPrimePlateaus.finite_range
