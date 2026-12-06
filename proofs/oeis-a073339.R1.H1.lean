import OMAReductions.R_oeis_a073339_R1

open OMA.S_oeis_a073339

private def advance (k x : ℕ) : ℕ :=
  (x - k / x) + (k / x - x)

private theorem natAbs_sub_nat (x y : ℕ) :
    ((x : ℤ) - (y : ℤ)).natAbs = (x - y) + (y - x) := by
  omega

private theorem abs_step (k : ℕ) (z : ℤ) :
    (z - (k : ℤ).tdiv z).natAbs = advance k z.natAbs := by
  cases z with
  | ofNat x =>
    change ((x : ℤ) - (k : ℤ).tdiv (x : ℤ)).natAbs = advance k x
    rw [Int.natCast_tdiv_eq_ediv, ← Int.natCast_ediv]
    exact natAbs_sub_nat _ _
  | negSucc x =>
    change (-((x + 1 : ℕ) : ℤ) - (k : ℤ).tdiv (-((x + 1 : ℕ) : ℤ))).natAbs =
      advance k (x + 1)
    rw [Int.tdiv_neg, Int.natCast_tdiv_eq_ediv, ← Int.natCast_ediv]
    let q := k / (x + 1)
    change (-((x + 1 : ℕ) : ℤ) - -(q : ℤ)).natAbs = advance k (x + 1)
    rw [show -((x + 1 : ℕ) : ℤ) - -(q : ℤ) = -(((x + 1 : ℕ) : ℤ) - q) by ring,
      Int.natAbs_neg]
    exact natAbs_sub_nat _ _

private def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | len + 1, k, x => run len (k + 1) (advance k x)

private theorem run_abs (n k len : ℕ) (hk : 1 ≤ k) :
    run len k (b n k).natAbs = (b n (k + len)).natAbs := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih =>
    have hstep : advance k (b n k).natAbs = (b n (k + 1)).natAbs := by
      cases k with
      | zero => omega
      | succ k => exact (abs_step (k + 1) (b n (k + 1))).symm
    rw [run, hstep, ih (k + 1) (by omega)]
    congr 2
    omega

private theorem run_add (s t k x : ℕ) :
    run (s + t) k x = run t (k + s) (run s k x) := by
  induction s generalizing k x with
  | zero => simp [run]
  | succ s ih =>
    rw [Nat.succ_add, run, ih, run]
    congr 1
    omega

private def Ends (k x : ℕ) : Prop := ∃ len, run len k x = 0

private theorem halt (k : ℕ) : Ends k 0 := ⟨0, rfl⟩

private theorem back (k x len next : ℕ) (h : run len k x = next)
    (tail : Ends (k + len) next) : Ends k x := by
  obtain ⟨t, ht⟩ := tail
  exact ⟨len + t, by simpa only [run_add, h] using ht⟩

private theorem t689027_0 : Ends 689027 0 := halt 689027

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t682685_90119 : Ends 682685 90119 :=
  back 682685 90119 6342 0 (by decide) t689027_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t672685_77787 : Ends 672685 77787 :=
  back 672685 77787 10000 90119 (by decide) t682685_90119

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t662685_89572 : Ends 662685 89572 :=
  back 662685 89572 10000 77787 (by decide) t672685_77787

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t652685_141050 : Ends 652685 141050 :=
  back 652685 141050 10000 89572 (by decide) t662685_89572

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t642685_176255 : Ends 642685 176255 :=
  back 642685 176255 10000 141050 (by decide) t652685_141050

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t632685_206255 : Ends 632685 206255 :=
  back 632685 206255 10000 176255 (by decide) t642685_176255

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t622685_49448 : Ends 622685 49448 :=
  back 622685 49448 10000 206255 (by decide) t632685_206255

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t612685_117912 : Ends 612685 117912 :=
  back 612685 117912 10000 49448 (by decide) t622685_49448

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t602685_156888 : Ends 602685 156888 :=
  back 602685 156888 10000 117912 (by decide) t612685_117912

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t592685_186888 : Ends 592685 186888 :=
  back 592685 186888 10000 156888 (by decide) t602685_156888

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t582685_16621 : Ends 582685 16621 :=
  back 582685 16621 10000 186888 (by decide) t592685_186888

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t572685_68379 : Ends 572685 68379 :=
  back 572685 68379 10000 16621 (by decide) t582685_16621

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t562685_50203 : Ends 562685 50203 :=
  back 562685 50203 10000 68379 (by decide) t572685_68379

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t552685_48114 : Ends 552685 48114 :=
  back 552685 48114 10000 50203 (by decide) t562685_50203

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t542685_62984 : Ends 542685 62984 :=
  back 542685 62984 10000 48114 (by decide) t552685_48114

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t532685_117066 : Ends 532685 117066 :=
  back 532685 117066 10000 62984 (by decide) t542685_62984

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t522685_150855 : Ends 522685 150855 :=
  back 522685 150855 10000 117066 (by decide) t532685_117066

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t512685_177867 : Ends 512685 177867 :=
  back 512685 177867 10000 150855 (by decide) t522685_150855

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t502685_197867 : Ends 502685 197867 :=
  back 502685 197867 10000 177867 (by decide) t512685_177867

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t492685_217867 : Ends 492685 217867 :=
  back 492685 217867 10000 197867 (by decide) t502685_197867

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t482685_237867 : Ends 482685 237867 :=
  back 482685 237867 10000 217867 (by decide) t492685_217867

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t472685_249257 : Ends 472685 249257 :=
  back 472685 249257 10000 237867 (by decide) t482685_237867

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t462685_259257 : Ends 462685 259257 :=
  back 462685 259257 10000 249257 (by decide) t472685_249257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t452685_269257 : Ends 452685 269257 :=
  back 452685 269257 10000 259257 (by decide) t462685_259257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t442685_279257 : Ends 442685 279257 :=
  back 442685 279257 10000 269257 (by decide) t452685_269257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t432685_289257 : Ends 432685 289257 :=
  back 432685 289257 10000 279257 (by decide) t442685_279257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t422685_299257 : Ends 422685 299257 :=
  back 422685 299257 10000 289257 (by decide) t432685_289257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t412685_309257 : Ends 412685 309257 :=
  back 412685 309257 10000 299257 (by decide) t422685_299257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t402685_319257 : Ends 402685 319257 :=
  back 402685 319257 10000 309257 (by decide) t412685_309257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t392685_329257 : Ends 392685 329257 :=
  back 392685 329257 10000 319257 (by decide) t402685_319257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t382685_339257 : Ends 382685 339257 :=
  back 382685 339257 10000 329257 (by decide) t392685_329257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t372685_349257 : Ends 372685 349257 :=
  back 372685 349257 10000 339257 (by decide) t382685_339257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t362685_359257 : Ends 362685 359257 :=
  back 362685 359257 10000 349257 (by decide) t372685_349257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t352685_54838 : Ends 352685 54838 :=
  back 352685 54838 10000 359257 (by decide) t362685_359257

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t342685_95384 : Ends 342685 95384 :=
  back 342685 95384 10000 54838 (by decide) t352685_54838

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t332685_121037 : Ends 332685 121037 :=
  back 332685 121037 10000 95384 (by decide) t342685_95384

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t322685_141037 : Ends 322685 141037 :=
  back 322685 141037 10000 121037 (by decide) t332685_121037

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t312685_159159 : Ends 312685 159159 :=
  back 312685 159159 10000 141037 (by decide) t322685_141037

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t302685_169159 : Ends 302685 169159 :=
  back 302685 169159 10000 159159 (by decide) t312685_159159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t292685_179159 : Ends 292685 179159 :=
  back 292685 179159 10000 169159 (by decide) t302685_169159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t282685_189159 : Ends 282685 189159 :=
  back 282685 189159 10000 179159 (by decide) t292685_179159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t272685_199159 : Ends 272685 199159 :=
  back 272685 199159 10000 189159 (by decide) t282685_189159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t262685_209159 : Ends 262685 209159 :=
  back 262685 209159 10000 199159 (by decide) t272685_199159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t252685_219159 : Ends 252685 219159 :=
  back 252685 219159 10000 209159 (by decide) t262685_209159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t242685_229159 : Ends 242685 229159 :=
  back 242685 229159 10000 219159 (by decide) t252685_219159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t232685_16380 : Ends 232685 16380 :=
  back 232685 16380 10000 229159 (by decide) t242685_229159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t222685_32470 : Ends 222685 32470 :=
  back 222685 32470 10000 16380 (by decide) t232685_16380

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t212685_11886 : Ends 212685 11886 :=
  back 212685 11886 10000 32470 (by decide) t222685_32470

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t202685_28764 : Ends 202685 28764 :=
  back 202685 28764 10000 11886 (by decide) t212685_11886

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t192685_8630 : Ends 192685 8630 :=
  back 192685 8630 10000 28764 (by decide) t202685_28764

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t182685_10864 : Ends 182685 10864 :=
  back 182685 10864 10000 8630 (by decide) t192685_8630

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t172685_54470 : Ends 172685 54470 :=
  back 172685 54470 10000 10864 (by decide) t182685_10864

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t162685_75397 : Ends 162685 75397 :=
  back 162685 75397 10000 54470 (by decide) t172685_54470

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t152685_87775 : Ends 152685 87775 :=
  back 152685 87775 10000 75397 (by decide) t162685_75397

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t142685_97775 : Ends 142685 97775 :=
  back 142685 97775 10000 87775 (by decide) t152685_87775

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t132685_107775 : Ends 132685 107775 :=
  back 132685 107775 10000 97775 (by decide) t142685_97775

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t122685_117775 : Ends 122685 117775 :=
  back 122685 117775 10000 107775 (by decide) t132685_107775

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t112685_32045 : Ends 112685 32045 :=
  back 112685 32045 10000 117775 (by decide) t122685_117775

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t102685_52757 : Ends 102685 52757 :=
  back 102685 52757 10000 32045 (by decide) t112685_32045

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t92685_62757 : Ends 92685 62757 :=
  back 92685 62757 10000 52757 (by decide) t102685_52757

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t82685_72757 : Ends 82685 72757 :=
  back 82685 72757 10000 62757 (by decide) t92685_62757

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t72685_25670 : Ends 72685 25670 :=
  back 72685 25670 10000 72757 (by decide) t82685_72757

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t62685_39939 : Ends 62685 39939 :=
  back 62685 39939 10000 25670 (by decide) t72685_25670

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t52685_49939 : Ends 52685 49939 :=
  back 52685 49939 10000 39939 (by decide) t62685_39939
private theorem t43827_0 : Ends 43827 0 := halt 43827

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t42685_1218 : Ends 42685 1218 :=
  back 42685 1218 10000 49939 (by decide) t52685_49939

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t41828_12031 : Ends 41828 12031 :=
  back 41828 12031 1999 0 (by decide) t43827_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t32685_20187 : Ends 32685 20187 :=
  back 32685 20187 10000 1218 (by decide) t42685_1218

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t31828_25928 : Ends 31828 25928 :=
  back 31828 25928 10000 12031 (by decide) t41828_12031

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t22685_11531 : Ends 22685 11531 :=
  back 22685 11531 10000 20187 (by decide) t32685_20187

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t21828_16138 : Ends 21828 16138 :=
  back 21828 16138 10000 25928 (by decide) t31828_25928

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t12685_8469 : Ends 12685 8469 :=
  back 12685 8469 10000 11531 (by decide) t22685_11531

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t11828_10906 : Ends 11828 10906 :=
  back 11828 10906 10000 16138 (by decide) t21828_16138
private theorem t5793_0 : Ends 5793 0 := halt 5793

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t5767_41 : Ends 5767 41 :=
  back 5767 41 26 0 (by decide) t5793_0
private theorem t2741_0 : Ends 2741 0 := halt 2741

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t2685_376 : Ends 2685 376 :=
  back 2685 376 10000 8469 (by decide) t12685_8469

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t2583_277 : Ends 2583 277 :=
  back 2583 277 102 376 (by decide) t2685_376
private theorem t2230_0 : Ends 2230 0 := halt 2230

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1828_61 : Ends 1828 61 :=
  back 1828 61 10000 10906 (by decide) t11828_10906

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1825_116 : Ends 1825 116 :=
  back 1825 116 3 61 (by decide) t1828_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1821_30 : Ends 1821 30 :=
  back 1821 30 3946 41 (by decide) t5767_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1820_30 : Ends 1820 30 :=
  back 1820 30 1 30 (by decide) t1821_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1739_5 : Ends 1739 5 :=
  back 1739 5 491 0 (by decide) t2230_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1706_29 : Ends 1706 29 :=
  back 1706 29 33 5 (by decide) t1739_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1702_29 : Ends 1702 29 :=
  back 1702 29 4 29 (by decide) t1706_29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1642_67 : Ends 1642 67 :=
  back 1642 67 941 277 (by decide) t2583_277

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1539_128 : Ends 1539 128 :=
  back 1539 128 281 30 (by decide) t1820_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1531_15 : Ends 1531 15 :=
  back 1531 15 8 128 (by decide) t1539_128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1454_359 : Ends 1454 359 :=
  back 1454 359 77 15 (by decide) t1531_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1376_339 : Ends 1376 339 :=
  back 1376 339 445 30 (by decide) t1821_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1205_165 : Ends 1205 165 :=
  back 1205 165 4562 41 (by decide) t5767_41
private theorem t1169_0 : Ends 1169 0 := halt 1169
private theorem t1167_0 : Ends 1167 0 := halt 1167
private theorem t1166_0 : Ends 1166 0 := halt 1166
private theorem t1164_0 : Ends 1164 0 := halt 1164
private theorem t1163_0 : Ends 1163 0 := halt 1163

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1115_274 : Ends 1115 274 :=
  back 1115 274 52 0 (by decide) t1167_0
private theorem t1108_0 : Ends 1108 0 := halt 1108
private theorem t1107_0 : Ends 1107 0 := halt 1107

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1090_6 : Ends 1090 6 :=
  back 1090 6 17 0 (by decide) t1107_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1082_57 : Ends 1082 57 :=
  back 1082 57 657 5 (by decide) t1739_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1023_43 : Ends 1023 43 :=
  back 1023 43 1662 376 (by decide) t2685_376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1018_18 : Ends 1018 18 :=
  back 1018 18 5 43 (by decide) t1023_43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1017_335 : Ends 1017 335 :=
  back 1017 335 808 116 (by decide) t1825_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1007_332 : Ends 1007 332 :=
  back 1007 332 821 61 (by decide) t1828_61
private theorem t969_0 : Ends 969 0 := halt 969

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t953_24 : Ends 953 24 :=
  back 953 24 70 43 (by decide) t1023_43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t951_10 : Ends 951 10 :=
  back 951 10 1632 277 (by decide) t2583_277

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t930_94 : Ends 930 94 :=
  back 930 94 601 15 (by decide) t1531_15
private theorem t906_0 : Ends 906 0 := halt 906
private theorem t867_0 : Ends 867 0 := halt 867

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t865_116 : Ends 865 116 :=
  back 865 116 674 128 (by decide) t1539_128
private theorem t864_0 : Ends 864 0 := halt 864

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t861_7 : Ends 861 7 :=
  back 861 7 515 339 (by decide) t1376_339

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t806_34 : Ends 806 34 :=
  back 806 34 61 0 (by decide) t867_0
private theorem t804_0 : Ends 804 0 := halt 804
private theorem t802_0 : Ends 802 0 := halt 802
private theorem t801_0 : Ends 801 0 := halt 801

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t796_42 : Ends 796 42 :=
  back 796 42 8 0 (by decide) t804_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t796_9 : Ends 796 9 :=
  back 796 9 6 0 (by decide) t802_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t792_47 : Ends 792 47 :=
  back 792 47 161 24 (by decide) t953_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t771_15 : Ends 771 15 :=
  back 771 15 25 9 (by decide) t796_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t769_15 : Ends 769 15 :=
  back 769 15 2 15 (by decide) t771_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t760_17 : Ends 760 17 :=
  back 760 17 1065 116 (by decide) t1825_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t759_17 : Ends 759 17 :=
  back 759 17 1061 30 (by decide) t1820_30
private theorem t756_0 : Ends 756 0 := halt 756

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t755_50 : Ends 755 50 :=
  back 755 50 409 0 (by decide) t1164_0
private theorem t755_0 : Ends 755 0 := halt 755
private theorem t754_0 : Ends 754 0 := halt 754

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t753_50 : Ends 753 50 :=
  back 753 50 362 274 (by decide) t1115_274

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t753_20 : Ends 753 20 :=
  back 753 20 3 0 (by decide) t756_0
private theorem t752_0 : Ends 752 0 := halt 752
private theorem t751_0 : Ends 751 0 := halt 751

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t739_19 : Ends 739 19 :=
  back 739 19 230 0 (by decide) t969_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t736_4 : Ends 736 4 :=
  back 736 4 125 7 (by decide) t861_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t735_4 : Ends 735 4 :=
  back 735 4 25 17 (by decide) t760_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t734_179 : Ends 734 179 :=
  back 734 179 26 17 (by decide) t760_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t733_55 : Ends 733 55 :=
  back 733 55 3 4 (by decide) t736_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t730_83 : Ends 730 83 :=
  back 730 83 3 55 (by decide) t733_55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t729_11 : Ends 729 11 :=
  back 729 11 5 179 (by decide) t734_179

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t728_11 : Ends 728 11 :=
  back 728 11 31 17 (by decide) t759_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t723_139 : Ends 723 139 :=
  back 723 139 979 29 (by decide) t1702_29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t723_48 : Ends 723 48 :=
  back 723 48 5 11 (by decide) t728_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t718_3 : Ends 718 3 :=
  back 718 3 51 15 (by decide) t769_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t716_42 : Ends 716 42 :=
  back 716 42 2 3 (by decide) t718_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t715_137 : Ends 715 137 :=
  back 715 137 77 47 (by decide) t792_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t712_61 : Ends 712 61 :=
  back 712 61 57 15 (by decide) t769_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t710_233 : Ends 710 233 :=
  back 710 233 43 20 (by decide) t753_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t702_68 : Ends 702 68 :=
  back 702 68 10 61 (by decide) t712_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t702_5 : Ends 702 5 :=
  back 702 5 16 3 (by decide) t718_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t700_347 : Ends 700 347 :=
  back 700 347 165 116 (by decide) t865_116
private theorem t694_0 : Ends 694 0 := halt 694
private theorem t692_0 : Ends 692 0 := halt 692
private theorem t689_0 : Ends 689 0 := halt 689

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t688_6 : Ends 688 6 :=
  back 688 6 12 347 (by decide) t700_347
private theorem t684_0 : Ends 684 0 := halt 684
private theorem t683_0 : Ends 683 0 := halt 683
private theorem t682_0 : Ends 682 0 := halt 682

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t681_166 : Ends 681 166 :=
  back 681 166 326 332 (by decide) t1007_332
private theorem t681_0 : Ends 681 0 := halt 681
private theorem t680_0 : Ends 680 0 := halt 680

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t679_26 : Ends 679 26 :=
  back 679 26 1 0 (by decide) t680_0
private theorem t679_0 : Ends 679 0 := halt 679

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t678_165 : Ends 678 165 :=
  back 678 165 24 68 (by decide) t702_68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t675_11 : Ends 675 11 :=
  back 675 11 6 0 (by decide) t681_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t672_38 : Ends 672 38 :=
  back 672 38 7 26 (by decide) t679_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t671_10 : Ends 671 10 :=
  back 671 10 4 11 (by decide) t675_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t667_75 : Ends 667 75 :=
  back 667 75 8 11 (by decide) t675_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t666_18 : Ends 666 18 :=
  back 666 18 352 18 (by decide) t1018_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t665_3 : Ends 665 3 :=
  back 665 3 58 139 (by decide) t723_139

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t663_217 : Ends 663 217 :=
  back 663 217 52 137 (by decide) t715_137

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t660_216 : Ends 660 216 :=
  back 660 216 42 5 (by decide) t702_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t659_3 : Ends 659 3 :=
  back 659 3 1 216 (by decide) t660_216

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t658_64 : Ends 658 64 :=
  back 658 64 5 217 (by decide) t663_217

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t651_3 : Ends 651 3 :=
  back 651 3 51 5 (by decide) t702_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t649_322 : Ends 649 322 :=
  back 649 322 215 0 (by decide) t864_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t645_32 : Ends 645 32 :=
  back 645 32 78 139 (by decide) t723_139

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t644_319 : Ends 644 319 :=
  back 644 319 95 19 (by decide) t739_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t643_156 : Ends 643 156 :=
  back 643 156 24 75 (by decide) t667_75

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t642_47 : Ends 642 47 :=
  back 642 47 97 19 (by decide) t739_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t640_317 : Ends 640 317 :=
  back 640 317 113 50 (by decide) t753_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t638_61 : Ends 638 61 :=
  back 638 61 5 156 (by decide) t643_156

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t636_154 : Ends 636 154 :=
  back 636 154 22 64 (by decide) t658_64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t633_11 : Ends 633 11 :=
  back 633 11 11 319 (by decide) t644_319
private theorem t632_0 : Ends 632 0 := halt 632
private theorem t631_0 : Ends 631 0 := halt 631
private theorem t630_0 : Ends 630 0 := halt 630

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t628_98 : Ends 628 98 :=
  back 628 98 10 61 (by decide) t638_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t625_70 : Ends 625 70 :=
  back 625 70 5 0 (by decide) t630_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t622_69 : Ends 622 69 :=
  back 622 69 6 98 (by decide) t628_98

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t617_118 : Ends 617 118 :=
  back 617 118 8 70 (by decide) t625_70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t617_8 : Ends 617 8 :=
  back 617 8 336 24 (by decide) t953_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t615_22 : Ends 615 22 :=
  back 615 22 2 118 (by decide) t617_118

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t614_117 : Ends 614 117 :=
  back 614 117 8 69 (by decide) t622_69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t614_39 : Ends 614 39 :=
  back 614 39 403 335 (by decide) t1017_335

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t613_25 : Ends 613 25 :=
  back 613 25 1093 29 (by decide) t1706_29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t611_38 : Ends 611 38 :=
  back 611 38 3 117 (by decide) t614_117

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t604_115 : Ends 604 115 :=
  back 604 115 27 0 (by decide) t631_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t604_15 : Ends 604 15 :=
  back 604 15 2137 0 (by decide) t2741_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t601_197 : Ends 601 197 :=
  back 601 197 27 98 (by decide) t628_98

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t601_78 : Ends 601 78 :=
  back 601 78 13 39 (by decide) t614_39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t599_145 : Ends 599 145 :=
  back 599 145 418 335 (by decide) t1017_335

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t599_78 : Ends 599 78 :=
  back 599 78 14 25 (by decide) t613_25
private theorem t599_0 : Ends 599 0 := halt 599
private theorem t593_0 : Ends 593 0 := halt 593

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t592_77 : Ends 592 77 :=
  back 592 77 7 78 (by decide) t599_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t590_32 : Ends 590 32 :=
  back 590 32 11 78 (by decide) t601_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t590_17 : Ends 590 17 :=
  back 590 17 9 0 (by decide) t599_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t586_32 : Ends 586 32 :=
  back 586 32 504 6 (by decide) t1090_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t585_31 : Ends 585 31 :=
  back 585 31 26 38 (by decide) t611_38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t584_289 : Ends 584 289 :=
  back 584 289 498 57 (by decide) t1082_57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t584_31 : Ends 584 31 :=
  back 584 31 2 32 (by decide) t586_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t581_288 : Ends 581 288 :=
  back 581 288 84 3 (by decide) t665_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t579_31 : Ends 579 31 :=
  back 579 31 6 31 (by decide) t585_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t574_31 : Ends 574 31 :=
  back 574 31 10 31 (by decide) t584_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t573_11 : Ends 573 11 :=
  back 573 11 11 31 (by decide) t584_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t572_11 : Ends 572 11 :=
  back 572 11 7 31 (by decide) t579_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t571_187 : Ends 571 187 :=
  back 571 187 28 78 (by decide) t599_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t569_186 : Ends 569 186 :=
  back 569 186 42 38 (by decide) t611_38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t564_46 : Ends 564 46 :=
  back 564 46 8 11 (by decide) t572_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t561_22 : Ends 561 22 :=
  back 561 22 390 10 (by decide) t951_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t560_22 : Ends 560 22 :=
  back 560 22 57 8 (by decide) t617_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t558_45 : Ends 558 45 :=
  back 558 45 41 145 (by decide) t599_145

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t556_106 : Ends 556 106 :=
  back 556 106 13 186 (by decide) t569_186

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t555_105 : Ends 555 105 :=
  back 555 105 9 46 (by decide) t564_46
private theorem t551_0 : Ends 551 0 := halt 551

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t548_7 : Ends 548 7 :=
  back 548 7 8 106 (by decide) t556_106

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t547_71 : Ends 547 71 :=
  back 547 71 57 15 (by decide) t604_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t545_132 : Ends 545 132 :=
  back 545 132 19 46 (by decide) t564_46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t545_15 : Ends 545 15 :=
  back 545 15 16 22 (by decide) t561_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t544_24 : Ends 544 24 :=
  back 544 24 128 38 (by decide) t672_38
private theorem t542_0 : Ends 542 0 := halt 542

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t540_83 : Ends 540 83 :=
  back 540 83 8 7 (by decide) t548_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t536_265 : Ends 536 265 :=
  back 536 265 840 339 (by decide) t1376_339
private theorem t536_0 : Ends 536 0 := halt 536

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t535_2 : Ends 535 2 :=
  back 535 2 1 265 (by decide) t536_265
private theorem t532_0 : Ends 532 0 := halt 532
private theorem t531_0 : Ends 531 0 := halt 531

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t526_100 : Ends 526 100 :=
  back 526 100 21 71 (by decide) t547_71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t526_8 : Ends 526 8 :=
  back 526 8 5 0 (by decide) t531_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t526_4 : Ends 526 4 :=
  back 526 4 48 31 (by decide) t574_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t522_42 : Ends 522 42 :=
  back 522 42 4 8 (by decide) t526_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t520_41 : Ends 520 41 :=
  back 520 41 6 8 (by decide) t526_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t520_19 : Ends 520 19 :=
  back 520 19 6 4 (by decide) t526_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t517_41 : Ends 517 41 :=
  back 517 41 38 105 (by decide) t555_105

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t516_10 : Ends 516 10 :=
  back 516 10 1 41 (by decide) t517_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t513_167 : Ends 513 167 :=
  back 513 167 32 15 (by decide) t545_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t512_3 : Ends 512 3 :=
  back 512 3 1 167 (by decide) t513_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t511_167 : Ends 511 167 :=
  back 511 167 31 0 (by decide) t542_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t511_3 : Ends 511 3 :=
  back 511 3 33 24 (by decide) t544_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t510_3 : Ends 510 3 :=
  back 510 3 1 167 (by decide) t511_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t505_250 : Ends 505 250 :=
  back 505 250 949 359 (by decide) t1454_359

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t505_95 : Ends 505 95 :=
  back 505 95 11 10 (by decide) t516_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t504_95 : Ends 504 95 :=
  back 504 95 41 15 (by decide) t545_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t503_5 : Ends 503 5 :=
  back 503 5 1 95 (by decide) t504_95

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t501_248 : Ends 501 248 :=
  back 501 248 180 166 (by decide) t681_166

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t501_5 : Ends 501 5 :=
  back 501 5 25 100 (by decide) t526_100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t500_247 : Ends 500 247 :=
  back 500 247 56 106 (by decide) t556_106

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t499_120 : Ends 499 120 :=
  back 499 120 6 95 (by decide) t505_95

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t495_76 : Ends 495 76 :=
  back 495 76 25 19 (by decide) t520_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t493_244 : Ends 493 244 :=
  back 493 244 80 11 (by decide) t573_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t493_33 : Ends 493 33 :=
  back 493 33 8 5 (by decide) t501_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t487_117 : Ends 487 117 :=
  back 487 117 16 5 (by decide) t503_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t483_4 : Ends 483 4 :=
  back 483 4 18 248 (by decide) t501_248

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t482_116 : Ends 482 116 :=
  back 482 116 17 120 (by decide) t499_120

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t481_157 : Ends 481 157 :=
  back 481 157 29 3 (by decide) t510_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t480_156 : Ends 480 156 :=
  back 480 156 40 19 (by decide) t520_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t476_16 : Ends 476 16 :=
  back 476 16 4 156 (by decide) t480_156

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t473_89 : Ends 473 89 :=
  back 473 89 10 4 (by decide) t483_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t472_50 : Ends 472 50 :=
  back 472 50 4 16 (by decide) t476_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t471_469 : Ends 471 469 :=
  back 471 469 258 11 (by decide) t729_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t470_468 : Ends 470 468 :=
  back 470 468 645 274 (by decide) t1115_274

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t470_50 : Ends 470 50 :=
  back 470 50 230 347 (by decide) t700_347

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t466_464 : Ends 466 464 :=
  back 466 464 700 0 (by decide) t1166_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t466_36 : Ends 466 36 :=
  back 466 36 45 3 (by decide) t511_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t466_16 : Ends 466 16 :=
  back 466 16 4 468 (by decide) t470_468

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t461_228 : Ends 461 228 :=
  back 461 228 79 83 (by decide) t540_83

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t459_15 : Ends 459 15 :=
  back 459 15 7 16 (by decide) t466_16
private theorem t459_0 : Ends 459 0 := halt 459

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t458_30 : Ends 458 30 :=
  back 458 30 1 15 (by decide) t459_15
private theorem t458_0 : Ends 458 0 := halt 458

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t457_15 : Ends 457 15 :=
  back 457 15 2 15 (by decide) t459_15
private theorem t457_0 : Ends 457 0 := halt 457

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t456_15 : Ends 456 15 :=
  back 456 15 1 15 (by decide) t457_15
private theorem t456_0 : Ends 456 0 := halt 456

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t455_15 : Ends 455 15 :=
  back 455 15 1 15 (by decide) t456_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t454_15 : Ends 454 15 :=
  back 454 15 1 15 (by decide) t455_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t454_7 : Ends 454 7 :=
  back 454 7 4 30 (by decide) t458_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t453_25 : Ends 453 25 :=
  back 453 25 1 7 (by decide) t454_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t451_7 : Ends 451 7 :=
  back 451 7 5 15 (by decide) t456_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t449_68 : Ends 449 68 :=
  back 449 68 8 15 (by decide) t457_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t445_220 : Ends 445 220 :=
  back 445 220 361 34 (by decide) t806_34
private theorem t445_0 : Ends 445 0 := halt 445

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t443_34 : Ends 443 34 :=
  back 443 34 2 0 (by decide) t445_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t442_106 : Ends 442 106 :=
  back 442 106 15 0 (by decide) t457_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t440_438 : Ends 440 438 :=
  back 440 438 1202 67 (by decide) t1642_67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t439_437 : Ends 439 437 :=
  back 439 437 204 156 (by decide) t643_156

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t438_436 : Ends 438 436 :=
  back 438 436 146 289 (by decide) t584_289

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t437_435 : Ends 437 435 :=
  back 437 435 221 64 (by decide) t658_64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t437_33 : Ends 437 33 :=
  back 437 33 3 438 (by decide) t440_438

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t436_434 : Ends 436 434 :=
  back 436 434 145 288 (by decide) t581_288

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t434_141 : Ends 434 141 :=
  back 434 141 27 228 (by decide) t461_228

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t424_138 : Ends 424 138 :=
  back 424 138 27 7 (by decide) t451_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t424_19 : Ends 424 19 :=
  back 424 19 27 7 (by decide) t451_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t423_79 : Ends 423 79 :=
  back 423 79 43 36 (by decide) t466_36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t422_420 : Ends 422 420 :=
  back 422 420 218 317 (by decide) t640_317

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t422_79 : Ends 422 79 :=
  back 422 79 36 0 (by decide) t458_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t421_137 : Ends 421 137 :=
  back 421 137 34 15 (by decide) t455_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t419_100 : Ends 419 100 :=
  back 419 100 15 141 (by decide) t434_141

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t419_78 : Ends 419 78 :=
  back 419 78 20 437 (by decide) t439_437

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t413_204 : Ends 413 204 :=
  back 413 204 57 50 (by decide) t470_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t409_202 : Ends 409 202 :=
  back 409 202 57 464 (by decide) t466_464

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t407_42 : Ends 407 42 :=
  back 407 42 74 157 (by decide) t481_157

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t407_15 : Ends 407 15 :=
  back 407 15 47 15 (by decide) t454_15
private theorem t407_0 : Ends 407 0 := halt 407

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t401_14 : Ends 401 14 :=
  back 401 14 6 15 (by decide) t407_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t399_397 : Ends 399 397 :=
  back 399 397 283 0 (by decide) t682_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t399_14 : Ends 399 14 :=
  back 399 14 2 14 (by decide) t401_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t398_396 : Ends 398 396 :=
  back 398 396 206 115 (by decide) t604_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t395_41 : Ends 395 41 :=
  back 395 41 4 397 (by decide) t399_397

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t394_8 : Ends 394 8 :=
  back 394 8 1 41 (by decide) t395_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t393_391 : Ends 393 391 :=
  back 393 391 537 94 (by decide) t930_94

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t393_8 : Ends 393 8 :=
  back 393 8 5 396 (by decide) t398_396

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t391_389 : Ends 391 389 :=
  back 391 389 280 10 (by decide) t671_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t390_388 : Ends 390 388 :=
  back 390 388 200 17 (by decide) t590_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t389_387 : Ends 389 387 :=
  back 389 387 816 165 (by decide) t1205_165

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t388_28 : Ends 388 28 :=
  back 388 28 5 8 (by decide) t393_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t387_125 : Ends 387 125 :=
  back 387 125 20 42 (by decide) t407_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t382_28 : Ends 382 28 :=
  back 382 28 6 28 (by decide) t388_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t378_90 : Ends 378 90 :=
  back 378 90 21 14 (by decide) t399_14
private theorem t378_0 : Ends 378 0 := halt 378
private theorem t376_0 : Ends 376 0 := halt 376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t375_32 : Ends 375 32 :=
  back 375 32 3 90 (by decide) t378_90

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t374_32 : Ends 374 32 :=
  back 374 32 14 28 (by decide) t388_28
private theorem t374_0 : Ends 374 0 := halt 374

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t373_32 : Ends 373 32 :=
  back 373 32 18 389 (by decide) t391_389

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t372_183 : Ends 372 183 :=
  back 372 183 52 19 (by decide) t424_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t370_22 : Ends 370 22 :=
  back 370 22 52 79 (by decide) t422_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t369_182 : Ends 369 182 :=
  back 369 182 55 19 (by decide) t424_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t368_181 : Ends 368 181 :=
  back 368 181 51 78 (by decide) t419_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t363_86 : Ends 363 86 :=
  back 363 86 10 32 (by decide) t373_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t361_86 : Ends 361 86 :=
  back 361 86 28 387 (by decide) t389_387

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t361_21 : Ends 361 21 :=
  back 361 21 2 86 (by decide) t363_86

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t360_358 : Ends 360 358 :=
  back 360 358 184 24 (by decide) t544_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t359_85 : Ends 359 85 :=
  back 359 85 13 183 (by decide) t372_183

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t357_115 : Ends 357 115 :=
  back 357 115 50 0 (by decide) t407_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t357_66 : Ends 357 66 :=
  back 357 66 16 32 (by decide) t373_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t355_353 : Ends 355 353 :=
  back 355 353 171 100 (by decide) t526_100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t353_25 : Ends 353 25 :=
  back 353 25 4 66 (by decide) t357_66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t349_347 : Ends 349 347 :=
  back 349 347 196 132 (by decide) t545_132

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t347_345 : Ends 347 345 :=
  back 347 345 185 0 (by decide) t532_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t347_112 : Ends 347 112 :=
  back 347 112 22 182 (by decide) t369_182

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t346_344 : Ends 346 344 :=
  back 346 344 115 228 (by decide) t461_228

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t342_28 : Ends 342 28 :=
  back 342 28 17 85 (by decide) t359_85

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t341_28 : Ends 341 28 :=
  back 341 28 33 32 (by decide) t374_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t339_23 : Ends 339 23 :=
  back 339 23 2 28 (by decide) t341_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t339_7 : Ends 339 7 :=
  back 339 7 8 345 (by decide) t347_345

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t337_166 : Ends 337 166 :=
  back 337 166 57 8 (by decide) t394_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t336_49 : Ends 336 49 :=
  back 336 49 13 347 (by decide) t349_347

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t336_40 : Ends 336 40 :=
  back 336 40 3 7 (by decide) t339_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t331_49 : Ends 331 49 :=
  back 331 49 8 23 (by decide) t339_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t330_6 : Ends 330 6 :=
  back 330 6 1 49 (by decide) t331_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t329_48 : Ends 329 48 :=
  back 329 48 53 28 (by decide) t382_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t329_33 : Ends 329 33 :=
  back 329 33 80 202 (by decide) t409_202

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t328_6 : Ends 328 6 :=
  back 328 6 1 48 (by decide) t329_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t325_323 : Ends 325 323 :=
  back 325 323 168 33 (by decide) t493_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t324_322 : Ends 324 322 :=
  back 324 322 236 22 (by decide) t560_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t322_320 : Ends 322 320 :=
  back 322 320 188 3 (by decide) t510_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t321_319 : Ends 321 319 :=
  back 321 319 174 76 (by decide) t495_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t320_318 : Ends 320 318 :=
  back 320 318 167 117 (by decide) t487_117

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t320_103 : Ends 320 103 :=
  back 320 103 16 40 (by decide) t336_40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t319_317 : Ends 319 317 :=
  back 319 317 154 89 (by decide) t473_89

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t315_3 : Ends 315 3 :=
  back 315 3 21 49 (by decide) t336_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t313_311 : Ends 313 311 :=
  back 313 311 157 50 (by decide) t470_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t307_56 : Ends 307 56 :=
  back 307 56 21 6 (by decide) t328_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t305_5 : Ends 305 5 :=
  back 305 5 41 344 (by decide) t346_344

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t304_55 : Ends 304 55 :=
  back 304 55 16 318 (by decide) t320_318

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t301_148 : Ends 301 148 :=
  back 301 148 52 25 (by decide) t353_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t300_147 : Ends 300 147 :=
  back 300 147 36 49 (by decide) t336_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t299_70 : Ends 299 70 :=
  back 299 70 31 6 (by decide) t330_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t293_144 : Ends 293 144 :=
  back 293 144 44 166 (by decide) t337_166

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t293_69 : Ends 293 69 :=
  back 293 69 11 55 (by decide) t304_55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t290_288 : Ends 290 288 :=
  back 290 288 164 7 (by decide) t454_7
private theorem t290_0 : Ends 290 0 := halt 290

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t289_287 : Ends 289 287 :=
  back 289 287 154 34 (by decide) t443_34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t287_285 : Ends 287 285 :=
  back 287 285 206 244 (by decide) t493_244

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t285_283 : Ends 285 283 :=
  back 285 283 151 434 (by decide) t436_434

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t284_282 : Ends 284 282 :=
  back 284 282 169 25 (by decide) t453_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t284_91 : Ends 284 91 :=
  back 284 91 57 28 (by decide) t341_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t282_280 : Ends 282 280 :=
  back 282 280 156 436 (by decide) t438_436

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t279_277 : Ends 279 277 :=
  back 279 277 93 183 (by decide) t372_183

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t279_50 : Ends 279 50 :=
  back 279 50 10 287 (by decide) t289_287

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t278_1 : Ends 278 1 :=
  back 278 1 1 277 (by decide) t279_277

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t277_89 : Ends 277 89 :=
  back 277 89 59 40 (by decide) t336_40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t277_11 : Ends 277 11 :=
  back 277 11 13 288 (by decide) t290_288

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t275_273 : Ends 275 273 :=
  back 275 273 146 137 (by decide) t421_137

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t274_272 : Ends 274 272 :=
  back 274 272 145 100 (by decide) t419_100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t273_134 : Ends 273 134 :=
  back 273 134 31 55 (by decide) t304_55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t273_17 : Ends 273 17 :=
  back 273 17 2 273 (by decide) t275_273

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t271_49 : Ends 271 49 :=
  back 271 49 6 11 (by decide) t277_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t270_48 : Ends 270 48 :=
  back 270 48 8 1 (by decide) t278_1
private theorem t269_0 : Ends 269 0 := halt 269
private theorem t268_0 : Ends 268 0 := halt 268

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t267_31 : Ends 267 31 :=
  back 267 31 6 134 (by decide) t273_134

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t265_20 : Ends 265 20 :=
  back 265 20 2 31 (by decide) t267_31
private theorem t265_0 : Ends 265 0 := halt 265
private theorem t262_0 : Ends 262 0 := halt 262

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t258_60 : Ends 258 60 :=
  back 258 60 7 20 (by decide) t265_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t254_252 : Ends 254 252 :=
  back 254 252 139 8 (by decide) t393_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t252_250 : Ends 252 250 :=
  back 252 250 130 28 (by decide) t382_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t248_11 : Ends 248 11 :=
  back 248 11 20 0 (by decide) t268_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t246_11 : Ends 246 11 :=
  back 246 11 2 11 (by decide) t248_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t243_77 : Ends 243 77 :=
  back 243 77 15 60 (by decide) t258_60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t242_240 : Ends 242 240 :=
  back 242 240 133 32 (by decide) t375_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t242_3 : Ends 242 3 :=
  back 242 3 1 77 (by decide) t243_77

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t240_76 : Ends 240 76 :=
  back 240 76 31 49 (by decide) t271_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t238_17 : Ends 238 17 :=
  back 238 17 2 76 (by decide) t240_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t237_116 : Ends 237 116 :=
  back 237 116 33 48 (by decide) t270_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t236_115 : Ends 236 115 :=
  back 236 115 43 50 (by decide) t279_50
private theorem t235_0 : Ends 235 0 := halt 235

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t233_114 : Ends 233 114 :=
  back 233 114 32 0 (by decide) t265_0
private theorem t233_0 : Ends 233 0 := halt 233
private theorem t232_0 : Ends 232 0 := halt 232

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t231_16 : Ends 231 16 :=
  back 231 16 2 114 (by decide) t233_114
private theorem t230_0 : Ends 230 0 := halt 230

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t229_112 : Ends 229 112 :=
  back 229 112 38 31 (by decide) t267_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t228_111 : Ends 228 111 :=
  back 228 111 45 17 (by decide) t273_17
private theorem t228_0 : Ends 228 0 := halt 228

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t226_9 : Ends 226 9 :=
  back 226 9 3 112 (by decide) t229_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t224_222 : Ends 224 222 :=
  back 224 222 96 103 (by decide) t320_103

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t223_221 : Ends 223 221 :=
  back 223 221 116 23 (by decide) t339_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t222_220 : Ends 222 220 :=
  back 222 220 109 49 (by decide) t331_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t219_217 : Ends 219 217 :=
  back 219 217 110 33 (by decide) t329_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t218_216 : Ends 218 216 :=
  back 218 216 112 6 (by decide) t330_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t218_30 : Ends 218 30 :=
  back 218 30 4 220 (by decide) t222_220

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t214_11 : Ends 214 11 :=
  back 214 11 4 30 (by decide) t218_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t211_11 : Ends 211 11 :=
  back 211 11 7 216 (by decide) t218_216

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t209_102 : Ends 209 102 :=
  back 209 102 29 17 (by decide) t238_17
private theorem t209_0 : Ends 209 0 := halt 209

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t208_101 : Ends 208 101 :=
  back 208 101 29 116 (by decide) t237_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t208_10 : Ends 208 10 :=
  back 208 10 3 11 (by decide) t211_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t205_47 : Ends 205 47 :=
  back 205 47 6 11 (by decide) t211_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t204_99 : Ends 204 99 :=
  back 204 99 38 240 (by decide) t242_240

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t199_45 : Ends 199 45 :=
  back 199 45 9 101 (by decide) t208_101

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t199_4 : Ends 199 4 :=
  back 199 4 10 102 (by decide) t209_102

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t198_45 : Ends 198 45 :=
  back 198 45 38 115 (by decide) t236_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t198_12 : Ends 198 12 :=
  back 198 12 1 4 (by decide) t199_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t198_4 : Ends 198 4 :=
  back 198 4 1 45 (by decide) t199_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t196_194 : Ends 196 194 :=
  back 196 194 103 70 (by decide) t299_70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t195_26 : Ends 195 26 :=
  back 195 26 3 12 (by decide) t198_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t194_26 : Ends 194 26 :=
  back 194 26 4 4 (by decide) t198_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t190_8 : Ends 190 8 :=
  back 190 8 8 45 (by decide) t198_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t187_59 : Ends 187 59 :=
  back 187 59 11 4 (by decide) t198_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t185_183 : Ends 185 183 :=
  back 185 183 99 282 (by decide) t284_282

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t184_182 : Ends 184 182 :=
  back 184 182 98 280 (by decide) t282_280

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t183_1 : Ends 183 1 :=
  back 183 1 1 182 (by decide) t184_182

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t181_88 : Ends 181 88 :=
  back 181 88 18 45 (by decide) t199_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t181_18 : Ends 181 18 :=
  back 181 18 4 183 (by decide) t185_183

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t181_8 : Ends 181 8 :=
  back 181 8 2 1 (by decide) t183_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t180_87 : Ends 180 87 :=
  back 180 87 43 221 (by decide) t223_221

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t180_18 : Ends 180 18 :=
  back 180 18 1 8 (by decide) t181_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t179_2 : Ends 179 2 :=
  back 179 2 1 87 (by decide) t180_87
private theorem t178_0 : Ends 178 0 := halt 178
private theorem t177_0 : Ends 177 0 := halt 177
private theorem t176_0 : Ends 176 0 := halt 176
private theorem t171_0 : Ends 171 0 := halt 171

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t169_167 : Ends 169 167 :=
  back 169 167 96 20 (by decide) t265_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t167_52 : Ends 167 52 :=
  back 167 52 10 0 (by decide) t177_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t167_37 : Ends 167 37 :=
  back 167 37 12 2 (by decide) t179_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t166_164 : Ends 166 164 :=
  back 166 164 86 250 (by decide) t252_250

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t164_162 : Ends 164 162 :=
  back 164 162 84 11 (by decide) t248_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t162_160 : Ends 162 160 :=
  back 162 160 109 49 (by decide) t271_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t161_159 : Ends 161 159 :=
  back 161 159 85 11 (by decide) t246_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t160_26 : Ends 160 26 :=
  back 160 26 4 162 (by decide) t164_162

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t158_11 : Ends 158 11 :=
  back 158 11 23 18 (by decide) t181_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t155_3 : Ends 155 3 :=
  back 155 3 11 164 (by decide) t166_164

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t149_72 : Ends 149 72 :=
  back 149 72 45 26 (by decide) t194_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t148_71 : Ends 148 71 :=
  back 148 71 21 167 (by decide) t169_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t146_7 : Ends 146 7 :=
  back 146 7 3 72 (by decide) t149_72

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t143_141 : Ends 143 141 :=
  back 143 141 131 272 (by decide) t274_272

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t143_9 : Ends 143 9 :=
  back 143 9 12 3 (by decide) t155_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t138_22 : Ends 138 22 :=
  back 138 22 10 71 (by decide) t148_71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t137_135 : Ends 137 135 :=
  back 137 135 72 0 (by decide) t209_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t135_12 : Ends 135 12 :=
  back 135 12 2 135 (by decide) t137_135

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t134_132 : Ends 134 132 :=
  back 134 132 70 99 (by decide) t204_99

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t134_41 : Ends 134 41 :=
  back 134 41 9 141 (by decide) t143_141

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t132_21 : Ends 132 21 :=
  back 132 21 3 12 (by decide) t135_12
private theorem t131_0 : Ends 131 0 := halt 131
private theorem t130_0 : Ends 130 0 := halt 130

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t129_62 : Ends 129 62 :=
  back 129 62 17 7 (by decide) t146_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t129_11 : Ends 129 11 :=
  back 129 11 1 0 (by decide) t130_0
private theorem t129_0 : Ends 129 0 := halt 129

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t128_61 : Ends 128 61 :=
  back 128 61 39 37 (by decide) t167_37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t120_36 : Ends 120 36 :=
  back 120 36 8 61 (by decide) t128_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t119_117 : Ends 119 117 :=
  back 119 117 62 88 (by decide) t181_88

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t117_18 : Ends 117 18 :=
  back 117 18 3 36 (by decide) t120_36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t114_112 : Ends 114 112 :=
  back 114 112 53 37 (by decide) t167_37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t113_111 : Ends 113 111 :=
  back 113 111 58 0 (by decide) t171_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t110_16 : Ends 110 16 :=
  back 110 16 3 111 (by decide) t113_111
private theorem t110_0 : Ends 110 0 := halt 110

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t108_16 : Ends 108 16 :=
  back 108 16 2 0 (by decide) t110_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t108_8 : Ends 108 8 :=
  back 108 8 2 16 (by decide) t110_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t105_50 : Ends 105 50 :=
  back 105 50 12 18 (by decide) t117_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t105_7 : Ends 105 7 :=
  back 105 7 3 16 (by decide) t108_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t104_49 : Ends 104 49 :=
  back 104 49 15 117 (by decide) t119_117
private theorem t103_0 : Ends 103 0 := halt 103
private theorem t102_0 : Ends 102 0 := halt 102
private theorem t101_0 : Ends 101 0 := halt 101

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t100_10 : Ends 100 10 :=
  back 100 10 1 0 (by decide) t101_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t97_14 : Ends 97 14 :=
  back 97 14 7 49 (by decide) t104_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t96_94 : Ends 96 94 :=
  back 96 94 32 61 (by decide) t128_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t95_93 : Ends 95 93 :=
  back 95 93 48 9 (by decide) t143_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t93_27 : Ends 93 27 :=
  back 93 27 9 0 (by decide) t102_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t92_13 : Ends 92 13 :=
  back 92 13 4 94 (by decide) t96_94

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t91_13 : Ends 91 13 :=
  back 91 13 4 93 (by decide) t95_93

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t90_26 : Ends 90 26 :=
  back 90 26 13 0 (by decide) t103_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t88_17 : Ends 88 17 :=
  back 88 17 3 13 (by decide) t91_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t88_12 : Ends 88 12 :=
  back 88 12 4 13 (by decide) t92_13
private theorem t83_0 : Ends 83 0 := halt 83

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t81_79 : Ends 81 79 :=
  back 81 79 48 11 (by decide) t129_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t80_78 : Ends 80 78 :=
  back 80 78 66 7 (by decide) t146_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t79_77 : Ends 79 77 :=
  back 79 77 26 50 (by decide) t105_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t78_76 : Ends 78 76 :=
  back 78 76 26 49 (by decide) t104_49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t77_75 : Ends 77 75 :=
  back 77 75 40 18 (by decide) t117_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t75_73 : Ends 75 73 :=
  back 75 73 39 112 (by decide) t114_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t75_6 : Ends 75 6 :=
  back 75 6 13 12 (by decide) t88_12
private theorem t72_0 : Ends 72 0 := halt 72

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t69_32 : Ends 69 32 :=
  back 69 32 10 77 (by decide) t79_77
private theorem t69_0 : Ends 69 0 := halt 69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t68_31 : Ends 68 31 :=
  back 68 31 10 76 (by decide) t78_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t64_18 : Ends 64 18 :=
  back 64 18 5 0 (by decide) t69_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t63_61 : Ends 63 61 :=
  back 63 61 27 26 (by decide) t90_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t63_17 : Ends 63 17 :=
  back 63 17 17 78 (by decide) t80_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t61_59 : Ends 61 59 :=
  back 61 59 32 27 (by decide) t93_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t61_17 : Ends 61 17 :=
  back 61 17 7 31 (by decide) t68_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t60_58 : Ends 60 58 :=
  back 60 58 28 17 (by decide) t88_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t59_16 : Ends 59 16 :=
  back 59 16 4 17 (by decide) t63_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t57_3 : Ends 57 3 :=
  back 57 3 12 32 (by decide) t69_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t52_23 : Ends 52 23 :=
  back 52 23 9 17 (by decide) t61_17
private theorem t51_0 : Ends 51 0 := halt 51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t49_47 : Ends 49 47 :=
  back 49 47 26 6 (by decide) t75_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t48_46 : Ends 48 46 :=
  back 48 46 27 73 (by decide) t75_73

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t47_45 : Ends 47 45 :=
  back 47 45 30 75 (by decide) t77_75

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t46_44 : Ends 46 44 :=
  back 46 44 26 0 (by decide) t72_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t45_43 : Ends 45 43 :=
  back 45 43 19 18 (by decide) t64_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t44_11 : Ends 44 11 :=
  back 44 11 3 45 (by decide) t47_45
private theorem t42_0 : Ends 42 0 := halt 42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t40_17 : Ends 40 17 :=
  back 40 17 6 44 (by decide) t46_44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t36_4 : Ends 36 4 :=
  back 36 4 9 43 (by decide) t45_43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t33_7 : Ends 33 7 :=
  back 33 7 3 4 (by decide) t36_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t32_30 : Ends 32 30 :=
  back 32 30 17 47 (by decide) t49_47
private theorem t30_0 : Ends 30 0 := halt 30
private theorem t29_0 : Ends 29 0 := halt 29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t28_11 : Ends 28 11 :=
  back 28 11 4 30 (by decide) t32_30
private theorem t28_0 : Ends 28 0 := halt 28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t25_2 : Ends 25 2 :=
  back 25 2 4 0 (by decide) t29_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t24_22 : Ends 24 22 :=
  back 24 22 12 4 (by decide) t36_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t23_21 : Ends 23 21 :=
  back 23 21 10 7 (by decide) t33_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t20_3 : Ends 20 3 :=
  back 20 3 4 22 (by decide) t24_22
private theorem t19_0 : Ends 19 0 := halt 19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t17_15 : Ends 17 15 :=
  back 17 15 8 2 (by decide) t25_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t15_13 : Ends 15 13 :=
  back 15 13 8 21 (by decide) t23_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t14_12 : Ends 14 12 :=
  back 14 12 6 3 (by decide) t20_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t12_3 : Ends 12 3 :=
  back 12 3 2 12 (by decide) t14_12
private theorem t12_0 : Ends 12 0 := halt 12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t9_7 : Ends 9 7 :=
  back 9 7 3 3 (by decide) t12_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t8_6 : Ends 8 6 :=
  back 8 6 4 3 (by decide) t12_3
private theorem t5_0 : Ends 5 0 := halt 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t4_2 : Ends 4 2 :=
  back 4 2 1 0 (by decide) t5_0
private theorem t2_0 : Ends 2 0 := halt 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_500 : Ends 1 500 :=
  back 1 500 733 179 (by decide) t734_179

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_499 : Ends 1 499 :=
  back 1 499 754 50 (by decide) t755_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_498 : Ends 1 498 :=
  back 1 498 752 50 (by decide) t753_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_497 : Ends 1 497 :=
  back 1 497 754 50 (by decide) t755_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_496 : Ends 1 496 :=
  back 1 496 709 233 (by decide) t710_233

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_495 : Ends 1 495 :=
  back 1 495 754 0 (by decide) t755_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_494 : Ends 1 494 :=
  back 1 494 1204 165 (by decide) t1205_165

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_493 : Ends 1 493 :=
  back 1 493 751 0 (by decide) t752_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_492 : Ends 1 492 :=
  back 1 492 860 7 (by decide) t861_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_491 : Ends 1 491 :=
  back 1 491 753 0 (by decide) t754_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_490 : Ends 1 490 :=
  back 1 490 864 116 (by decide) t865_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_489 : Ends 1 489 :=
  back 1 489 752 20 (by decide) t753_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_488 : Ends 1 488 :=
  back 1 488 750 0 (by decide) t751_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_487 : Ends 1 487 :=
  back 1 487 1168 0 (by decide) t1169_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_486 : Ends 1 486 :=
  back 1 486 648 322 (by decide) t649_322

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_485 : Ends 1 485 :=
  back 1 485 729 83 (by decide) t730_83

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_484 : Ends 1 484 :=
  back 1 484 735 4 (by decide) t736_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_483 : Ends 1 483 :=
  back 1 483 758 17 (by decide) t759_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_482 : Ends 1 482 :=
  back 1 482 643 319 (by decide) t644_319

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_481 : Ends 1 481 :=
  back 1 481 714 137 (by decide) t715_137

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_480 : Ends 1 480 :=
  back 1 480 734 4 (by decide) t735_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_479 : Ends 1 479 :=
  back 1 479 639 317 (by decide) t640_317

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_478 : Ends 1 478 :=
  back 1 478 722 48 (by decide) t723_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_477 : Ends 1 477 :=
  back 1 477 795 42 (by decide) t796_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_476 : Ends 1 476 :=
  back 1 476 727 11 (by decide) t728_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_475 : Ends 1 475 :=
  back 1 475 1641 67 (by decide) t1642_67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_474 : Ends 1 474 :=
  back 1 474 732 55 (by decide) t733_55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_473 : Ends 1 473 :=
  back 1 473 715 42 (by decide) t716_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_472 : Ends 1 472 :=
  back 1 472 728 11 (by decide) t729_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_471 : Ends 1 471 :=
  back 1 471 715 42 (by decide) t716_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_470 : Ends 1 470 :=
  back 1 470 470 469 (by decide) t471_469

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_469 : Ends 1 469 :=
  back 1 469 469 468 (by decide) t470_468

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_468 : Ends 1 468 :=
  back 1 468 1162 0 (by decide) t1163_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_467 : Ends 1 467 :=
  back 1 467 905 0 (by decide) t906_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_466 : Ends 1 466 :=
  back 1 466 711 61 (by decide) t712_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_465 : Ends 1 465 :=
  back 1 465 465 464 (by decide) t466_464

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_464 : Ends 1 464 :=
  back 1 464 680 166 (by decide) t681_166

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_463 : Ends 1 463 :=
  back 1 463 662 217 (by decide) t663_217

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_462 : Ends 1 462 :=
  back 1 462 677 165 (by decide) t678_165

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_461 : Ends 1 461 :=
  back 1 461 659 216 (by decide) t660_216

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_460 : Ends 1 460 :=
  back 1 460 701 68 (by decide) t702_68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_459 : Ends 1 459 :=
  back 1 459 729 83 (by decide) t730_83

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_458 : Ends 1 458 :=
  back 1 458 1453 359 (by decide) t1454_359

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_457 : Ends 1 457 :=
  back 1 457 693 0 (by decide) t694_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_456 : Ends 1 456 :=
  back 1 456 691 0 (by decide) t692_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_455 : Ends 1 455 :=
  back 1 455 950 10 (by decide) t951_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_454 : Ends 1 454 :=
  back 1 454 688 0 (by decide) t689_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_453 : Ends 1 453 :=
  back 1 453 791 47 (by decide) t792_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_452 : Ends 1 452 :=
  back 1 452 795 42 (by decide) t796_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_451 : Ends 1 451 :=
  back 1 451 1081 57 (by decide) t1082_57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_450 : Ends 1 450 :=
  back 1 450 687 6 (by decide) t688_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_449 : Ends 1 449 :=
  back 1 449 683 0 (by decide) t684_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_448 : Ends 1 448 :=
  back 1 448 678 26 (by decide) t679_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_447 : Ends 1 447 :=
  back 1 447 687 6 (by decide) t688_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_446 : Ends 1 446 :=
  back 1 446 677 165 (by decide) t678_165

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_445 : Ends 1 445 :=
  back 1 445 678 0 (by decide) t679_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_444 : Ends 1 444 :=
  back 1 444 671 38 (by decide) t672_38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_443 : Ends 1 443 :=
  back 1 443 666 75 (by decide) t667_75

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_442 : Ends 1 442 :=
  back 1 442 670 10 (by decide) t671_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_441 : Ends 1 441 :=
  back 1 441 682 0 (by decide) t683_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_440 : Ends 1 440 :=
  back 1 440 1017 18 (by decide) t1018_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_439 : Ends 1 439 :=
  back 1 439 439 438 (by decide) t440_438

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_438 : Ends 1 438 :=
  back 1 438 438 437 (by decide) t439_437

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_437 : Ends 1 437 :=
  back 1 437 437 436 (by decide) t438_436

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_436 : Ends 1 436 :=
  back 1 436 436 435 (by decide) t437_435

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_435 : Ends 1 435 :=
  back 1 435 435 434 (by decide) t436_434

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_434 : Ends 1 434 :=
  back 1 434 658 3 (by decide) t659_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_433 : Ends 1 433 :=
  back 1 433 635 154 (by decide) t636_154

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_432 : Ends 1 432 :=
  back 1 432 658 3 (by decide) t659_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_431 : Ends 1 431 :=
  back 1 431 1701 29 (by decide) t1702_29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_430 : Ends 1 430 :=
  back 1 430 709 233 (by decide) t710_233

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_429 : Ends 1 429 :=
  back 1 429 650 3 (by decide) t651_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_428 : Ends 1 428 :=
  back 1 428 665 18 (by decide) t666_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_427 : Ends 1 427 :=
  back 1 427 650 3 (by decide) t651_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_426 : Ends 1 426 :=
  back 1 426 644 32 (by decide) t645_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_425 : Ends 1 425 :=
  back 1 425 664 3 (by decide) t665_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_424 : Ends 1 424 :=
  back 1 424 644 32 (by decide) t645_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_423 : Ends 1 423 :=
  back 1 423 637 61 (by decide) t638_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_422 : Ends 1 422 :=
  back 1 422 734 4 (by decide) t735_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_421 : Ends 1 421 :=
  back 1 421 421 420 (by decide) t422_420

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_420 : Ends 1 420 :=
  back 1 420 600 197 (by decide) t601_197

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_419 : Ends 1 419 :=
  back 1 419 1089 6 (by decide) t1090_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_418 : Ends 1 418 :=
  back 1 418 641 47 (by decide) t642_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_417 : Ends 1 417 :=
  back 1 417 648 322 (by decide) t649_322

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_416 : Ends 1 416 :=
  back 1 416 632 11 (by decide) t633_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_415 : Ends 1 415 :=
  back 1 415 616 118 (by decide) t617_118

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_414 : Ends 1 414 :=
  back 1 414 632 11 (by decide) t633_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_413 : Ends 1 413 :=
  back 1 413 613 117 (by decide) t614_117

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_412 : Ends 1 412 :=
  back 1 412 800 0 (by decide) t801_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_411 : Ends 1 411 :=
  back 1 411 624 70 (by decide) t625_70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_410 : Ends 1 410 :=
  back 1 410 722 48 (by decide) t723_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_409 : Ends 1 409 :=
  back 1 409 621 69 (by decide) t622_69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_408 : Ends 1 408 :=
  back 1 408 598 145 (by decide) t599_145

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_407 : Ends 1 407 :=
  back 1 407 631 0 (by decide) t632_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_406 : Ends 1 406 :=
  back 1 406 1006 332 (by decide) t1007_332

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_405 : Ends 1 405 :=
  back 1 405 614 22 (by decide) t615_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_404 : Ends 1 404 :=
  back 1 404 613 39 (by decide) t614_39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_403 : Ends 1 403 :=
  back 1 403 612 25 (by decide) t613_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_402 : Ends 1 402 :=
  back 1 402 614 22 (by decide) t615_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_401 : Ends 1 401 :=
  back 1 401 535 265 (by decide) t536_265

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_400 : Ends 1 400 :=
  back 1 400 600 78 (by decide) t601_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_399 : Ends 1 399 :=
  back 1 399 570 187 (by decide) t571_187

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_398 : Ends 1 398 :=
  back 1 398 398 397 (by decide) t399_397

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_397 : Ends 1 397 :=
  back 1 397 397 396 (by decide) t398_396

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_396 : Ends 1 396 :=
  back 1 396 635 154 (by decide) t636_154

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_395 : Ends 1 395 :=
  back 1 395 600 197 (by decide) t601_197

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_394 : Ends 1 394 :=
  back 1 394 591 77 (by decide) t592_77

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_393 : Ends 1 393 :=
  back 1 393 641 47 (by decide) t642_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_392 : Ends 1 392 :=
  back 1 392 392 391 (by decide) t393_391

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_391 : Ends 1 391 :=
  back 1 391 929 94 (by decide) t930_94

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_390 : Ends 1 390 :=
  back 1 390 390 389 (by decide) t391_389

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_389 : Ends 1 389 :=
  back 1 389 389 388 (by decide) t390_388

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_388 : Ends 1 388 :=
  back 1 388 388 387 (by decide) t389_387

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_387 : Ends 1 387 :=
  back 1 387 591 77 (by decide) t592_77

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_386 : Ends 1 386 :=
  back 1 386 665 18 (by decide) t666_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_385 : Ends 1 385 :=
  back 1 385 589 17 (by decide) t590_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_384 : Ends 1 384 :=
  back 1 384 583 289 (by decide) t584_289

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_383 : Ends 1 383 :=
  back 1 383 585 32 (by decide) t586_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_382 : Ends 1 382 :=
  back 1 382 580 288 (by decide) t581_288

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_381 : Ends 1 381 :=
  back 1 381 578 31 (by decide) t579_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_380 : Ends 1 380 :=
  back 1 380 589 32 (by decide) t590_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_379 : Ends 1 379 :=
  back 1 379 573 31 (by decide) t574_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_378 : Ends 1 378 :=
  back 1 378 504 250 (by decide) t505_250

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_377 : Ends 1 377 :=
  back 1 377 571 11 (by decide) t572_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_376 : Ends 1 376 :=
  back 1 376 603 15 (by decide) t604_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_375 : Ends 1 375 :=
  back 1 375 500 248 (by decide) t501_248

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_374 : Ends 1 374 :=
  back 1 374 499 247 (by decide) t500_247

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_373 : Ends 1 373 :=
  back 1 373 554 105 (by decide) t555_105

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_372 : Ends 1 372 :=
  back 1 372 584 31 (by decide) t585_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_371 : Ends 1 371 :=
  back 1 371 544 132 (by decide) t545_132

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_370 : Ends 1 370 :=
  back 1 370 560 22 (by decide) t561_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_369 : Ends 1 369 :=
  back 1 369 492 244 (by decide) t493_244

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_368 : Ends 1 368 :=
  back 1 368 559 22 (by decide) t560_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_367 : Ends 1 367 :=
  back 1 367 557 45 (by decide) t558_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_366 : Ends 1 366 :=
  back 1 366 589 32 (by decide) t590_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_365 : Ends 1 365 :=
  back 1 365 572 11 (by decide) t573_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_364 : Ends 1 364 :=
  back 1 364 546 71 (by decide) t547_71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_363 : Ends 1 363 :=
  back 1 363 550 0 (by decide) t551_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_362 : Ends 1 362 :=
  back 1 362 570 187 (by decide) t571_187

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_361 : Ends 1 361 :=
  back 1 361 547 7 (by decide) t548_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_360 : Ends 1 360 :=
  back 1 360 557 45 (by decide) t558_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_359 : Ends 1 359 :=
  back 1 359 359 358 (by decide) t360_358

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_358 : Ends 1 358 :=
  back 1 358 512 167 (by decide) t513_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_357 : Ends 1 357 :=
  back 1 357 510 167 (by decide) t511_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_356 : Ends 1 356 :=
  back 1 356 603 115 (by decide) t604_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_355 : Ends 1 355 :=
  back 1 355 539 83 (by decide) t540_83

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_354 : Ends 1 354 :=
  back 1 354 354 353 (by decide) t355_353

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_353 : Ends 1 353 :=
  back 1 353 535 0 (by decide) t536_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_352 : Ends 1 352 :=
  back 1 352 534 2 (by decide) t535_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_351 : Ends 1 351 :=
  back 1 351 1107 0 (by decide) t1108_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_350 : Ends 1 350 :=
  back 1 350 534 2 (by decide) t535_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_349 : Ends 1 349 :=
  back 1 349 568 186 (by decide) t569_186

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_348 : Ends 1 348 :=
  back 1 348 348 347 (by decide) t349_347

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_347 : Ends 1 347 :=
  back 1 347 616 8 (by decide) t617_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_346 : Ends 1 346 :=
  back 1 346 346 345 (by decide) t347_345

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_345 : Ends 1 345 :=
  back 1 345 345 344 (by decide) t346_344

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_344 : Ends 1 344 :=
  back 1 344 519 41 (by decide) t520_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_343 : Ends 1 343 :=
  back 1 343 521 42 (by decide) t522_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_342 : Ends 1 342 :=
  back 1 342 519 41 (by decide) t520_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_341 : Ends 1 341 :=
  back 1 341 795 9 (by decide) t796_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_340 : Ends 1 340 :=
  back 1 340 515 10 (by decide) t516_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_339 : Ends 1 339 :=
  back 1 339 503 95 (by decide) t504_95

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_338 : Ends 1 338 :=
  back 1 338 516 41 (by decide) t517_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_337 : Ends 1 337 :=
  back 1 337 511 3 (by decide) t512_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_336 : Ends 1 336 :=
  back 1 336 480 157 (by decide) t481_157

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_335 : Ends 1 335 :=
  back 1 335 479 156 (by decide) t480_156

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_334 : Ends 1 334 :=
  back 1 334 510 3 (by decide) t511_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_333 : Ends 1 333 :=
  back 1 333 444 220 (by decide) t445_220

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_332 : Ends 1 332 :=
  back 1 332 504 95 (by decide) t505_95

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_331 : Ends 1 331 :=
  back 1 331 502 5 (by decide) t503_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_330 : Ends 1 330 :=
  back 1 330 500 5 (by decide) t501_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_329 : Ends 1 329 :=
  back 1 329 504 250 (by decide) t505_250

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_328 : Ends 1 328 :=
  back 1 328 481 116 (by decide) t482_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_327 : Ends 1 327 :=
  back 1 327 805 34 (by decide) t806_34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_326 : Ends 1 326 :=
  back 1 326 492 33 (by decide) t493_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_325 : Ends 1 325 :=
  back 1 325 770 15 (by decide) t771_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_324 : Ends 1 324 :=
  back 1 324 324 323 (by decide) t325_323

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_323 : Ends 1 323 :=
  back 1 323 323 322 (by decide) t324_322

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_322 : Ends 1 322 :=
  back 1 322 511 3 (by decide) t512_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_321 : Ends 1 321 :=
  back 1 321 321 320 (by decide) t322_320

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_320 : Ends 1 320 :=
  back 1 320 320 319 (by decide) t321_319

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_319 : Ends 1 319 :=
  back 1 319 319 318 (by decide) t320_318

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_318 : Ends 1 318 :=
  back 1 318 318 317 (by decide) t319_317

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_317 : Ends 1 317 :=
  back 1 317 482 4 (by decide) t483_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_316 : Ends 1 316 :=
  back 1 316 499 247 (by decide) t500_247

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_315 : Ends 1 315 :=
  back 1 315 592 0 (by decide) t593_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_314 : Ends 1 314 :=
  back 1 314 475 16 (by decide) t476_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_313 : Ends 1 313 :=
  back 1 313 471 50 (by decide) t472_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_312 : Ends 1 312 :=
  back 1 312 312 311 (by decide) t313_311

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_311 : Ends 1 311 :=
  back 1 311 481 116 (by decide) t482_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_310 : Ends 1 310 :=
  back 1 310 471 50 (by decide) t472_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_309 : Ends 1 309 :=
  back 1 309 412 204 (by decide) t413_204

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_308 : Ends 1 308 :=
  back 1 308 465 36 (by decide) t466_36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_307 : Ends 1 307 :=
  back 1 307 472 89 (by decide) t473_89

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_306 : Ends 1 306 :=
  back 1 306 408 202 (by decide) t409_202

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_305 : Ends 1 305 :=
  back 1 305 465 16 (by decide) t466_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_304 : Ends 1 304 :=
  back 1 304 525 4 (by decide) t526_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_303 : Ends 1 303 :=
  back 1 303 433 141 (by decide) t434_141

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_302 : Ends 1 302 :=
  back 1 302 458 0 (by decide) t459_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_301 : Ends 1 301 :=
  back 1 301 457 30 (by decide) t458_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_300 : Ends 1 300 :=
  back 1 300 448 68 (by decide) t449_68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_299 : Ends 1 299 :=
  back 1 299 452 25 (by decide) t453_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_298 : Ends 1 298 :=
  back 1 298 498 120 (by decide) t499_120

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_297 : Ends 1 297 :=
  back 1 297 470 469 (by decide) t471_469

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_296 : Ends 1 296 :=
  back 1 296 423 138 (by decide) t424_138

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_295 : Ends 1 295 :=
  back 1 295 448 68 (by decide) t449_68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_294 : Ends 1 294 :=
  back 1 294 420 137 (by decide) t421_137

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_293 : Ends 1 293 :=
  back 1 293 442 34 (by decide) t443_34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_292 : Ends 1 292 :=
  back 1 292 444 220 (by decide) t445_220

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_291 : Ends 1 291 :=
  back 1 291 486 117 (by decide) t487_117

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_290 : Ends 1 290 :=
  back 1 290 441 106 (by decide) t442_106

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_289 : Ends 1 289 :=
  back 1 289 289 288 (by decide) t290_288

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_288 : Ends 1 288 :=
  back 1 288 288 287 (by decide) t289_287

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_287 : Ends 1 287 :=
  back 1 287 436 435 (by decide) t437_435

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_286 : Ends 1 286 :=
  back 1 286 286 285 (by decide) t287_285

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_285 : Ends 1 285 :=
  back 1 285 418 100 (by decide) t419_100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_284 : Ends 1 284 :=
  back 1 284 284 283 (by decide) t285_283

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_283 : Ends 1 283 :=
  back 1 283 283 282 (by decide) t284_282

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_282 : Ends 1 282 :=
  back 1 282 436 33 (by decide) t437_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_281 : Ends 1 281 :=
  back 1 281 281 280 (by decide) t282_280

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_280 : Ends 1 280 :=
  back 1 280 455 0 (by decide) t456_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_279 : Ends 1 279 :=
  back 1 279 453 15 (by decide) t454_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_278 : Ends 1 278 :=
  back 1 278 278 277 (by decide) t279_277

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_277 : Ends 1 277 :=
  back 1 277 421 420 (by decide) t422_420

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_276 : Ends 1 276 :=
  back 1 276 368 182 (by decide) t369_182

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_275 : Ends 1 275 :=
  back 1 275 367 181 (by decide) t368_181

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_274 : Ends 1 274 :=
  back 1 274 274 273 (by decide) t275_273

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_273 : Ends 1 273 :=
  back 1 273 273 272 (by decide) t274_272

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_272 : Ends 1 272 :=
  back 1 272 418 78 (by decide) t419_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_271 : Ends 1 271 :=
  back 1 271 412 204 (by decide) t413_204

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_270 : Ends 1 270 :=
  back 1 270 386 125 (by decide) t387_125

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_269 : Ends 1 269 :=
  back 1 269 436 33 (by decide) t437_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_268 : Ends 1 268 :=
  back 1 268 406 15 (by decide) t407_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_267 : Ends 1 267 :=
  back 1 267 421 79 (by decide) t422_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_266 : Ends 1 266 :=
  back 1 266 423 138 (by decide) t424_138

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_265 : Ends 1 265 :=
  back 1 265 406 42 (by decide) t407_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_264 : Ends 1 264 :=
  back 1 264 521 42 (by decide) t522_42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_263 : Ends 1 263 :=
  back 1 263 398 14 (by decide) t399_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_262 : Ends 1 262 :=
  back 1 262 422 79 (by decide) t423_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_261 : Ends 1 261 :=
  back 1 261 441 106 (by decide) t442_106

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_260 : Ends 1 260 :=
  back 1 260 400 14 (by decide) t401_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_259 : Ends 1 259 :=
  back 1 259 393 8 (by decide) t394_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_258 : Ends 1 258 :=
  back 1 258 392 391 (by decide) t393_391

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_257 : Ends 1 257 :=
  back 1 257 377 90 (by decide) t378_90

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_256 : Ends 1 256 :=
  back 1 256 394 41 (by decide) t395_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_255 : Ends 1 255 :=
  back 1 255 389 388 (by decide) t390_388

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_254 : Ends 1 254 :=
  back 1 254 386 125 (by decide) t387_125

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_253 : Ends 1 253 :=
  back 1 253 253 252 (by decide) t254_252

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_252 : Ends 1 252 :=
  back 1 252 336 166 (by decide) t337_166

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_251 : Ends 1 251 :=
  back 1 251 251 250 (by decide) t252_250

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_250 : Ends 1 250 :=
  back 1 250 494 76 (by decide) t495_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_249 : Ends 1 249 :=
  back 1 249 356 115 (by decide) t357_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_248 : Ends 1 248 :=
  back 1 248 374 32 (by decide) t375_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_247 : Ends 1 247 :=
  back 1 247 377 0 (by decide) t378_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_246 : Ends 1 246 :=
  back 1 246 375 0 (by decide) t376_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_245 : Ends 1 245 :=
  back 1 245 373 0 (by decide) t374_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_244 : Ends 1 244 :=
  back 1 244 358 85 (by decide) t359_85

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_243 : Ends 1 243 :=
  back 1 243 369 22 (by decide) t370_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_242 : Ends 1 242 :=
  back 1 242 346 112 (by decide) t347_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_241 : Ends 1 241 :=
  back 1 241 241 240 (by decide) t242_240

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_240 : Ends 1 240 :=
  back 1 240 356 66 (by decide) t357_66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_239 : Ends 1 239 :=
  back 1 239 422 79 (by decide) t423_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_238 : Ends 1 238 :=
  back 1 238 360 21 (by decide) t361_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_237 : Ends 1 237 :=
  back 1 237 360 86 (by decide) t361_86

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_236 : Ends 1 236 :=
  back 1 236 359 358 (by decide) t360_358

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_235 : Ends 1 235 :=
  back 1 235 373 32 (by decide) t374_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_234 : Ends 1 234 :=
  back 1 234 356 115 (by decide) t357_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_233 : Ends 1 233 :=
  back 1 233 354 353 (by decide) t355_353

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_232 : Ends 1 232 :=
  back 1 232 362 86 (by decide) t363_86

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_231 : Ends 1 231 :=
  back 1 231 360 86 (by decide) t361_86

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_230 : Ends 1 230 :=
  back 1 230 360 21 (by decide) t361_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_229 : Ends 1 229 :=
  back 1 229 352 25 (by decide) t353_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_228 : Ends 1 228 :=
  back 1 228 369 22 (by decide) t370_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_227 : Ends 1 227 :=
  back 1 227 367 181 (by decide) t368_181

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_226 : Ends 1 226 :=
  back 1 226 341 28 (by decide) t342_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_225 : Ends 1 225 :=
  back 1 225 300 148 (by decide) t301_148

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_224 : Ends 1 224 :=
  back 1 224 299 147 (by decide) t300_147

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_223 : Ends 1 223 :=
  back 1 223 223 222 (by decide) t224_222

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_222 : Ends 1 222 :=
  back 1 222 222 221 (by decide) t223_221

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_221 : Ends 1 221 :=
  back 1 221 221 220 (by decide) t222_220

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_220 : Ends 1 220 :=
  back 1 220 346 112 (by decide) t347_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_219 : Ends 1 219 :=
  back 1 219 292 144 (by decide) t293_144

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_218 : Ends 1 218 :=
  back 1 218 218 217 (by decide) t219_217

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_217 : Ends 1 217 :=
  back 1 217 217 216 (by decide) t218_216

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_216 : Ends 1 216 :=
  back 1 216 327 6 (by decide) t328_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_215 : Ends 1 215 :=
  back 1 215 338 7 (by decide) t339_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_214 : Ends 1 214 :=
  back 1 214 328 33 (by decide) t329_33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_213 : Ends 1 213 :=
  back 1 213 324 323 (by decide) t325_323

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_212 : Ends 1 212 :=
  back 1 212 328 48 (by decide) t329_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_211 : Ends 1 211 :=
  back 1 211 321 320 (by decide) t322_320

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_210 : Ends 1 210 :=
  back 1 210 319 103 (by decide) t320_103

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_209 : Ends 1 209 :=
  back 1 209 318 317 (by decide) t319_317

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_208 : Ends 1 208 :=
  back 1 208 341 28 (by decide) t342_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_207 : Ends 1 207 :=
  back 1 207 314 3 (by decide) t315_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_206 : Ends 1 206 :=
  back 1 206 306 56 (by decide) t307_56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_205 : Ends 1 205 :=
  back 1 205 312 311 (by decide) t313_311

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_204 : Ends 1 204 :=
  back 1 204 272 134 (by decide) t273_134

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_203 : Ends 1 203 :=
  back 1 203 298 70 (by decide) t299_70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_202 : Ends 1 202 :=
  back 1 202 323 322 (by decide) t324_322

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_201 : Ends 1 201 :=
  back 1 201 306 56 (by decide) t307_56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_200 : Ends 1 200 :=
  back 1 200 314 3 (by decide) t315_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_199 : Ends 1 199 :=
  back 1 199 292 69 (by decide) t293_69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_198 : Ends 1 198 :=
  back 1 198 283 91 (by decide) t284_91

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_197 : Ends 1 197 :=
  back 1 197 320 319 (by decide) t321_319

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_196 : Ends 1 196 :=
  back 1 196 300 148 (by decide) t301_148

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_195 : Ends 1 195 :=
  back 1 195 195 194 (by decide) t196_194

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_194 : Ends 1 194 :=
  back 1 194 299 147 (by decide) t300_147

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_193 : Ends 1 193 :=
  back 1 193 276 89 (by decide) t277_89

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_192 : Ends 1 192 :=
  back 1 192 292 69 (by decide) t293_69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_191 : Ends 1 191 :=
  back 1 191 304 5 (by decide) t305_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_190 : Ends 1 190 :=
  back 1 190 292 144 (by decide) t293_144

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_189 : Ends 1 189 :=
  back 1 189 289 0 (by decide) t290_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_188 : Ends 1 188 :=
  back 1 188 304 5 (by decide) t305_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_187 : Ends 1 187 :=
  back 1 187 278 50 (by decide) t279_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_186 : Ends 1 186 :=
  back 1 186 286 285 (by decide) t287_285

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_185 : Ends 1 185 :=
  back 1 185 283 91 (by decide) t284_91

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_184 : Ends 1 184 :=
  back 1 184 184 183 (by decide) t185_183

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_183 : Ends 1 183 :=
  back 1 183 183 182 (by decide) t184_182

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_182 : Ends 1 182 :=
  back 1 182 284 283 (by decide) t285_283

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_181 : Ends 1 181 :=
  back 1 181 269 48 (by decide) t270_48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_180 : Ends 1 180 :=
  back 1 180 272 17 (by decide) t273_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_179 : Ends 1 179 :=
  back 1 179 277 1 (by decide) t278_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_178 : Ends 1 178 :=
  back 1 178 276 11 (by decide) t277_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_177 : Ends 1 177 :=
  back 1 177 236 116 (by decide) t237_116

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_176 : Ends 1 176 :=
  back 1 176 235 115 (by decide) t236_115

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_175 : Ends 1 175 :=
  back 1 175 257 60 (by decide) t258_60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_174 : Ends 1 174 :=
  back 1 174 232 114 (by decide) t233_114

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_173 : Ends 1 173 :=
  back 1 173 268 0 (by decide) t269_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_172 : Ends 1 172 :=
  back 1 172 261 0 (by decide) t262_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_171 : Ends 1 171 :=
  back 1 171 228 112 (by decide) t229_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_170 : Ends 1 170 :=
  back 1 170 227 111 (by decide) t228_111

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_169 : Ends 1 169 :=
  back 1 169 242 77 (by decide) t243_77

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_168 : Ends 1 168 :=
  back 1 168 168 167 (by decide) t169_167

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_167 : Ends 1 167 :=
  back 1 167 239 76 (by decide) t240_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_166 : Ends 1 166 :=
  back 1 166 253 252 (by decide) t254_252

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_165 : Ends 1 165 :=
  back 1 165 165 164 (by decide) t166_164

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_164 : Ends 1 164 :=
  back 1 164 276 89 (by decide) t277_89

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_163 : Ends 1 163 :=
  back 1 163 163 162 (by decide) t164_162

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_162 : Ends 1 162 :=
  back 1 162 245 11 (by decide) t246_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_161 : Ends 1 161 :=
  back 1 161 161 160 (by decide) t162_160

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_160 : Ends 1 160 :=
  back 1 160 160 159 (by decide) t161_159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_159 : Ends 1 159 :=
  back 1 159 241 3 (by decide) t242_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_158 : Ends 1 158 :=
  back 1 158 241 3 (by decide) t242_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_157 : Ends 1 157 :=
  back 1 157 237 17 (by decide) t238_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_156 : Ends 1 156 :=
  back 1 156 208 102 (by decide) t209_102

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_155 : Ends 1 155 :=
  back 1 155 207 101 (by decide) t208_101

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_154 : Ends 1 154 :=
  back 1 154 234 0 (by decide) t235_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_153 : Ends 1 153 :=
  back 1 153 232 0 (by decide) t233_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_152 : Ends 1 152 :=
  back 1 152 203 99 (by decide) t204_99

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_151 : Ends 1 151 :=
  back 1 151 229 0 (by decide) t230_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_150 : Ends 1 150 :=
  back 1 150 230 16 (by decide) t231_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_149 : Ends 1 149 :=
  back 1 149 227 111 (by decide) t228_111

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_148 : Ends 1 148 :=
  back 1 148 225 9 (by decide) t226_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_147 : Ends 1 147 :=
  back 1 147 227 0 (by decide) t228_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_146 : Ends 1 146 :=
  back 1 146 225 9 (by decide) t226_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_145 : Ends 1 145 :=
  back 1 145 217 30 (by decide) t218_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_144 : Ends 1 144 :=
  back 1 144 223 222 (by decide) t224_222

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_143 : Ends 1 143 :=
  back 1 143 231 0 (by decide) t232_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_142 : Ends 1 142 :=
  back 1 142 142 141 (by decide) t143_141

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_141 : Ends 1 141 :=
  back 1 141 213 11 (by decide) t214_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_140 : Ends 1 140 :=
  back 1 140 213 11 (by decide) t214_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_139 : Ends 1 139 :=
  back 1 139 204 47 (by decide) t205_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_138 : Ends 1 138 :=
  back 1 138 218 217 (by decide) t219_217

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_137 : Ends 1 137 :=
  back 1 137 207 10 (by decide) t208_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_136 : Ends 1 136 :=
  back 1 136 136 135 (by decide) t137_135

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_135 : Ends 1 135 :=
  back 1 135 180 88 (by decide) t181_88

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_134 : Ends 1 134 :=
  back 1 134 179 87 (by decide) t180_87

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_133 : Ends 1 133 :=
  back 1 133 133 132 (by decide) t134_132

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_132 : Ends 1 132 :=
  back 1 132 230 16 (by decide) t231_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_131 : Ends 1 131 :=
  back 1 131 207 10 (by decide) t208_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_130 : Ends 1 130 :=
  back 1 130 186 59 (by decide) t187_59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_129 : Ends 1 129 :=
  back 1 129 193 26 (by decide) t194_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_128 : Ends 1 128 :=
  back 1 128 195 194 (by decide) t196_194

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_127 : Ends 1 127 :=
  back 1 127 194 26 (by decide) t195_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_126 : Ends 1 126 :=
  back 1 126 197 45 (by decide) t198_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_125 : Ends 1 125 :=
  back 1 125 189 8 (by decide) t190_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_124 : Ends 1 124 :=
  back 1 124 204 47 (by decide) t205_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_123 : Ends 1 123 :=
  back 1 123 189 8 (by decide) t190_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_122 : Ends 1 122 :=
  back 1 122 186 59 (by decide) t187_59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_121 : Ends 1 121 :=
  back 1 121 198 4 (by decide) t199_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_120 : Ends 1 120 :=
  back 1 120 182 1 (by decide) t183_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_119 : Ends 1 119 :=
  back 1 119 179 18 (by decide) t180_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_118 : Ends 1 118 :=
  back 1 118 118 117 (by decide) t119_117

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_117 : Ends 1 117 :=
  back 1 117 180 18 (by decide) t181_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_116 : Ends 1 116 :=
  back 1 116 166 52 (by decide) t167_52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_115 : Ends 1 115 :=
  back 1 115 179 18 (by decide) t180_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_114 : Ends 1 114 :=
  back 1 114 197 12 (by decide) t198_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_113 : Ends 1 113 :=
  back 1 113 113 112 (by decide) t114_112

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_112 : Ends 1 112 :=
  back 1 112 112 111 (by decide) t113_111

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_111 : Ends 1 111 :=
  back 1 111 148 72 (by decide) t149_72

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_110 : Ends 1 110 :=
  back 1 110 147 71 (by decide) t148_71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_109 : Ends 1 109 :=
  back 1 109 166 52 (by decide) t167_52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_108 : Ends 1 108 :=
  back 1 108 175 0 (by decide) t176_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_107 : Ends 1 107 :=
  back 1 107 159 26 (by decide) t160_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_106 : Ends 1 106 :=
  back 1 106 194 26 (by decide) t195_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_105 : Ends 1 105 :=
  back 1 105 180 8 (by decide) t181_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_104 : Ends 1 104 :=
  back 1 104 159 26 (by decide) t160_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_103 : Ends 1 103 :=
  back 1 103 157 11 (by decide) t158_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_102 : Ends 1 102 :=
  back 1 102 177 0 (by decide) t178_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_101 : Ends 1 101 :=
  back 1 101 160 159 (by decide) t161_159

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_100 : Ends 1 100 :=
  back 1 100 157 11 (by decide) t158_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_99 : Ends 1 99 :=
  back 1 99 161 160 (by decide) t162_160

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_98 : Ends 1 98 :=
  back 1 98 178 2 (by decide) t179_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_97 : Ends 1 97 :=
  back 1 97 154 3 (by decide) t155_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_96 : Ends 1 96 :=
  back 1 96 128 62 (by decide) t129_62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_95 : Ends 1 95 :=
  back 1 95 95 94 (by decide) t96_94

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_94 : Ends 1 94 :=
  back 1 94 94 93 (by decide) t95_93

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_93 : Ends 1 93 :=
  back 1 93 133 41 (by decide) t134_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_92 : Ends 1 92 :=
  back 1 92 137 22 (by decide) t138_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_91 : Ends 1 91 :=
  back 1 91 142 9 (by decide) t143_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_90 : Ends 1 90 :=
  back 1 90 137 22 (by decide) t138_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_89 : Ends 1 89 :=
  back 1 89 134 12 (by decide) t135_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_88 : Ends 1 88 :=
  back 1 88 131 21 (by decide) t132_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_87 : Ends 1 87 :=
  back 1 87 133 132 (by decide) t134_132

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_86 : Ends 1 86 :=
  back 1 86 131 21 (by decide) t132_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_85 : Ends 1 85 :=
  back 1 85 128 11 (by decide) t129_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_84 : Ends 1 84 :=
  back 1 84 133 41 (by decide) t134_41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_83 : Ends 1 83 :=
  back 1 83 119 36 (by decide) t120_36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_82 : Ends 1 82 :=
  back 1 82 130 0 (by decide) t131_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_81 : Ends 1 81 :=
  back 1 81 128 0 (by decide) t129_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_80 : Ends 1 80 :=
  back 1 80 80 79 (by decide) t81_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_79 : Ends 1 79 :=
  back 1 79 79 78 (by decide) t80_78

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_78 : Ends 1 78 :=
  back 1 78 78 77 (by decide) t79_77

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_77 : Ends 1 77 :=
  back 1 77 77 76 (by decide) t78_76

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_76 : Ends 1 76 :=
  back 1 76 76 75 (by decide) t77_75

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_75 : Ends 1 75 :=
  back 1 75 128 62 (by decide) t129_62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_74 : Ends 1 74 :=
  back 1 74 74 73 (by decide) t75_73

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_73 : Ends 1 73 :=
  back 1 73 109 16 (by decide) t110_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_72 : Ends 1 72 :=
  back 1 72 107 16 (by decide) t108_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_71 : Ends 1 71 :=
  back 1 71 107 8 (by decide) t108_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_70 : Ends 1 70 :=
  back 1 70 107 8 (by decide) t108_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_69 : Ends 1 69 :=
  back 1 69 104 7 (by decide) t105_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_68 : Ends 1 68 :=
  back 1 68 104 50 (by decide) t105_50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_67 : Ends 1 67 :=
  back 1 67 104 7 (by decide) t105_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_66 : Ends 1 66 :=
  back 1 66 99 10 (by decide) t100_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_65 : Ends 1 65 :=
  back 1 65 99 10 (by decide) t100_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_64 : Ends 1 64 :=
  back 1 64 92 27 (by decide) t93_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_63 : Ends 1 63 :=
  back 1 63 96 14 (by decide) t97_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_62 : Ends 1 62 :=
  back 1 62 62 61 (by decide) t63_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_61 : Ends 1 61 :=
  back 1 61 91 13 (by decide) t92_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_60 : Ends 1 60 :=
  back 1 60 60 59 (by decide) t61_59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_59 : Ends 1 59 :=
  back 1 59 59 58 (by decide) t60_58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_58 : Ends 1 58 :=
  back 1 58 89 26 (by decide) t90_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_57 : Ends 1 57 :=
  back 1 57 87 17 (by decide) t88_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_56 : Ends 1 56 :=
  back 1 56 96 14 (by decide) t97_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_55 : Ends 1 55 :=
  back 1 55 87 12 (by decide) t88_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_54 : Ends 1 54 :=
  back 1 54 82 0 (by decide) t83_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_53 : Ends 1 53 :=
  back 1 53 90 13 (by decide) t91_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_52 : Ends 1 52 :=
  back 1 52 80 79 (by decide) t81_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_51 : Ends 1 51 :=
  back 1 51 68 32 (by decide) t69_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_50 : Ends 1 50 :=
  back 1 50 67 31 (by decide) t68_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_49 : Ends 1 49 :=
  back 1 49 74 6 (by decide) t75_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_48 : Ends 1 48 :=
  back 1 48 48 47 (by decide) t49_47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_47 : Ends 1 47 :=
  back 1 47 47 46 (by decide) t48_46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_46 : Ends 1 46 :=
  back 1 46 46 45 (by decide) t47_45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_45 : Ends 1 45 :=
  back 1 45 45 44 (by decide) t46_44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_44 : Ends 1 44 :=
  back 1 44 44 43 (by decide) t45_43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_43 : Ends 1 43 :=
  back 1 43 62 17 (by decide) t63_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_42 : Ends 1 42 :=
  back 1 42 60 17 (by decide) t61_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_41 : Ends 1 41 :=
  back 1 41 63 18 (by decide) t64_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_40 : Ends 1 40 :=
  back 1 40 62 61 (by decide) t63_61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_39 : Ends 1 39 :=
  back 1 39 60 59 (by decide) t61_59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_38 : Ends 1 38 :=
  back 1 38 51 23 (by decide) t52_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_37 : Ends 1 37 :=
  back 1 37 56 3 (by decide) t57_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_36 : Ends 1 36 :=
  back 1 36 59 58 (by decide) t60_58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_35 : Ends 1 35 :=
  back 1 35 58 16 (by decide) t59_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_34 : Ends 1 34 :=
  back 1 34 56 3 (by decide) t57_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_33 : Ends 1 33 :=
  back 1 33 50 0 (by decide) t51_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_32 : Ends 1 32 :=
  back 1 32 51 23 (by decide) t52_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_31 : Ends 1 31 :=
  back 1 31 31 30 (by decide) t32_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_30 : Ends 1 30 :=
  back 1 30 43 11 (by decide) t44_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_29 : Ends 1 29 :=
  back 1 29 39 17 (by decide) t40_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_28 : Ends 1 28 :=
  back 1 28 47 46 (by decide) t48_46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_27 : Ends 1 27 :=
  back 1 27 58 16 (by decide) t59_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_26 : Ends 1 26 :=
  back 1 26 41 0 (by decide) t42_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_25 : Ends 1 25 :=
  back 1 25 39 17 (by decide) t40_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_24 : Ends 1 24 :=
  back 1 24 43 11 (by decide) t44_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_23 : Ends 1 23 :=
  back 1 23 23 22 (by decide) t24_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_22 : Ends 1 22 :=
  back 1 22 22 21 (by decide) t23_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_21 : Ends 1 21 :=
  back 1 21 32 7 (by decide) t33_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_20 : Ends 1 20 :=
  back 1 20 27 11 (by decide) t28_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_19 : Ends 1 19 :=
  back 1 19 29 0 (by decide) t30_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_18 : Ends 1 18 :=
  back 1 18 27 0 (by decide) t28_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_17 : Ends 1 17 :=
  back 1 17 27 11 (by decide) t28_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_16 : Ends 1 16 :=
  back 1 16 16 15 (by decide) t17_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_15 : Ends 1 15 :=
  back 1 15 24 2 (by decide) t25_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_14 : Ends 1 14 :=
  back 1 14 14 13 (by decide) t15_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_13 : Ends 1 13 :=
  back 1 13 13 12 (by decide) t14_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_12 : Ends 1 12 :=
  back 1 12 18 0 (by decide) t19_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_11 : Ends 1 11 :=
  back 1 11 19 3 (by decide) t20_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_10 : Ends 1 10 :=
  back 1 10 16 15 (by decide) t17_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_9 : Ends 1 9 :=
  back 1 9 14 13 (by decide) t15_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_8 : Ends 1 8 :=
  back 1 8 8 7 (by decide) t9_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_7 : Ends 1 7 :=
  back 1 7 7 6 (by decide) t8_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_6 : Ends 1 6 :=
  back 1 6 11 0 (by decide) t12_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_5 : Ends 1 5 :=
  back 1 5 8 7 (by decide) t9_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_4 : Ends 1 4 :=
  back 1 4 7 6 (by decide) t8_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_3 : Ends 1 3 :=
  back 1 3 3 2 (by decide) t4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_2 : Ends 1 2 :=
  back 1 2 3 2 (by decide) t4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1_1 : Ends 1 1 :=
  back 1 1 1 0 (by decide) t2_0

private theorem block0 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 25) :
    Ends 1 n := by
  interval_cases n
  · exact t1_1
  · exact t1_2
  · exact t1_3
  · exact t1_4
  · exact t1_5
  · exact t1_6
  · exact t1_7
  · exact t1_8
  · exact t1_9
  · exact t1_10
  · exact t1_11
  · exact t1_12
  · exact t1_13
  · exact t1_14
  · exact t1_15
  · exact t1_16
  · exact t1_17
  · exact t1_18
  · exact t1_19
  · exact t1_20
  · exact t1_21
  · exact t1_22
  · exact t1_23
  · exact t1_24
  · exact t1_25

private theorem block1 (n : ℕ) (hl : 26 ≤ n) (hu : n ≤ 50) :
    Ends 1 n := by
  interval_cases n
  · exact t1_26
  · exact t1_27
  · exact t1_28
  · exact t1_29
  · exact t1_30
  · exact t1_31
  · exact t1_32
  · exact t1_33
  · exact t1_34
  · exact t1_35
  · exact t1_36
  · exact t1_37
  · exact t1_38
  · exact t1_39
  · exact t1_40
  · exact t1_41
  · exact t1_42
  · exact t1_43
  · exact t1_44
  · exact t1_45
  · exact t1_46
  · exact t1_47
  · exact t1_48
  · exact t1_49
  · exact t1_50

private theorem block2 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 75) :
    Ends 1 n := by
  interval_cases n
  · exact t1_51
  · exact t1_52
  · exact t1_53
  · exact t1_54
  · exact t1_55
  · exact t1_56
  · exact t1_57
  · exact t1_58
  · exact t1_59
  · exact t1_60
  · exact t1_61
  · exact t1_62
  · exact t1_63
  · exact t1_64
  · exact t1_65
  · exact t1_66
  · exact t1_67
  · exact t1_68
  · exact t1_69
  · exact t1_70
  · exact t1_71
  · exact t1_72
  · exact t1_73
  · exact t1_74
  · exact t1_75

private theorem block3 (n : ℕ) (hl : 76 ≤ n) (hu : n ≤ 100) :
    Ends 1 n := by
  interval_cases n
  · exact t1_76
  · exact t1_77
  · exact t1_78
  · exact t1_79
  · exact t1_80
  · exact t1_81
  · exact t1_82
  · exact t1_83
  · exact t1_84
  · exact t1_85
  · exact t1_86
  · exact t1_87
  · exact t1_88
  · exact t1_89
  · exact t1_90
  · exact t1_91
  · exact t1_92
  · exact t1_93
  · exact t1_94
  · exact t1_95
  · exact t1_96
  · exact t1_97
  · exact t1_98
  · exact t1_99
  · exact t1_100

private theorem block4 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 125) :
    Ends 1 n := by
  interval_cases n
  · exact t1_101
  · exact t1_102
  · exact t1_103
  · exact t1_104
  · exact t1_105
  · exact t1_106
  · exact t1_107
  · exact t1_108
  · exact t1_109
  · exact t1_110
  · exact t1_111
  · exact t1_112
  · exact t1_113
  · exact t1_114
  · exact t1_115
  · exact t1_116
  · exact t1_117
  · exact t1_118
  · exact t1_119
  · exact t1_120
  · exact t1_121
  · exact t1_122
  · exact t1_123
  · exact t1_124
  · exact t1_125

private theorem block5 (n : ℕ) (hl : 126 ≤ n) (hu : n ≤ 150) :
    Ends 1 n := by
  interval_cases n
  · exact t1_126
  · exact t1_127
  · exact t1_128
  · exact t1_129
  · exact t1_130
  · exact t1_131
  · exact t1_132
  · exact t1_133
  · exact t1_134
  · exact t1_135
  · exact t1_136
  · exact t1_137
  · exact t1_138
  · exact t1_139
  · exact t1_140
  · exact t1_141
  · exact t1_142
  · exact t1_143
  · exact t1_144
  · exact t1_145
  · exact t1_146
  · exact t1_147
  · exact t1_148
  · exact t1_149
  · exact t1_150

private theorem block6 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 175) :
    Ends 1 n := by
  interval_cases n
  · exact t1_151
  · exact t1_152
  · exact t1_153
  · exact t1_154
  · exact t1_155
  · exact t1_156
  · exact t1_157
  · exact t1_158
  · exact t1_159
  · exact t1_160
  · exact t1_161
  · exact t1_162
  · exact t1_163
  · exact t1_164
  · exact t1_165
  · exact t1_166
  · exact t1_167
  · exact t1_168
  · exact t1_169
  · exact t1_170
  · exact t1_171
  · exact t1_172
  · exact t1_173
  · exact t1_174
  · exact t1_175

private theorem block7 (n : ℕ) (hl : 176 ≤ n) (hu : n ≤ 200) :
    Ends 1 n := by
  interval_cases n
  · exact t1_176
  · exact t1_177
  · exact t1_178
  · exact t1_179
  · exact t1_180
  · exact t1_181
  · exact t1_182
  · exact t1_183
  · exact t1_184
  · exact t1_185
  · exact t1_186
  · exact t1_187
  · exact t1_188
  · exact t1_189
  · exact t1_190
  · exact t1_191
  · exact t1_192
  · exact t1_193
  · exact t1_194
  · exact t1_195
  · exact t1_196
  · exact t1_197
  · exact t1_198
  · exact t1_199
  · exact t1_200

private theorem block8 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 225) :
    Ends 1 n := by
  interval_cases n
  · exact t1_201
  · exact t1_202
  · exact t1_203
  · exact t1_204
  · exact t1_205
  · exact t1_206
  · exact t1_207
  · exact t1_208
  · exact t1_209
  · exact t1_210
  · exact t1_211
  · exact t1_212
  · exact t1_213
  · exact t1_214
  · exact t1_215
  · exact t1_216
  · exact t1_217
  · exact t1_218
  · exact t1_219
  · exact t1_220
  · exact t1_221
  · exact t1_222
  · exact t1_223
  · exact t1_224
  · exact t1_225

private theorem block9 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 250) :
    Ends 1 n := by
  interval_cases n
  · exact t1_226
  · exact t1_227
  · exact t1_228
  · exact t1_229
  · exact t1_230
  · exact t1_231
  · exact t1_232
  · exact t1_233
  · exact t1_234
  · exact t1_235
  · exact t1_236
  · exact t1_237
  · exact t1_238
  · exact t1_239
  · exact t1_240
  · exact t1_241
  · exact t1_242
  · exact t1_243
  · exact t1_244
  · exact t1_245
  · exact t1_246
  · exact t1_247
  · exact t1_248
  · exact t1_249
  · exact t1_250

private theorem block10 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 275) :
    Ends 1 n := by
  interval_cases n
  · exact t1_251
  · exact t1_252
  · exact t1_253
  · exact t1_254
  · exact t1_255
  · exact t1_256
  · exact t1_257
  · exact t1_258
  · exact t1_259
  · exact t1_260
  · exact t1_261
  · exact t1_262
  · exact t1_263
  · exact t1_264
  · exact t1_265
  · exact t1_266
  · exact t1_267
  · exact t1_268
  · exact t1_269
  · exact t1_270
  · exact t1_271
  · exact t1_272
  · exact t1_273
  · exact t1_274
  · exact t1_275

private theorem block11 (n : ℕ) (hl : 276 ≤ n) (hu : n ≤ 300) :
    Ends 1 n := by
  interval_cases n
  · exact t1_276
  · exact t1_277
  · exact t1_278
  · exact t1_279
  · exact t1_280
  · exact t1_281
  · exact t1_282
  · exact t1_283
  · exact t1_284
  · exact t1_285
  · exact t1_286
  · exact t1_287
  · exact t1_288
  · exact t1_289
  · exact t1_290
  · exact t1_291
  · exact t1_292
  · exact t1_293
  · exact t1_294
  · exact t1_295
  · exact t1_296
  · exact t1_297
  · exact t1_298
  · exact t1_299
  · exact t1_300

private theorem block12 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 325) :
    Ends 1 n := by
  interval_cases n
  · exact t1_301
  · exact t1_302
  · exact t1_303
  · exact t1_304
  · exact t1_305
  · exact t1_306
  · exact t1_307
  · exact t1_308
  · exact t1_309
  · exact t1_310
  · exact t1_311
  · exact t1_312
  · exact t1_313
  · exact t1_314
  · exact t1_315
  · exact t1_316
  · exact t1_317
  · exact t1_318
  · exact t1_319
  · exact t1_320
  · exact t1_321
  · exact t1_322
  · exact t1_323
  · exact t1_324
  · exact t1_325

private theorem block13 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 350) :
    Ends 1 n := by
  interval_cases n
  · exact t1_326
  · exact t1_327
  · exact t1_328
  · exact t1_329
  · exact t1_330
  · exact t1_331
  · exact t1_332
  · exact t1_333
  · exact t1_334
  · exact t1_335
  · exact t1_336
  · exact t1_337
  · exact t1_338
  · exact t1_339
  · exact t1_340
  · exact t1_341
  · exact t1_342
  · exact t1_343
  · exact t1_344
  · exact t1_345
  · exact t1_346
  · exact t1_347
  · exact t1_348
  · exact t1_349
  · exact t1_350

private theorem block14 (n : ℕ) (hl : 351 ≤ n) (hu : n ≤ 375) :
    Ends 1 n := by
  interval_cases n
  · exact t1_351
  · exact t1_352
  · exact t1_353
  · exact t1_354
  · exact t1_355
  · exact t1_356
  · exact t1_357
  · exact t1_358
  · exact t1_359
  · exact t1_360
  · exact t1_361
  · exact t1_362
  · exact t1_363
  · exact t1_364
  · exact t1_365
  · exact t1_366
  · exact t1_367
  · exact t1_368
  · exact t1_369
  · exact t1_370
  · exact t1_371
  · exact t1_372
  · exact t1_373
  · exact t1_374
  · exact t1_375

private theorem block15 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 400) :
    Ends 1 n := by
  interval_cases n
  · exact t1_376
  · exact t1_377
  · exact t1_378
  · exact t1_379
  · exact t1_380
  · exact t1_381
  · exact t1_382
  · exact t1_383
  · exact t1_384
  · exact t1_385
  · exact t1_386
  · exact t1_387
  · exact t1_388
  · exact t1_389
  · exact t1_390
  · exact t1_391
  · exact t1_392
  · exact t1_393
  · exact t1_394
  · exact t1_395
  · exact t1_396
  · exact t1_397
  · exact t1_398
  · exact t1_399
  · exact t1_400

private theorem block16 (n : ℕ) (hl : 401 ≤ n) (hu : n ≤ 425) :
    Ends 1 n := by
  interval_cases n
  · exact t1_401
  · exact t1_402
  · exact t1_403
  · exact t1_404
  · exact t1_405
  · exact t1_406
  · exact t1_407
  · exact t1_408
  · exact t1_409
  · exact t1_410
  · exact t1_411
  · exact t1_412
  · exact t1_413
  · exact t1_414
  · exact t1_415
  · exact t1_416
  · exact t1_417
  · exact t1_418
  · exact t1_419
  · exact t1_420
  · exact t1_421
  · exact t1_422
  · exact t1_423
  · exact t1_424
  · exact t1_425

private theorem block17 (n : ℕ) (hl : 426 ≤ n) (hu : n ≤ 450) :
    Ends 1 n := by
  interval_cases n
  · exact t1_426
  · exact t1_427
  · exact t1_428
  · exact t1_429
  · exact t1_430
  · exact t1_431
  · exact t1_432
  · exact t1_433
  · exact t1_434
  · exact t1_435
  · exact t1_436
  · exact t1_437
  · exact t1_438
  · exact t1_439
  · exact t1_440
  · exact t1_441
  · exact t1_442
  · exact t1_443
  · exact t1_444
  · exact t1_445
  · exact t1_446
  · exact t1_447
  · exact t1_448
  · exact t1_449
  · exact t1_450

private theorem block18 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 475) :
    Ends 1 n := by
  interval_cases n
  · exact t1_451
  · exact t1_452
  · exact t1_453
  · exact t1_454
  · exact t1_455
  · exact t1_456
  · exact t1_457
  · exact t1_458
  · exact t1_459
  · exact t1_460
  · exact t1_461
  · exact t1_462
  · exact t1_463
  · exact t1_464
  · exact t1_465
  · exact t1_466
  · exact t1_467
  · exact t1_468
  · exact t1_469
  · exact t1_470
  · exact t1_471
  · exact t1_472
  · exact t1_473
  · exact t1_474
  · exact t1_475

private theorem block19 (n : ℕ) (hl : 476 ≤ n) (hu : n ≤ 500) :
    Ends 1 n := by
  interval_cases n
  · exact t1_476
  · exact t1_477
  · exact t1_478
  · exact t1_479
  · exact t1_480
  · exact t1_481
  · exact t1_482
  · exact t1_483
  · exact t1_484
  · exact t1_485
  · exact t1_486
  · exact t1_487
  · exact t1_488
  · exact t1_489
  · exact t1_490
  · exact t1_491
  · exact t1_492
  · exact t1_493
  · exact t1_494
  · exact t1_495
  · exact t1_496
  · exact t1_497
  · exact t1_498
  · exact t1_499
  · exact t1_500

private theorem starts (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 500) : Ends 1 n := by
  let g := (n - 1) / 25
  have hg : g < 20 := by dsimp [g]; omega
  have hl : 25 * g + 1 ≤ n := by dsimp [g]; omega
  have hu : n ≤ 25 * g + 25 := by dsimp [g]; omega
  clear_value g
  interval_cases g
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)
  · exact block10 n (by omega) (by omega)
  · exact block11 n (by omega) (by omega)
  · exact block12 n (by omega) (by omega)
  · exact block13 n (by omega) (by omega)
  · exact block14 n (by omega) (by omega)
  · exact block15 n (by omega) (by omega)
  · exact block16 n (by omega) (by omega)
  · exact block17 n (by omega) (by omega)
  · exact block18 n (by omega) (by omega)
  · exact block19 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a073339_R1.H1 := by
  intro n hn hm
  obtain ⟨len, h⟩ := starts n hn hm
  have hv := run_abs n 1 len (by decide)
  change run len 1 n = (b n (1 + len)).natAbs at hv
  rw [h] at hv
  exact ⟨1 + len, by omega, Int.natAbs_eq_zero.mp hv.symm⟩
