import OMAReductions.R_oeis_a007377_R1_H2_R1

/-!
Modular 5-adic reduction for `oeis-a007377.R1.H2.R1.H4` (`k > 10^9`, 91 classes mod `500`).

Lifting modulo `4 * 5^6 = 62500` checks the lowest 7 decimal digits of `2^k` using
`2^62500 ≡ 1 (mod 5^7)` and `2^7 ∣ 2^k` for `k ≥ 7`. This settles 3,036 of the 11,375
lifted residue classes (`26.690%`) and encodes the 8,339 surviving classes across four
balanced bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a007377_R1_H2_R1_H4_R1

open OMA.R_oeis_a007377_R1_H2_R1

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, m => b ^ e % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m else (h * h * b) % m

private lemma powMod_eq (fuel b e m : ℕ) : powMod fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    dsimp [powMod]
    split_ifs with h0 he
    · subst h0; simp
    · rw [ih, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · rw [ih, Nat.mul_mod _ b m, ← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m,
        ← Nat.mul_mod, ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def hasZero7 (v : ℕ) : Bool :=
  (List.range 7).any (fun i => decide (v / 10 ^ i % 10 = 0))

private lemma hasZero7_sound (v : ℕ) (h : hasZero7 v = true) :
    ∃ i, i < 7 ∧ v / 10 ^ i % 10 = 0 := by
  have h1 := List.any_eq_true.mp h
  rcases h1 with ⟨i, hi, hv⟩
  exact ⟨i, List.mem_range.mp hi, of_decide_eq_true hv⟩

private def checkRow (v step base r mask : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q =>
    (hasZero7 v || mask.testBit ((r - base) * 125 + q)) &&
    checkRow ((v * step) % 10000000) step base r mask n (q + 1)

private lemma checkRow_sound (r step base mask : ℕ) :
    ∀ (n q0 q v : ℕ), q < n →
    v = 2 ^ (r + 500 * q0 + 62500) % 10000000 →
    step = 2 ^ 500 % 10000000 →
    checkRow v step base r mask n q0 = true →
    hasZero7 (2 ^ (r + 500 * (q0 + q) + 62500) % 10000000) = true ∨
      mask.testBit ((r - base) * 125 + (q0 + q)) = true
  | 0, _, q, _, hq, _, _, _ => by omega
  | n + 1, q0, q, v, hq, hv, hs, hok => by
    dsimp [checkRow] at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hhead, htail⟩
    cases q with
    | zero =>
      simp only [Nat.add_zero]
      rw [← hv]
      exact Bool.or_eq_true _ _ |>.mp hhead
    | succ q' =>
      have hv' : (v * step) % 10000000 = 2 ^ (r + 500 * (q0 + 1) + 62500) % 10000000 := by
        rw [hv, hs, ← Nat.mul_mod, ← pow_add]
        exact congrArg (fun x => 2 ^ x % 10000000) (by ring)
      have hrec := checkRow_sound r step base mask n (q0 + 1) q' ((v * step) % 10000000)
        (by omega) hv' hs htail
      rwa [show q0 + 1 + q' = q0 + (q' + 1) by omega] at hrec

private lemma pow_period7 : 2 ^ 62500 ≡ 1 [MOD 78125] := by
  have h1 : powMod 20 2 62500 78125 = 1 := by decide +kernel
  rw [powMod_eq] at h1
  exact h1

private lemma pow_mod_red7 (k c : ℕ) (hk : 62500 ≤ k) (hmod : k % 62500 = c) :
    2 ^ k % 10000000 = 2 ^ (c + 62500) % 10000000 := by
  obtain ⟨m, hm⟩ : ∃ m, k = (c + 62500) + 62500 * m := ⟨k / 62500 - 1, by omega⟩
  have h2 : (2 ^ 62500) ^ m ≡ 1 [MOD 78125] := by simpa using pow_period7.pow m
  have h3 : 2 ^ (c + 62500) * (2 ^ 62500) ^ m ≡ 2 ^ (c + 62500) * 1
      [MOD 2 ^ (c + 62500) * 78125] := h2.mul_left' _
  have h4 : 10000000 ∣ 2 ^ (c + 62500) * 78125 := by
    have h128 : 128 ∣ 2 ^ (c + 62500) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨u, hu⟩ := h128
    exact ⟨u, by rw [hu]; ring⟩
  have h5 := Nat.ModEq.of_dvd h4 h3
  rw [mul_one] at h5
  conv_lhs => rw [hm, pow_add, pow_mul]
  exact h5

private lemma digit_mod7 (x i : ℕ) (hi : i < 7) :
    x / 10 ^ i % 10 = x % 10000000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000000 := by
    rw [← pow_succ, show (10000000 : ℕ) = 10 ^ 7 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000000),
    Nat.mod_mod_of_dvd x hd]

private lemma settle (k c : ℕ) (hk : 10 ^ 9 < k) (hmod : k % 62500 = c)
    (hhz : hasZero7 (2 ^ (c + 62500) % 10000000) = true) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  obtain ⟨i, hi, hz⟩ := hasZero7_sound _ hhz
  apply zero_digit i (2 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 24 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [digit_mod7 _ i hi, pow_mod_red7 k c (by omega) hmod]
    exact hz

private def blk1 : List ℕ := [376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407]
private lemma ok1 : (blk1.all (fun r => checkRow (powMod 20 2 (r + 62500) 10000000) (powMod 20 2 500 10000000) 376 r 0xf9f7eddebf7eff7fff7fbf7ebddbf7c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bd6f43daf6b1cf73d8f7bdec79de76aff3ff579fffa8ffffc5fffe6afff3f59c0f7acef7bd077bdeb3bdc359def7feaaffff7f7fd53fbfffdfcabfefeffdcdd7fff7fbbbbbfdfffd7677feff7ffe7efffdbd7dfddfbbfbebdbfff7e7f7bfe7ffcffbcfefddff97fe9ffbbf7f3ffc36ffffd87fffedb8fff6dff1fb6ff7bde75bde03adef79d6f7bce80bde75b5ef3bdaf79ded7bcef6bde0005ef3bf3fffff9fffffcfffffe5555553ffffebfffff5fffffabbbbb93bbbbabffffddfdfcecfdfd757dfdb9bdfddddfffee00000000000000000000000000000007fbd97bfdfed97eff7edb7fbf7e9bdfad865bd6e7bdeb73ccb499ef7adcf7bf64b6dffb7feffdbff7fedffbff6db4de75b4ef7bda77bded3adae69ceb6b0e000000000000000000000000000000000000000000000000000000000000002635ed7b1eb7ad8779de47bdef63dcf77abff7f97dffbe9feffd5eff7faff7f00000000000000000000000000000005ee7ade773d4f6b96b3bdce5b5ea78dcff7e7f7f9f7fa7dfb9dfee5fef97efe76bcaf3b5ef789af71ced6bde74bdee 125 0)) = true := by
  decide +kernel

private def blk2 : List ℕ := [408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438]
private lemma ok2 : (blk2.all (fun r => checkRow (powMod 20 2 (r + 62500) 10000000) (powMod 20 2 500 10000000) 408 r 0x6bccf7a5e769dae1bded79cef6acef6ade65bd6f3b4cb79def49cef7ad657bc000000000000000000000000000000000000000000000000000000000000003ded33de7495cf7946d73da77bded3bd6f639e73b58f7bdaa7b9ed33daf6b9fbbffd7bdffe7bcfff7bd7ffbbdbffdbf9ff7fdceffbfe7f7fdf2ffbfe9f7fdf5ffbfdaeffdfc7f7feeb7fbff5fbfdfaff7f9ddffeee7fbfd76ff7fbbfdfedd7ebedeef777b7dbebf3f9fdfdfefe7ef70daf739ed4bdcf2bdec7b5e773d8f7bcad7bd676a9ef395ef69daf5bcec0bde55adeb3bd6779ceb7bccf5b9e7725e77a96f79dcb7bde653def62dcf5b9000000000000000000000000000000000000000000000000000000000000001ef63d6f5b1ee7b98779de46bdaf63dffff8fffedd7f6ffeb7fffb5ffdbfaedbfff57ffefbbf7dfd9effde6fefbf77f77febfaffddf9ffbef6fe7f6f7dff9c0000000000000000000000000000000b63dcf5b9e77accf5bd2e73deb71deb5bd667adcf3b96779ce97bcaf5bde75fffdb3f7efdbffdfad7efff6fdfbf36fb7fdd7cf7ebbeeff79f5ffb6fbdfcf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000caf7bd6679dab3bd6e59ded7ac6f7bde76bdab33ced79def4b8e76b5e37bda 125 0)) = true := by
  decide +kernel

private def blk3 : List ℕ := [439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466]
private lemma ok3 : (blk3.all (fun r => checkRow (powMod 20 2 (r + 62500) 10000000) (powMod 20 2 500 10000000) 439 r 0xeb53daf539ef78dcb7b56e6bdcb73de7cffbdfaffd7ef7fcfbfbf76feddfbfb67efddb7ffbe5afdff6dfbf7a6dfffc000000000000000000000000000000000000000000000000000000000000002deb63def7b1af6bd8779de47b9ee63c0000000000000000000000000000001bf7edddfdfae6fffe757bffbb3efdddd79d6e69caf7b5e773cad3bd6c79def6adce3b5ef73daf7b9e56bdcb63cec79f7ff5eff7fbd7ff7df9ffe6fd9ffe7efafbf77fadff3ffaffd7ff3fed7fbbf6d7ffbb6ddffcb7f7fe9bfddf6cfff7b58f39d8e7aded73daf699ee7b54f7bffebdefff6f77ffbbdbffdef5ffe7bcf7fdfe3feffb3f7fdf9bfeff8ff7fde7ffe7abff3fd5f9ffeacffff47fffe2bdef035ef7b9af43dcd7bdee60def735fbfaabfdfdfdfe54feff7f7f2abfbfbfef534677ade77ac6e3bdeb79dcd5bcedffbb7bfbdbbff7e7d7f7f7efefebe7feefdbcf7fcdff9ff69fdfbb7f2ffd3da77bde13bdef681ef7b4ec7bda77b8e000000000000000000000000000000000000000000000000000000000000000aa2a1ef7bd8f7bdec7bdef63def7b17777723777755ffffeafffff57ffffabaf3b9c97bdae2b9eb735af3b9af7bdc 125 0)) = true := by
  decide +kernel

private def blk4 : List ℕ := [467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499]
private lemma ok4 : (blk4.all (fun r => checkRow (powMod 20 2 (r + 62500) 10000000) (powMod 20 2 500 10000000) 467 r 0x1bfc3fddffffee0ffff77fff83bffffdfca9fefefeff557f7fbfbfaa9fdfdfed49dee7b5eb339af7b9ed7354f6bdee6f6efddf9f5edfdfbf3faf9fbff76f5f7a5ee6bdac73dcd7b9ef69dcf3b5e27bda7785ed3bde869def7b0ef7bda71bdef3adef79d6e03ceb7bde75bdef00dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f32deb79da65bcef7a4e77bd6b2bdebff7efdfb2d36ffdfbf7fefdb2db7efdef32d26594cb7bcef5bde77adef3bd6f6b9cb3adae5bdef72def7b96d73dc34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7f3f5f6fb7bbbddedf5fafcfeff7f7e37bd4f3bd2b79cef5b0ef78de773d6e3bde973deb5b9c77ac8f7bd6e7a9eb73cee4bde55adeb3bd6779ceb7bccf5b00000000000000000000000000000003ff79ff7faefdefdd7fbfe7bff7f6dfddffef7afff5ef7ffbbdbffcf79ffedfcfeffbe7fdff72ffbfe9dff7fcfbfefafb7ffd3fffdabfedff56ffff2fffb7f6fbfb39ffbcdddf7eeebfff577fefb9bd8f5bde67a5ee73d6f5b9ab73dc75bdea7b5ef33d2f6b9cd7adcd6b9ee7b4 125 0)) = true := by
  decide +kernel


set_option maxRecDepth 200000 in
private lemma hsplit : ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
    399, 400, 401, 407, 408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428,
    429, 430, 431, 432, 433, 434, 437, 438, 439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451,
    452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
    475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) =
    (([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407] ++ [408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438]) ++ [439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466]) ++ [467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] := by
  decide

/-- Surviving classes mod `62500` for `k % 500 ∈ [376..407]` (part 1 of 4). -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407] : List ℕ) →
  Nat.testBit 0xf9f7eddebf7eff7fff7fbf7ebddbf7c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bd6f43daf6b1cf73d8f7bdec79de76aff3ff579fffa8ffffc5fffe6afff3f59c0f7acef7bd077bdeb3bdc359def7feaaffff7f7fd53fbfffdfcabfefeffdcdd7fff7fbbbbbfdfffd7677feff7ffe7efffdbd7dfddfbbfbebdbfff7e7f7bfe7ffcffbcfefddff97fe9ffbbf7f3ffc36ffffd87fffedb8fff6dff1fb6ff7bde75bde03adef79d6f7bce80bde75b5ef3bdaf79ded7bcef6bde0005ef3bf3fffff9fffffcfffffe5555553ffffebfffff5fffffabbbbb93bbbbabffffddfdfcecfdfd757dfdb9bdfddddfffee00000000000000000000000000000007fbd97bfdfed97eff7edb7fbf7e9bdfad865bd6e7bdeb73ccb499ef7adcf7bf64b6dffb7feffdbff7fedffbff6db4de75b4ef7bda77bded3adae69ceb6b0e000000000000000000000000000000000000000000000000000000000000002635ed7b1eb7ad8779de47bdef63dcf77abff7f97dffbe9feffd5eff7faff7f00000000000000000000000000000005ee7ade773d4f6b96b3bdce5b5ea78dcff7e7f7f9f7fa7dfb9dfee5fef97efe76bcaf3b5ef789af71ced6bde74bdee ((k % 500 - 376) * 125 + k / 500 % 125) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- Surviving classes mod `62500` for `k % 500 ∈ [408..438]` (part 2 of 4). -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438] : List ℕ) →
  Nat.testBit 0x6bccf7a5e769dae1bded79cef6acef6ade65bd6f3b4cb79def49cef7ad657bc000000000000000000000000000000000000000000000000000000000000003ded33de7495cf7946d73da77bded3bd6f639e73b58f7bdaa7b9ed33daf6b9fbbffd7bdffe7bcfff7bd7ffbbdbffdbf9ff7fdceffbfe7f7fdf2ffbfe9f7fdf5ffbfdaeffdfc7f7feeb7fbff5fbfdfaff7f9ddffeee7fbfd76ff7fbbfdfedd7ebedeef777b7dbebf3f9fdfdfefe7ef70daf739ed4bdcf2bdec7b5e773d8f7bcad7bd676a9ef395ef69daf5bcec0bde55adeb3bd6779ceb7bccf5b9e7725e77a96f79dcb7bde653def62dcf5b9000000000000000000000000000000000000000000000000000000000000001ef63d6f5b1ee7b98779de46bdaf63dffff8fffedd7f6ffeb7fffb5ffdbfaedbfff57ffefbbf7dfd9effde6fefbf77f77febfaffddf9ffbef6fe7f6f7dff9c0000000000000000000000000000000b63dcf5b9e77accf5bd2e73deb71deb5bd667adcf3b96779ce97bcaf5bde75fffdb3f7efdbffdfad7efff6fdfbf36fb7fdd7cf7ebbeeff79f5ffb6fbdfcf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000caf7bd6679dab3bd6e59ded7ac6f7bde76bdab33ced79def4b8e76b5e37bda ((k % 500 - 408) * 125 + k / 500 % 125) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- Surviving classes mod `62500` for `k % 500 ∈ [439..466]` (part 3 of 4). -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466] : List ℕ) →
  Nat.testBit 0xeb53daf539ef78dcb7b56e6bdcb73de7cffbdfaffd7ef7fcfbfbf76feddfbfb67efddb7ffbe5afdff6dfbf7a6dfffc000000000000000000000000000000000000000000000000000000000000002deb63def7b1af6bd8779de47b9ee63c0000000000000000000000000000001bf7edddfdfae6fffe757bffbb3efdddd79d6e69caf7b5e773cad3bd6c79def6adce3b5ef73daf7b9e56bdcb63cec79f7ff5eff7fbd7ff7df9ffe6fd9ffe7efafbf77fadff3ffaffd7ff3fed7fbbf6d7ffbb6ddffcb7f7fe9bfddf6cfff7b58f39d8e7aded73daf699ee7b54f7bffebdefff6f77ffbbdbffdef5ffe7bcf7fdfe3feffb3f7fdf9bfeff8ff7fde7ffe7abff3fd5f9ffeacffff47fffe2bdef035ef7b9af43dcd7bdee60def735fbfaabfdfdfdfe54feff7f7f2abfbfbfef534677ade77ac6e3bdeb79dcd5bcedffbb7bfbdbbff7e7d7f7f7efefebe7feefdbcf7fcdff9ff69fdfbb7f2ffd3da77bde13bdef681ef7b4ec7bda77b8e000000000000000000000000000000000000000000000000000000000000000aa2a1ef7bd8f7bdec7bdef63def7b17777723777755ffffeafffff57ffffabaf3b9c97bdae2b9eb735af3b9af7bdc ((k % 500 - 439) * 125 + k / 500 % 125) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- Surviving classes mod `62500` for `k % 500 ∈ [467..499]` (part 4 of 4). -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) →
  Nat.testBit 0x1bfc3fddffffee0ffff77fff83bffffdfca9fefefeff557f7fbfbfaa9fdfdfed49dee7b5eb339af7b9ed7354f6bdee6f6efddf9f5edfdfbf3faf9fbff76f5f7a5ee6bdac73dcd7b9ef69dcf3b5e27bda7785ed3bde869def7b0ef7bda71bdef3adef79d6e03ceb7bde75bdef00dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f32deb79da65bcef7a4e77bd6b2bdebff7efdfb2d36ffdfbf7fefdb2db7efdef32d26594cb7bcef5bde77adef3bd6f6b9cb3adae5bdef72def7b96d73dc34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7f3f5f6fb7bbbddedf5fafcfeff7f7e37bd4f3bd2b79cef5b0ef78de773d6e3bde973deb5b9c77ac8f7bd6e7a9eb73cee4bde55adeb3bd6779ceb7bccf5b00000000000000000000000000000003ff79ff7faefdefdd7fbfe7bff7f6dfddffef7afff5ef7ffbbdbffcf79ffedfcfeffbe7fdff72ffbfe9dff7fcfbfefafb7ffd3fffdabfedff56ffff2fffb7f6fbfb39ffbcdddf7eeebfff577fefb9bd8f5bde67a5ee73d6f5b9ab73dc75bdea7b5ef33d2f6b9cd7adcd6b9ee7b4 ((k % 500 - 467) * 125 + k / 500 % 125) = true →
  0 ∈ Nat.digits 10 (2 ^ k)


set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007377_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 k hk hr
  let q := k / 500 % 125
  have hq : q < 125 := Nat.mod_lt _ (by decide)
  have hmod : k % 62500 = k % 500 + 500 * q := by
    dsimp [q]
    have ha := Nat.div_add_mod k 500
    have hb := Nat.div_add_mod (k / 500) 125
    omega
  have hpow0 : ∀ r, powMod 20 2 (r + 62500) 10000000 = 2 ^ (r + 500 * 0 + 62500) % 10000000 := by
    intro r
    rw [powMod_eq, Nat.mul_zero, Nat.add_zero]
  have hstep : powMod 20 2 500 10000000 = 2 ^ 500 % 10000000 := powMod_eq _ _ _ _
  by_cases hb1 : k % 500 ∈ ([376, 377, 378, 380, 381, 384, 385, 386, 387, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 407] : List ℕ)
  · have hok := List.all_eq_true.mp ok1 _ hb1
    rcases checkRow_sound (k % 500) _ 376 0xf9f7eddebf7eff7fff7fbf7ebddbf7c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bd6f43daf6b1cf73d8f7bdec79de76aff3ff579fffa8ffffc5fffe6afff3f59c0f7acef7bd077bdeb3bdc359def7feaaffff7f7fd53fbfffdfcabfefeffdcdd7fff7fbbbbbfdfffd7677feff7ffe7efffdbd7dfddfbbfbebdbfff7e7f7bfe7ffcffbcfefddff97fe9ffbbf7f3ffc36ffffd87fffedb8fff6dff1fb6ff7bde75bde03adef79d6f7bce80bde75b5ef3bdaf79ded7bcef6bde0005ef3bf3fffff9fffffcfffffe5555553ffffebfffff5fffffabbbbb93bbbbabffffddfdfcecfdfd757dfdb9bdfddddfffee00000000000000000000000000000007fbd97bfdfed97eff7edb7fbf7e9bdfad865bd6e7bdeb73ccb499ef7adcf7bf64b6dffb7feffdbff7fedffbff6db4de75b4ef7bda77bded3adae69ceb6b0e000000000000000000000000000000000000000000000000000000000000002635ed7b1eb7ad8779de47bdef63dcf77abff7f97dffbe9feffd5eff7faff7f00000000000000000000000000000005ee7ade773d4f6b96b3bdce5b5ea78dcff7e7f7f9f7fa7dfb9dfee5fef97efe76bcaf3b5ef789af71ced6bde74bdee 125 0 q _ hq (hpow0 _) hstep hok with hhz | hbit
    · exact settle k (k % 500 + 500 * q) hk hmod (by simpa [Nat.zero_add] using hhz)
    · rw [Nat.zero_add] at hbit; exact h1 k hk hb1 hbit
  · by_cases hb2 : k % 500 ∈ ([408, 409, 413, 414, 415, 416, 418, 419, 420, 421, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 437, 438] : List ℕ)
    · have hok := List.all_eq_true.mp ok2 _ hb2
      rcases checkRow_sound (k % 500) _ 408 0x6bccf7a5e769dae1bded79cef6acef6ade65bd6f3b4cb79def49cef7ad657bc000000000000000000000000000000000000000000000000000000000000003ded33de7495cf7946d73da77bded3bd6f639e73b58f7bdaa7b9ed33daf6b9fbbffd7bdffe7bcfff7bd7ffbbdbffdbf9ff7fdceffbfe7f7fdf2ffbfe9f7fdf5ffbfdaeffdfc7f7feeb7fbff5fbfdfaff7f9ddffeee7fbfd76ff7fbbfdfedd7ebedeef777b7dbebf3f9fdfdfefe7ef70daf739ed4bdcf2bdec7b5e773d8f7bcad7bd676a9ef395ef69daf5bcec0bde55adeb3bd6779ceb7bccf5b9e7725e77a96f79dcb7bde653def62dcf5b9000000000000000000000000000000000000000000000000000000000000001ef63d6f5b1ee7b98779de46bdaf63dffff8fffedd7f6ffeb7fffb5ffdbfaedbfff57ffefbbf7dfd9effde6fefbf77f77febfaffddf9ffbef6fe7f6f7dff9c0000000000000000000000000000000b63dcf5b9e77accf5bd2e73deb71deb5bd667adcf3b96779ce97bcaf5bde75fffdb3f7efdbffdfad7efff6fdfbf36fb7fdd7cf7ebbeeff79f5ffb6fbdfcf60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000caf7bd6679dab3bd6e59ded7ac6f7bde76bdab33ced79def4b8e76b5e37bda 125 0 q _ hq (hpow0 _) hstep hok with hhz | hbit
      · exact settle k (k % 500 + 500 * q) hk hmod (by simpa [Nat.zero_add] using hhz)
      · rw [Nat.zero_add] at hbit; exact h2 k hk hb2 hbit
    · by_cases hb3 : k % 500 ∈ ([439, 440, 441, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 461, 464, 465, 466] : List ℕ)
      · have hok := List.all_eq_true.mp ok3 _ hb3
        rcases checkRow_sound (k % 500) _ 439 0xeb53daf539ef78dcb7b56e6bdcb73de7cffbdfaffd7ef7fcfbfbf76feddfbfb67efddb7ffbe5afdff6dfbf7a6dfffc000000000000000000000000000000000000000000000000000000000000002deb63def7b1af6bd8779de47b9ee63c0000000000000000000000000000001bf7edddfdfae6fffe757bffbb3efdddd79d6e69caf7b5e773cad3bd6c79def6adce3b5ef73daf7b9e56bdcb63cec79f7ff5eff7fbd7ff7df9ffe6fd9ffe7efafbf77fadff3ffaffd7ff3fed7fbbf6d7ffbb6ddffcb7f7fe9bfddf6cfff7b58f39d8e7aded73daf699ee7b54f7bffebdefff6f77ffbbdbffdef5ffe7bcf7fdfe3feffb3f7fdf9bfeff8ff7fde7ffe7abff3fd5f9ffeacffff47fffe2bdef035ef7b9af43dcd7bdee60def735fbfaabfdfdfdfe54feff7f7f2abfbfbfef534677ade77ac6e3bdeb79dcd5bcedffbb7bfbdbbff7e7d7f7f7efefebe7feefdbcf7fcdff9ff69fdfbb7f2ffd3da77bde13bdef681ef7b4ec7bda77b8e000000000000000000000000000000000000000000000000000000000000000aa2a1ef7bd8f7bdec7bdef63def7b17777723777755ffffeafffff57ffffabaf3b9c97bdae2b9eb735af3b9af7bdc 125 0 q _ hq (hpow0 _) hstep hok with hhz | hbit
        · exact settle k (k % 500 + 500 * q) hk hmod (by simpa [Nat.zero_add] using hhz)
        · rw [Nat.zero_add] at hbit; exact h3 k hk hb3 hbit
      · have hb4 : k % 500 ∈ ([467, 468, 469, 470, 471, 472, 473, 475, 476, 477, 478, 484, 485, 486, 487, 493, 494, 495, 496, 497, 498, 499] : List ℕ) := by
          have hmem := hr
          rw [hsplit] at hmem
          rcases List.mem_append.mp hmem with h123 | h4m
          · rcases List.mem_append.mp h123 with h12 | h3m
            · rcases List.mem_append.mp h12 with h1m | h2m
              · exact absurd h1m hb1
              · exact absurd h2m hb2
            · exact absurd h3m hb3
          · exact h4m
        have hok := List.all_eq_true.mp ok4 _ hb4
        rcases checkRow_sound (k % 500) _ 467 0x1bfc3fddffffee0ffff77fff83bffffdfca9fefefeff557f7fbfbfaa9fdfdfed49dee7b5eb339af7b9ed7354f6bdee6f6efddf9f5edfdfbf3faf9fbff76f5f7a5ee6bdac73dcd7b9ef69dcf3b5e27bda7785ed3bde869def7b0ef7bda71bdef3adef79d6e03ceb7bde75bdef00dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f32deb79da65bcef7a4e77bd6b2bdebff7efdfb2d36ffdfbf7fefdb2db7efdef32d26594cb7bcef5bde77adef3bd6f6b9cb3adae5bdef72def7b96d73dc34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7f3f5f6fb7bbbddedf5fafcfeff7f7e37bd4f3bd2b79cef5b0ef78de773d6e3bde973deb5b9c77ac8f7bd6e7a9eb73cee4bde55adeb3bd6779ceb7bccf5b00000000000000000000000000000003ff79ff7faefdefdd7fbfe7bff7f6dfddffef7afff5ef7ffbbdbffcf79ffedfcfeffbe7fdff72ffbfe9dff7fcfbfefafb7ffd3fffdabfedff56ffff2fffb7f6fbfb39ffbcdddf7eeebfff577fefb9bd8f5bde67a5ee73d6f5b9ab73dc75bdea7b5ef33d2f6b9cd7adcd6b9ee7b4 125 0 q _ hq (hpow0 _) hstep hok with hhz | hbit
        · exact settle k (k % 500 + 500 * q) hk hmod (by simpa [Nat.zero_add] using hhz)
        · rw [Nat.zero_add] at hbit; exact h4 k hk hb4 hbit

end OMA.R_oeis_a007377_R1_H2_R1_H4_R1
