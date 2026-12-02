import OMAReductions.R_oeis_a007377_R1_H2_R1

/-!
# Reduction of `oeis-a007377.R1.H2.R1.H2` modulo `4 * 5^6 = 62500`

Since `2 ^ 62500 ≡ 1 [MOD 5^7]` (`5^7 = 78125`) and `2^7 = 128 ∣ 2^k` for `k > 10^9`, the lowest
seven decimal digits of `2^k` depend only on `k % 62500`. Lifting the 91 classes modulo `500` in
`oeis-a007377.R1.H2.R1.H2` by `125` (`11,375` sub-classes modulo `62500`) settles `3,090` classes
directly via a zero among the lowest seven decimal digits (27.165% elimination),
leaving `8285` surviving classes partitioned into four `Nat.testBit` bitmask hypotheses `H1..H4`.
-/

namespace OMA.R_oeis_a007377_R1_H2_R1_H2_R1

private lemma lift5 {P M : ℕ} (h : 2 ^ P ≡ 1 [MOD M]) (h5 : 5 ∣ M) :
    2 ^ (5 * P) ≡ 1 [MOD 5 * M] := by
  have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h1).mp h.symm
  have ha : 2 ^ P = 1 + M * c := by omega
  obtain ⟨u, rfl⟩ := h5
  have e : 2 ^ (5 * P) = 1 + (5 * (5 * u)) * (c + 2 * (5 * u) * c ^ 2 +
      2 * (5 * u) ^ 2 * c ^ 3 + (5 * u) ^ 3 * c ^ 4 + u * (5 * u) ^ 3 * c ^ 5) := by
    rw [show 5 * P = P * 5 by ring, pow_mul, ha]
    ring
  rw [e]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).add_left 1

private lemma per7 : 2 ^ 62500 ≡ 1 [MOD 78125] := by
  have p4 : 2 ^ 500 ≡ 1 [MOD 625] := OMA.R_oeis_a007377_R1_H2_R1.pow_period
  have p5 : 2 ^ 2500 ≡ 1 [MOD 3125] := by
    simpa only [show 5 * 500 = 2500 by decide, show 5 * 625 = 3125 by decide] using
      lift5 p4 (by decide : 5 ∣ 625)
  have p6 : 2 ^ 12500 ≡ 1 [MOD 15625] := by
    simpa only [show 5 * 2500 = 12500 by decide, show 5 * 3125 = 15625 by decide] using
      lift5 p5 (by decide : 5 ∣ 3125)
  simpa only [show 5 * 12500 = 62500 by decide, show 5 * 15625 = 78125 by decide] using
    lift5 p6 (by decide : 5 ∣ 15625)

private def binPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, e, m =>
    if e == 0 then 1 % m
    else
      let h := binPow2 f (e / 2) m
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (sq * 2) % m

private lemma binPow2_eq : ∀ f e m : ℕ, e < 2 ^ f → 1 < m → binPow2 f e m = 2 ^ e % m
  | 0, e, m, he, hm => by
    have he0 : e = 0 := by simp at he; exact he
    subst he0
    simp [binPow2, Nat.mod_eq_of_lt hm]
  | f + 1, e, m, he, hm => by
    dsimp [binPow2]
    by_cases h0 : (e == 0) = true
    · rw [if_pos h0]
      have he0 : e = 0 := beq_iff_eq.mp h0
      subst he0
      simp [Nat.mod_eq_of_lt hm]
    · rw [if_neg h0]
      have hdiv : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      have ih := binPow2_eq f (e / 2) m hdiv hm
      rw [ih]
      have hsq : ((2 ^ (e / 2) % m) * (2 ^ (e / 2) % m)) % m = 2 ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by ring]
      by_cases hev : (e % 2 == 0) = true
      · rw [if_pos hev, hsq]
        have hm0 : e % 2 = 0 := beq_iff_eq.mp hev
        rw [show 2 * (e / 2) = e by omega]
      · rw [if_neg hev, hsq]
        have hm1 : e % 2 = 1 := by
          have : e % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def tail7 (r : ℕ) : ℕ :=
  (((binPow2 17 r 78125) * 55542) % 78125) * 128

private def hasZero7 (v : ℕ) : Bool :=
  (List.range 7).any fun i => decide (v / 10 ^ i % 10 = 0)

private lemma tail7_modEq (k : ℕ) (hk : 62500 ≤ k) :
    2 ^ k ≡ tail7 (k % 62500) [MOD 10 ^ 7] := by
  let r := k % 62500
  have hrlt : r < 2 ^ 17 := (Nat.mod_lt _ (by decide)).trans (by decide)
  have hpow5 : 2 ^ k ≡ 2 ^ r [MOD 78125] := by
    obtain ⟨m, hm⟩ : ∃ m, k = r + 62500 * m := ⟨k / 62500, by dsimp [r]; omega⟩
    have hpm : (2 ^ 62500) ^ m ≡ 1 ^ m [MOD 78125] := per7.pow m
    rw [one_pow] at hpm
    have hmul := hpm.mul_left (2 ^ r)
    rw [hm, pow_add, pow_mul]
    simpa [mul_one] using hmul
  have htail5 : tail7 r ≡ 2 ^ r [MOD 78125] := by
    unfold tail7
    rw [binPow2_eq 17 r 78125 hrlt (by decide)]
    have hinv : 55542 * 128 ≡ 1 [MOD 78125] := by decide
    calc
      ((2 ^ r % 78125 * 55542) % 78125) * 128 ≡ (2 ^ r % 78125 * 55542) * 128 [MOD 78125] :=
        (Nat.mod_modEq _ _).mul_right _
      _ = (2 ^ r % 78125) * (55542 * 128) := by ring
      _ ≡ (2 ^ r % 78125) * 1 [MOD 78125] := hinv.mul_left _
      _ ≡ 2 ^ r [MOD 78125] := by simpa only [mul_one] using Nat.mod_modEq _ _
  have h5 := hpow5.trans htail5.symm
  have hk7 : 7 ≤ k := by omega
  have h2k : 128 ∣ 2 ^ k := by
    rw [show (128 : ℕ) = 2 ^ 7 by decide]
    exact Nat.pow_dvd_pow 2 hk7
  have h2t : 128 ∣ tail7 r := dvd_mul_left _ _
  have h2 := (Nat.modEq_zero_iff_dvd.mpr h2k).trans (Nat.modEq_zero_iff_dvd.mpr h2t).symm
  have hcop : Nat.Coprime 128 78125 := by decide
  have h10 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  rwa [show 128 * 78125 = 10 ^ 7 by decide] at h10

private lemma digit_mod7 (x i : ℕ) (hi : i < 7) : x / 10 ^ i % 10 = x % 10 ^ 7 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 7 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 7),
    Nat.mod_mod_of_dvd x hd]

private lemma settle_hasZero7 (k : ℕ) (hk : 10 ^ 9 < k)
    (hz : hasZero7 (tail7 (k % 62500)) = true) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  unfold hasZero7 at hz
  rw [List.any_eq_true] at hz
  obtain ⟨i, hi, heq⟩ := hz
  have hi7 : i < 7 := List.mem_range.mp hi
  have hdig0 : tail7 (k % 62500) / 10 ^ i % 10 = 0 := of_decide_eq_true heq
  have htail_lt : tail7 (k % 62500) < 10 ^ 7 := by
    unfold tail7
    rw [show (10 ^ 7 : ℕ) = 78125 * 128 by decide]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)
  have hmod := tail7_modEq k (by omega)
  have hmod' : 2 ^ k % 10 ^ 7 = tail7 (k % 62500) := by
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt htail_lt] at hmod
  apply OMA.R_oeis_a007377_R1_H2_R1.zero_digit i (2 ^ k)
  · calc 10 ^ (i + 1) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ 24 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [digit_mod7 _ i hi7, hmod']
    exact hdig0

private theorem chk_0 :
    ∀ c ∈ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164] : List ℕ), ∀ q ∈ List.range 125,
      (0x1e77b96e79d8b7bde64bdeb72def7a94000000000000000000000000000000000000000000000000000000000000006b7ade37bdef0bdaf68de779c6e7b9e15b9ef0bdef595ef7b4af3b5e53bdcf2e7fffe75fbffbb7efddddfbf6effefd7b776f9fbfbfdf9f5eedebe7f7f7f7ebd6b33ce979d6e59caf7ade77bd6f3b5e7799af63ce97bce76bdee3b5af78dbf5fecffb5f6efdf5b7eeff5bfe7fe5fb92f79dca7bd665b9ef52def7b16f3bfdd7defef3e7bf3df5ffaefb7fdb7dddce3bdaf79ded39cef6ad677b5ad3bd9ef1dff7f8ffbfec7dff7e2ffbfe1fdfbd4e7bdea3bdef13def1a9ef4bd4f63eeeffff7707ffbbbfffc1dfffeeeff0d6f7b9eb7a88f5bdee7a54f73d6f7b8ac6bdcf6bdcc595ef73dab3b9ed7bdc763d6f3b5ef69cae7aced5bde569def38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077bde37bdef1154550def7bc6f7bde37bdef53def7a8ee6ac4e6acea7bdef52def6acef7bd677b5e333d6f595e772c000000000000000000000000000000035ef7392f7b9ed32dcf6bda67b5ef537bf7efd969b7fefdfbff7ed96dbf7effdeb7bcef5bde77adef3bd6d30da25b4 : ℕ).testBit ((c - 135) * 125 + q) = true ∨
        hasZero7 (tail7 (c + 500 * q)) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ c ∈ ([165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195] : List ℕ), ∀ q ∈ List.range 125,
      (0x7b0ef53de77ade73bc6f78deb4bced5b7fffe1bffff6c3fffb6fc7fdb7ff8ed73def6b9ef7b00f7bdae7bded73c076fbffbffdffc000ffefff7ff7ffbffbff1fffff8aaaaa87ffffe3fffff1ffffd4d59dc859dcd53def7a9ef7bd4f7bdebefefcdefefeefffff77f7f7b3f7f7d00000000000000000000000000000006dbf7fbf6dbfdfff4defffef65fff7fa6dfbff7efdffb65a6fdfbf7fefdfb6cf6bdcf7b4ca6992d33ded7b9ef6bdcfefbe6befbeb3efbedbffffedfffff6d800000000000000000000000000000000000000000000000000000000000001af6bc6f5bd633bcef1bdef789ee7b86d7b9e87aded52de77a9e77bd4f7bdca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ffe9fbfdfefcbfff5effebbf75ffdebffcdfdfbf7f67ffaef7fddffbbfef7fefe6fdfdfb3fbff5b7fefedfdffb6bf77faef9efdd7dbfe7bef7f6df5ffbcef6ad677b1ce3bda739ded6b4ef6bde3feffa37fdff1effbf8fdff7c7fbfee1def695ef6bcab7bde17bdcb2bccf794ef5a4ee7bd675bdea3bde759dae7ace772d6d7b9eb3bd4f53dee78ded7396f000000000000000000000000000000000000000000000000000000000000000fddbfb77efed9ff7be5ffafd6ff9f7b : ℕ).testBit ((c - 165) * 125 + q) = true ∨
        hasZero7 (tail7 (c + 500 * q)) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ c ∈ ([196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233] : List ℕ), ∀ q ∈ List.range 125,
      (0x3bdfbcffdfdd7fdfedbfdff5dfdff9effebde7ff3debffbdedffddeeffedef77fdfe3fbfef17fdff0fbfefc7fdff639ed7a9ed7ad477ade27bde753dcf7a9dfedd5fbfceefff7737dfebb3fbfdddef6b8ed7a5e77bdaf1bced799ed6ace7ff7cbfff3fdfdfdfe7ffe9f7fe77fb9ffee9fffd7efebfbf5fffcbbff5efdebbff67fdeeb7fcdfdbbf7f65ffaef6fdbdcb3b9ee5b5ee72ded7b96b7b5c37a00000000000000000000000000000000000000000000000000000000000000373dc33bcef1b5ed78def7bc6f5bd62600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fbb7e7fcfbd7fafd7bef7cfdbfb77eead8f739e57b8ed6bd8f7b5ee5bdab73d6e7b96f5b9c36bdee59daf72def6b979fdffb6ffdfcf7fbfeebf7bf5dff7fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e76b9af7b9c56bdee4b9e7735ef5b9fffdf9f7eedebf7f7f7f7ebdbbf7cfdfeff7eff7ebd7bb7cf9f9f6eddebf7e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de379de71adeb785ed7b46e7b9e37bdee2bdef395ef1bcaf4bde563def23de00000000000000000000000000000003dee7a8af73d6f7b9437bdcf5bcaa7afeff5cdd7fbf7fbb9bbfdfefd76777eece7ad6e7bde971dcf5b9eb7ad8f3bd6 : ℕ).testBit ((c - 196) * 125 + q) = true ∨
        hasZero7 (tail7 (c + 500 * q)) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ c ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ), ∀ q ∈ List.range 125,
      (0x1dfbf6eedfbf7f7fff3ebdfbd7cfffef6efdebf7fff7fbfffbf5efddbe7efcf9ffef7ebffebf7bffcfbf3fecdff3f7d7dfbb7d6ff9bfd7fe9ff9ff6bfddfb6ef7b5a73bdcd3acef61deb7b4ef6ada75bdaf38dce78d6f7bcab79de65bd6f7adee39c6f72d6b7b9ad5bdce72dee7bc6f3bce35bd6f0bdaf68dcf73c6f7bc00000000000000000000000000000009def7acef0bd677bdeb03def59def60cef7b5e77a8af3bded7954f6bcef7b0a6ebfdfbfddcddfeff7ebb3bbf7fbfd72d4f7b56e6bcea72def5b9ed78dcf7bf79effbbff3ffd3fbf7efe5ffe7feeffffb7fc7fdbfff8edfffff0fffffb71c00000000000000000000000000000000000000000000000000000000000000555547fffff3fffff9fffffcfffffe2bbbbb13bbbbabffffd5ffffeafffff55dcf5aced79d475bde939dcf59def7acdefedf7e5ffe9fbedfdedffeefeefff7eff6dbf7fbf4dbfdfef4deff7ef65fadef3b5ef79da65b4ed7bde76bdeb2936d96dbffeffdfff7fefffbff7ffdb69bee9efbef2efbefb7ffffdbffffedf7 : ℕ).testBit ((c - 234) * 125 + q) = true ∨
        hasZero7 (tail7 (c + 500 * q)) = true := by
  decide +kernel

private theorem split_91 :
    ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164, 165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ) =
      ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164] ++ [165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195]) ++
      ([196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233] ++ [234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258]) := by
  rfl

/-- Group 1 of 4 (`23` mod-500 classes lifted mod `62500`). -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([135, 136, 137, 139, 140, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 164] : List ℕ) →
    (0x1e77b96e79d8b7bde64bdeb72def7a94000000000000000000000000000000000000000000000000000000000000006b7ade37bdef0bdaf68de779c6e7b9e15b9ef0bdef595ef7b4af3b5e53bdcf2e7fffe75fbffbb7efddddfbf6effefd7b776f9fbfbfdf9f5eedebe7f7f7f7ebd6b33ce979d6e59caf7ade77bd6f3b5e7799af63ce97bce76bdee3b5af78dbf5fecffb5f6efdf5b7eeff5bfe7fe5fb92f79dca7bd665b9ef52def7b16f3bfdd7defef3e7bf3df5ffaefb7fdb7dddce3bdaf79ded39cef6ad677b5ad3bd9ef1dff7f8ffbfec7dff7e2ffbfe1fdfbd4e7bdea3bdef13def1a9ef4bd4f63eeeffff7707ffbbbfffc1dfffeeeff0d6f7b9eb7a88f5bdee7a54f73d6f7b8ac6bdcf6bdcc595ef73dab3b9ed7bdc763d6f3b5ef69cae7aced5bde569def38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077bde37bdef1154550def7bc6f7bde37bdef53def7a8ee6ac4e6acea7bdef52def6acef7bd677b5e333d6f595e772c000000000000000000000000000000035ef7392f7b9ed32dcf6bda67b5ef537bf7efd969b7fefdfbff7ed96dbf7effdeb7bcef5bde77adef3bd6d30da25b4 : ℕ).testBit ((k % 500 - 135) * 125 + k / 500 % 125) = true →
    0 ∈ Nat.digits 10 (2 ^ k)

/-- Group 2 of 4 (`23` mod-500 classes lifted mod `62500`). -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([165, 168, 169, 170, 171, 172, 173, 174, 175, 176, 180, 181, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195] : List ℕ) →
    (0x7b0ef53de77ade73bc6f78deb4bced5b7fffe1bffff6c3fffb6fc7fdb7ff8ed73def6b9ef7b00f7bdae7bded73c076fbffbffdffc000ffefff7ff7ffbffbff1fffff8aaaaa87ffffe3fffff1ffffd4d59dc859dcd53def7a9ef7bd4f7bdebefefcdefefeefffff77f7f7b3f7f7d00000000000000000000000000000006dbf7fbf6dbfdfff4defffef65fff7fa6dfbff7efdffb65a6fdfbf7fefdfb6cf6bdcf7b4ca6992d33ded7b9ef6bdcfefbe6befbeb3efbedbffffedfffff6d800000000000000000000000000000000000000000000000000000000000001af6bc6f5bd633bcef1bdef789ee7b86d7b9e87aded52de77a9e77bd4f7bdca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ffe9fbfdfefcbfff5effebbf75ffdebffcdfdfbf7f67ffaef7fddffbbfef7fefe6fdfdfb3fbff5b7fefedfdffb6bf77faef9efdd7dbfe7bef7f6df5ffbcef6ad677b1ce3bda739ded6b4ef6bde3feffa37fdff1effbf8fdff7c7fbfee1def695ef6bcab7bde17bdcb2bccf794ef5a4ee7bd675bdea3bde759dae7ace772d6d7b9eb3bd4f53dee78ded7396f000000000000000000000000000000000000000000000000000000000000000fddbfb77efed9ff7be5ffafd6ff9f7b : ℕ).testBit ((k % 500 - 165) * 125 + k / 500 % 125) = true →
    0 ∈ Nat.digits 10 (2 ^ k)

/-- Group 3 of 4 (`23` mod-500 classes lifted mod `62500`). -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([196, 197, 198, 200, 201, 207, 208, 209, 213, 214, 215, 216, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233] : List ℕ) →
    (0x3bdfbcffdfdd7fdfedbfdff5dfdff9effebde7ff3debffbdedffddeeffedef77fdfe3fbfef17fdff0fbfefc7fdff639ed7a9ed7ad477ade27bde753dcf7a9dfedd5fbfceefff7737dfebb3fbfdddef6b8ed7a5e77bdaf1bced799ed6ace7ff7cbfff3fdfdfdfe7ffe9f7fe77fb9ffee9fffd7efebfbf5fffcbbff5efdebbff67fdeeb7fcdfdbbf7f65ffaef6fdbdcb3b9ee5b5ee72ded7b96b7b5c37a00000000000000000000000000000000000000000000000000000000000000373dc33bcef1b5ed78def7bc6f5bd62600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fbb7e7fcfbd7fafd7bef7cfdbfb77eead8f739e57b8ed6bd8f7b5ee5bdab73d6e7b96f5b9c36bdee59daf72def6b979fdffb6ffdfcf7fbfeebf7bf5dff7fa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e76b9af7b9c56bdee4b9e7735ef5b9fffdf9f7eedebf7f7f7f7ebdbbf7cfdfeff7eff7ebd7bb7cf9f9f6eddebf7e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de379de71adeb785ed7b46e7b9e37bdee2bdef395ef1bcaf4bde563def23de00000000000000000000000000000003dee7a8af73d6f7b9437bdcf5bcaa7afeff5cdd7fbf7fbb9bbfdfefd76777eece7ad6e7bde971dcf5b9eb7ad8f3bd6 : ℕ).testBit ((k % 500 - 196) * 125 + k / 500 % 125) = true →
    0 ∈ Nat.digits 10 (2 ^ k)

/-- Group 4 of 4 (`22` mod-500 classes lifted mod `62500`). -/
def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → k % 500 ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 244, 245, 246, 247, 248, 249, 251, 252, 253, 254, 255, 256, 257, 258] : List ℕ) →
    (0x1dfbf6eedfbf7f7fff3ebdfbd7cfffef6efdebf7fff7fbfffbf5efddbe7efcf9ffef7ebffebf7bffcfbf3fecdff3f7d7dfbb7d6ff9bfd7fe9ff9ff6bfddfb6ef7b5a73bdcd3acef61deb7b4ef6ada75bdaf38dce78d6f7bcab79de65bd6f7adee39c6f72d6b7b9ad5bdce72dee7bc6f3bce35bd6f0bdaf68dcf73c6f7bc00000000000000000000000000000009def7acef0bd677bdeb03def59def60cef7b5e77a8af3bded7954f6bcef7b0a6ebfdfbfddcddfeff7ebb3bbf7fbfd72d4f7b56e6bcea72def5b9ed78dcf7bf79effbbff3ffd3fbf7efe5ffe7feeffffb7fc7fdbfff8edfffff0fffffb71c00000000000000000000000000000000000000000000000000000000000000555547fffff3fffff9fffffcfffffe2bbbbb13bbbbabffffd5ffffeafffff55dcf5aced79d475bde939dcf59def7acdefedf7e5ffe9fbedfdedffeefeefff7eff6dbf7fbf4dbfdfef4deff7ef65fadef3b5ef79da65b4ed7bde76bdeb2936d96dbffeffdfff7fefffbff7ffdb69bee9efbef2efbefb7ffffdbffffedf7 : ℕ).testBit ((k % 500 - 234) * 125 + k / 500 % 125) = true →
    0 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007377_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk hr
  have hdiv : k % 62500 = k % 500 + 500 * (k / 500 % 125) := by omega
  have hq : k / 500 % 125 ∈ List.range 125 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [split_91] at hr
  simp only [List.mem_append] at hr
  rcases hr with (hc | hc) | (hc | hc)
  · rcases chk_0 (k % 500) hc (k / 500 % 125) hq with hm | hz
    · exact h1 k hk hc hm
    · rw [← hdiv] at hz
      exact settle_hasZero7 k hk hz
  · rcases chk_1 (k % 500) hc (k / 500 % 125) hq with hm | hz
    · exact h2 k hk hc hm
    · rw [← hdiv] at hz
      exact settle_hasZero7 k hk hz
  · rcases chk_2 (k % 500) hc (k / 500 % 125) hq with hm | hz
    · exact h3 k hk hc hm
    · rw [← hdiv] at hz
      exact settle_hasZero7 k hk hz
  · rcases chk_3 (k % 500) hc (k / 500 % 125) hq with hm | hz
    · exact h4 k hk hc hm
    · rw [← hdiv] at hz
      exact settle_hasZero7 k hk hz

end OMA.R_oeis_a007377_R1_H2_R1_H2_R1
