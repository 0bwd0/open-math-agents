import OMAReductions.R_oeis_a007377_R1_H2_R1

/-!
Reduction oeis-a007377.R1.H2.R1.H3.R1 of step H3 of oeis-a007377.R1.H2.R1
(A007377, 91 residue classes modulo 500 for k > 10^9).

Lifting the period from 500 = 4 * 5^3 to 62500 = 4 * 5^6 determines the lowest 7 decimal digits
of 2^k via 2^k mod 10^7 = 2^(k % 62500 + 62500) mod 10^7 for k > 10^9. Checking all
91 * 125 = 11375 classes modulo 62500 in the kernel eliminates 3020 classes (26.55%) having a zero
among the lowest 7 digits and partitions the 8355 surviving classes across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a007377_R1_H2_R1_H3_R1

def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 259 ≤ k % 500 → k % 500 ≤ 287 →
  (0x1c007fe7217ff73f03f0f1c09c7c0044ffde7e31fff3f1bfc31c0de1dce0606787e33c783f18fee938ddfdcec0fcfe70373fc1d1bff9878c0fbcfc67f060e34e7f30188fe1f8dfcfcfc63ffa6037ef73f0b03f9c09cf80bc6bdfe7e01bf83f0bdfb8f88f91ce06e3f87e27c7f3f18bff9f85fe18f84fce8703031c3f1b03c1f0c7ffcec60e660637e7f381b9f20c8dfff83c61fde7c03ff3271bf3f9c0dcff0d86fffe7e319fd301bf3b1f0d81e4e06e7c07e357f70e00de79b85bbdcfc4fcbe70341bc3f10ffe9f8c7ffcf06f80c5c37e77381819c1e0df1e07c23fee7e277e7381bf3f9c0ccdf0746f7fe1030fef3f19ff9938df17ce06e7f87e37ff827007de980d7bdcfc600de30372003f1afff9f806ffcfc2ffe86e27e5f381b87e1f81fffcfc63ff67e33f863e1bf3b840c00f0dc6f8807e31fff3f1bbfb9d8d98fce06e7f83a14fff0f107871f8cffc49c6fcfe70373fc3b1bcff9f8c7f84006fdee763607f381b9f01f807ffcec034fe7e17fd73f1392f900dc7f0fc4fffe7e31cff1f1b3c01f0d781ce0006787e37c783718fff9f8ddfdcec6fcfe70373fc1d1bfff878c3fbcbc67be64a37e73380b9e60f89fffcf463ff860370f73f1b03f9c0d8f80fc6bf3e7 : ℕ).testBit (k % 500 - 259 + 29 * (k / 500 % 125)) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 289 ≤ k % 500 → k % 500 ≤ 318 →
  (0x2f1c1cfebc7071f6f1019ffac406fc200c103b3c700f82f1c007fa0707ffaf1017f330407f7e1001bde9430707ef1c1fff38407bcec0c19ffbc707ffaf100c7fbc707fde8001f83b0607dfcf1c1ffe1c70717ef1c1c7fbc407fcac1c1feea4705ffaf1c043db8507cfef101ff080707cecf000fe0bc7001f801c1fffbc405fcec1c1fffb40069fa71c1c7fbc003fbce101ee3b03063bab1c1fceb870713ef1c1f870c00700ec001bffbc7067f8f1c105f8c7001fad101ff3b0707fbaf1c1ffebc7071f6f141fffbc407fc001c1f3b30703f82f1c007fa0707ffe7100733b0707ff6d001bfe9c7071fe91c1fff38007bc2c0c19ffbc707ff8f1c1c7fbc705fd6b00078380607ffef0c1ffe3c707172f1c1c5fbc407e4ec1c1e0ebc507ff2f1c1c7d3c107ffee100ef080707ce071c0fe0bc7001ee8141c7fbc405fc681c1dffb4006fea71c187fbc706fe0e1010f3301006eef1c1ffe8c7071e6c181ff7ac007e0ec181ff7bc707fc0f041c57bc7071cef101ff3b0603f80f1c1fe6b87071867141fe7bc007f0201c1f033c703c02818007fa0707ffef1017f3b0705ffed0003fe1c7071fef1c1fff004079cec0c19ffb8707ffaf1c1c7fbc707bdeb001f83b0607ffef180fbe3c70707ef0c1c7f3c4077ce41c1fee : ℕ).testBit (k % 500 - 289 + 30 * (k / 500 % 125)) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 319 ≤ k % 500 → k % 500 ≤ 348 →
  (0x3e7e0f01f9be009fe783f2789fec083279ae23d9defc13c7f3827f9e0fc87e7fbf26c1debc9be7fbc0759f0e09e0783927f9ce7c9b27f0727f9fefc1fe7fb827f9e0fc87e7f390600fe389fc1fbf04f1fee01fe003227e9fedc9b23f0727f9c2bc1fe0f8026f9e0fc8ce39bf20c9e6bc0c6073904f1e6e09de383725f9febc9801daf20e9fef01de3c382781e0fc92e039f26c9fc309fe3dbe07f9dee09e6183f27f9fe041823fae23f87efc1fe4fb807f900cc9fa7f9d06c9fe9c9f05eaf07e1be009fc782327b9fefc83241af20d9defc13c7fb827f9c0f09765fbe26c1febc1be7bbc0679f0c08e0482f27f9ce7c9b27f0f27f9fefc1fa5fb827f9e07c1fe7fb90608feb89fe07bb0779fee003e40032709defc9b27fa72579fab01fe6f802739e0fc9ae6fbf00c9e6ac8f677bf0481fe809f8783f25f1fefc9b07fad26b9fef01de60380781e0fc9fe739b20c9c03c9fe7fb707f9fe2097e783f27f9fee01822fae26f870fc1fe7f9807c900cc1fa7cbf22c9fe9c9fe7eaf07f9b0009fe603f27b9fefc83278af23d9defc03c7fb827f9e0fc97e7fbf24c1febc9be6ea00779f0e0980783f27e1c87c9907f0f27f1fe7c0ce7eb807f9e0fc9de63b90608f8809e61f8f07f9eee01fe403327e9fefc9a27ba707 : ℕ).testBit (k % 500 - 319 + 30 * (k / 500 % 125)) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

def H4 : Prop := ∀ k : ℕ, 10 ^ 9 < k → 349 ≤ k % 500 → k % 500 ≤ 375 →
  (0x7be8c3907f3e07e7e7fffdfc0ff8a18f7bf07073f0fe7bfe1e487cfbf99fdf5f3fd7cfe3efe1fc1cf9bf9bffd4f33efea6780d0c061f8279fbff1f3fe7ef8477f87cffd7bf8faf87f1dffe387c9edfccfe7af9ffbf7f1f720e67fcfdbcffffbf807835e1e71ece1ef81fc86f43c91fff5f33ffebe3feddfc757c3f1b9fe713fffa9e67cfc0cfe1b9f0c3f87f3fff03e78ffdf0cfbf0e879af7f135f0fe7fffdfcf9ffbd99e0f5f3df268e3ee41fcbf9fbf9dffd7f03fe6be3defd9c3dfc0f9e7f879033fefe67ff860efdfbf8fbf867371fefe7fff53ccfbe2993c373e187f0f877ffc7c7fffbe19ff01f3fe1ef63c321fcdff7bb9f3ef0e33f9ebe7f0fdfc7dc81f9ff3f7f0fffefe07fcd7c7bdcb307bb8793dff0f247ffddccffba79f7bf7f1f7f0fe6e7fdfcfe78a699f7f533f86e3c00c61fcffef8d9ffff3c33ffc2e7febdbc7d3c3f9ffff7f207fefe64f2d7cffdfbf8f8107f3fe7afe7ffdde00ff9af887bf670f7f0fe7bfc1048fff3f99eff5f3ff7e781efe1fcc0c7bf9f7cc0f130dea67f09cf861fc3f9ff7f1e3fff0c063ff87cffd7bf8faf87f3fc6efe7cffdfc0fe7af1ffb : ℕ).testBit (k % 500 - 349 + 27 * (k / 500 % 125)) = true →
  0 ∈ Nat.digits 10 (2 ^ k)

section Helpers

private def M1 : ℕ := 0x1c007fe7217ff73f03f0f1c09c7c0044ffde7e31fff3f1bfc31c0de1dce0606787e33c783f18fee938ddfdcec0fcfe70373fc1d1bff9878c0fbcfc67f060e34e7f30188fe1f8dfcfcfc63ffa6037ef73f0b03f9c09cf80bc6bdfe7e01bf83f0bdfb8f88f91ce06e3f87e27c7f3f18bff9f85fe18f84fce8703031c3f1b03c1f0c7ffcec60e660637e7f381b9f20c8dfff83c61fde7c03ff3271bf3f9c0dcff0d86fffe7e319fd301bf3b1f0d81e4e06e7c07e357f70e00de79b85bbdcfc4fcbe70341bc3f10ffe9f8c7ffcf06f80c5c37e77381819c1e0df1e07c23fee7e277e7381bf3f9c0ccdf0746f7fe1030fef3f19ff9938df17ce06e7f87e37ff827007de980d7bdcfc600de30372003f1afff9f806ffcfc2ffe86e27e5f381b87e1f81fffcfc63ff67e33f863e1bf3b840c00f0dc6f8807e31fff3f1bbfb9d8d98fce06e7f83a14fff0f107871f8cffc49c6fcfe70373fc3b1bcff9f8c7f84006fdee763607f381b9f01f807ffcec034fe7e17fd73f1392f900dc7f0fc4fffe7e31cff1f1b3c01f0d781ce0006787e37c783718fff9f8ddfdcec6fcfe70373fc1d1bfff878c3fbcbc67be64a37e73380b9e60f89fffcf463ff860370f73f1b03f9c0d8f80fc6bf3e7
private def M2 : ℕ := 0x2f1c1cfebc7071f6f1019ffac406fc200c103b3c700f82f1c007fa0707ffaf1017f330407f7e1001bde9430707ef1c1fff38407bcec0c19ffbc707ffaf100c7fbc707fde8001f83b0607dfcf1c1ffe1c70717ef1c1c7fbc407fcac1c1feea4705ffaf1c043db8507cfef101ff080707cecf000fe0bc7001f801c1fffbc405fcec1c1fffb40069fa71c1c7fbc003fbce101ee3b03063bab1c1fceb870713ef1c1f870c00700ec001bffbc7067f8f1c105f8c7001fad101ff3b0707fbaf1c1ffebc7071f6f141fffbc407fc001c1f3b30703f82f1c007fa0707ffe7100733b0707ff6d001bfe9c7071fe91c1fff38007bc2c0c19ffbc707ff8f1c1c7fbc705fd6b00078380607ffef0c1ffe3c707172f1c1c5fbc407e4ec1c1e0ebc507ff2f1c1c7d3c107ffee100ef080707ce071c0fe0bc7001ee8141c7fbc405fc681c1dffb4006fea71c187fbc706fe0e1010f3301006eef1c1ffe8c7071e6c181ff7ac007e0ec181ff7bc707fc0f041c57bc7071cef101ff3b0603f80f1c1fe6b87071867141fe7bc007f0201c1f033c703c02818007fa0707ffef1017f3b0705ffed0003fe1c7071fef1c1fff004079cec0c19ffb8707ffaf1c1c7fbc707bdeb001f83b0607ffef180fbe3c70707ef0c1c7f3c4077ce41c1fee
private def M3 : ℕ := 0x3e7e0f01f9be009fe783f2789fec083279ae23d9defc13c7f3827f9e0fc87e7fbf26c1debc9be7fbc0759f0e09e0783927f9ce7c9b27f0727f9fefc1fe7fb827f9e0fc87e7f390600fe389fc1fbf04f1fee01fe003227e9fedc9b23f0727f9c2bc1fe0f8026f9e0fc8ce39bf20c9e6bc0c6073904f1e6e09de383725f9febc9801daf20e9fef01de3c382781e0fc92e039f26c9fc309fe3dbe07f9dee09e6183f27f9fe041823fae23f87efc1fe4fb807f900cc9fa7f9d06c9fe9c9f05eaf07e1be009fc782327b9fefc83241af20d9defc13c7fb827f9c0f09765fbe26c1febc1be7bbc0679f0c08e0482f27f9ce7c9b27f0f27f9fefc1fa5fb827f9e07c1fe7fb90608feb89fe07bb0779fee003e40032709defc9b27fa72579fab01fe6f802739e0fc9ae6fbf00c9e6ac8f677bf0481fe809f8783f25f1fefc9b07fad26b9fef01de60380781e0fc9fe739b20c9c03c9fe7fb707f9fe2097e783f27f9fee01822fae26f870fc1fe7f9807c900cc1fa7cbf22c9fe9c9fe7eaf07f9b0009fe603f27b9fefc83278af23d9defc03c7fb827f9e0fc97e7fbf24c1febc9be6ea00779f0e0980783f27e1c87c9907f0f27f1fe7c0ce7eb807f9e0fc9de63b90608f8809e61f8f07f9eee01fe403327e9fefc9a27ba707
private def M4 : ℕ := 0x7be8c3907f3e07e7e7fffdfc0ff8a18f7bf07073f0fe7bfe1e487cfbf99fdf5f3fd7cfe3efe1fc1cf9bf9bffd4f33efea6780d0c061f8279fbff1f3fe7ef8477f87cffd7bf8faf87f1dffe387c9edfccfe7af9ffbf7f1f720e67fcfdbcffffbf807835e1e71ece1ef81fc86f43c91fff5f33ffebe3feddfc757c3f1b9fe713fffa9e67cfc0cfe1b9f0c3f87f3fff03e78ffdf0cfbf0e879af7f135f0fe7fffdfcf9ffbd99e0f5f3df268e3ee41fcbf9fbf9dffd7f03fe6be3defd9c3dfc0f9e7f879033fefe67ff860efdfbf8fbf867371fefe7fff53ccfbe2993c373e187f0f877ffc7c7fffbe19ff01f3fe1ef63c321fcdff7bb9f3ef0e33f9ebe7f0fdfc7dc81f9ff3f7f0fffefe07fcd7c7bdcb307bb8793dff0f247ffddccffba79f7bf7f1f7f0fe6e7fdfcfe78a699f7f533f86e3c00c61fcffef8d9ffff3c33ffc2e7febdbc7d3c3f9ffff7f207fefe64f2d7cffdfbf8f8107f3fe7afe7ffdde00ff9af887bf670f7f0fe7bfc1048fff3f99eff5f3ff7e781efe1fcc0c7bf9f7cc0f130dea67f09cf861fc3f9ff7f1e3fff0c063ff87cffd7bf8faf87f3fc6efe7cffdfc0fe7af1ffb

private def C1 : List ℕ := [259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280, 281, 285, 286, 287]
private def C2 : List ℕ := [289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308, 309, 313, 314, 315, 316, 318]
private def C3 : List ℕ := [319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336, 337, 338, 339, 340, 341, 344, 345, 346, 347, 348]
private def C4 : List ℕ := [349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375]

private def s500 : ℕ := 7589376

private def u62500 : ℕ := 7109376

private def hasZero7 (v : ℕ) : Bool :=
  (List.range 7).any (fun i => v / 10 ^ i % 10 == 0)

private def powStep : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => powStep n ((2 * v) % 10000000)

private def checkRow (M lo w c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, q, v =>
    (M.testBit (c - lo + w * q) || hasZero7 v) &&
      checkRow M lo w c n (q + 1) ((v * s500) % 10000000)

private def checkAll (M lo w : ℕ) (cs : List ℕ) : Bool :=
  cs.all (fun c => checkRow M lo w c 125 0 (powStep c u62500))

private lemma lift5 (n : ℕ) {x : ℕ} (hx1 : 1 ≤ x) (hx : x ≡ 1 [MOD 5 * n]) :
    x ^ 5 ≡ 1 [MOD 5 * (5 * n)] := by
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hx1).mp hx.symm
  have ha : x = 1 + 5 * n * c := by omega
  have e : x ^ 5 = 1 + 5 * (5 * n) * (c + 10 * n * c ^ 2 + 50 * n ^ 2 * c ^ 3
      + 125 * n ^ 3 * c ^ 4 + 125 * n ^ 4 * c ^ 5) := by
    rw [ha]
    ring
  rw [e]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (5 * (5 * n)) _)).add_left 1

private lemma pow_period_62500 : 2 ^ 62500 ≡ 1 [MOD 78125] := by
  have p4 : 2 ^ 500 ≡ 1 [MOD 5 * 125] := OMA.R_oeis_a007377_R1_H2_R1.pow_period
  have h500 : 1 ≤ 2 ^ 500 := Nat.one_le_two_pow
  have h2500 : 1 ≤ (2 ^ 500) ^ 5 := Nat.one_le_pow 5 (2 ^ 500) h500
  have h12500 : 1 ≤ ((2 ^ 500) ^ 5) ^ 5 := Nat.one_le_pow 5 ((2 ^ 500) ^ 5) h2500
  have p5 : (2 ^ 500) ^ 5 ≡ 1 [MOD 5 * (5 * 125)] := lift5 125 h500 p4
  have p6 : ((2 ^ 500) ^ 5) ^ 5 ≡ 1 [MOD 5 * (5 * (5 * 125))] :=
    lift5 (5 * 125) h2500 p5
  have p7 : (((2 ^ 500) ^ 5) ^ 5) ^ 5 ≡ 1 [MOD 5 * (5 * (5 * (5 * 125)))] :=
    lift5 (5 * (5 * 125)) h12500 p6
  have e5 : 5 * (5 * (5 * (5 * 125))) = 78125 := by norm_num
  have e62500 : (((2 ^ 500) ^ 5) ^ 5) ^ 5 = 2 ^ 62500 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e5, e62500] at p7
  exact p7

private lemma s500_eq : 2 ^ 500 % 10000000 = s500 := by
  unfold s500
  decide +kernel

private lemma u62500_eq : 2 ^ 62500 % 10000000 = u62500 := by
  have e : 2 ^ 62500 = (((2 ^ 500) ^ 5) ^ 5) ^ 5 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  have h1 : (2 ^ 500 % 10000000) ^ 5 % 10000000 = 9509376 := by
    rw [s500_eq]; decide
  have h2 : (9509376 ^ 5) % 10000000 = 9109376 := by decide
  have h3 : (9109376 ^ 5) % 10000000 = u62500 := by
    unfold u62500; decide
  have step1 : (2 ^ 500) ^ 5 % 10000000 = 9509376 := by
    rw [Nat.pow_mod, h1]
  have step2 : ((2 ^ 500) ^ 5) ^ 5 % 10000000 = 9109376 := by
    rw [Nat.pow_mod, step1, h2]
  rw [Nat.pow_mod, step2, h3]

private lemma powStep_eq : ∀ n v : ℕ, powStep n (v % 10000000) = (2 ^ n * v) % 10000000
  | 0, v => by simp [powStep]
  | n + 1, v => by
    change powStep n ((2 * (v % 10000000)) % 10000000) = (2 ^ (n + 1) * v) % 10000000
    rw [Nat.mul_mod_mod, powStep_eq n (2 * v)]
    ring_nf

private lemma pow_mod_red7 (k : ℕ) (hk : 62500 ≤ k) :
    2 ^ k % 10000000 = 2 ^ (k % 62500 + 62500) % 10000000 := by
  let t := (k - 62500) / 62500
  have hk_eq : k = (k % 62500 + 62500) + 62500 * t := by omega
  have h5 : 2 ^ k ≡ 2 ^ (k % 62500 + 62500) [MOD 78125] := by
    conv_lhs => rw [hk_eq, pow_add, pow_mul]
    have hpow := (pow_period_62500.pow t).mul_left (2 ^ (k % 62500 + 62500))
    simpa using hpow
  have h2 : 2 ^ k ≡ 2 ^ (k % 62500 + 62500) [MOD 128] :=
    (Nat.modEq_zero_iff_dvd.mpr (by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
      exact pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (by
        rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
        exact pow_dvd_pow 2 (by omega))).symm
  have hcop : Nat.Coprime 128 78125 := by decide
  have h10 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  simpa [Nat.ModEq, show 128 * 78125 = 10000000 by norm_num] using h10

private lemma digit_mod7 (x i : ℕ) (hi : i < 7) :
    x / 10 ^ i % 10 = x % 10000000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000000 := by
    rw [← pow_succ, show (10000000 : ℕ) = 10 ^ 7 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000000),
    Nat.mod_mod_of_dvd x hd]

private lemma checkRow_sound (M lo w c : ℕ) : ∀ n q v : ℕ,
    v = 2 ^ (c + 500 * q + 62500) % 10000000 →
    checkRow M lo w c n q v = true →
    ∀ q' : ℕ, q ≤ q' → q' < q + n →
      M.testBit (c - lo + w * q') = true ∨
        hasZero7 (2 ^ (c + 500 * q' + 62500) % 10000000) = true
  | 0, _, _, _, _, _, hq1, hq2 => by omega
  | n + 1, q, v, hv, hchk, q', hq1, hq2 => by
    change ((M.testBit (c - lo + w * q) || hasZero7 v) &&
      checkRow M lo w c n (q + 1) ((v * s500) % 10000000)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · rw [← hv]
      exact Bool.or_eq_true_iff.mp hhead
    · have hv' : (v * s500) % 10000000 = 2 ^ (c + 500 * (q + 1) + 62500) % 10000000 := by
        rw [hv, ← s500_eq, ← Nat.mul_mod, ← pow_add,
          show c + 500 * q + 62500 + 500 = c + 500 * (q + 1) + 62500 by ring]
      exact checkRow_sound M lo w c n (q + 1) ((v * s500) % 10000000) hv' htail q' (by omega) (by omega)

private lemma zero_of_hasZero7 {k c q : ℕ} (hk : 10 ^ 9 < k)
    (hkmod : k % 62500 = c + 500 * q)
    (hz : hasZero7 (2 ^ (c + 500 * q + 62500) % 10000000) = true) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  unfold hasZero7 at hz
  rw [List.any_eq_true] at hz
  obtain ⟨i, hi_mem, hi_eq⟩ := hz
  rw [List.mem_range] at hi_mem
  have hdig0 : 2 ^ (c + 500 * q + 62500) % 10000000 / 10 ^ i % 10 = 0 := by simpa using hi_eq
  have hdig : 2 ^ k / 10 ^ i % 10 = 0 := by
    rw [digit_mod7 (2 ^ k) i hi_mem, pow_mod_red7 k (by omega), hkmod]
    exact hdig0
  have hle : 10 ^ (i + 1) ≤ 2 ^ k := by
    calc 10 ^ (i + 1) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 24 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact OMA.R_oeis_a007377_R1_H2_R1.zero_digit i (2 ^ k) hle hdig

private lemma list_part :
    ([259, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280,
      281, 285, 286, 287, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 307, 308,
      309, 313, 314, 315, 316, 318, 319, 320, 321, 324, 327, 328, 329, 330, 331, 332, 334, 335, 336,
      337, 338, 339, 340, 341, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
      358, 359, 360, 361, 364, 365, 366, 367, 368, 369, 370, 372, 373, 374, 375] : List ℕ) =
    C1 ++ C2 ++ C3 ++ C4 := rfl

private lemma bounds1 : ∀ c ∈ C1, 259 ≤ c ∧ c ≤ 287 := by decide
private lemma bounds2 : ∀ c ∈ C2, 289 ≤ c ∧ c ≤ 318 := by decide
private lemma bounds3 : ∀ c ∈ C3, 319 ≤ c ∧ c ≤ 348 := by decide
private lemma bounds4 : ∀ c ∈ C4, 349 ≤ c ∧ c ≤ 375 := by decide

private lemma all_check :
    checkAll M1 259 29 C1 = true ∧ checkAll M2 289 30 C2 = true ∧
    checkAll M3 319 30 C3 = true ∧ checkAll M4 349 27 C4 = true := by
  decide +kernel

private lemma solve_chunk {k M lo w : ℕ} {cs : List ℕ}
    (hk : 10 ^ 9 < k)
    (hmem : k % 500 ∈ cs)
    (hb : ∀ c ∈ cs, lo ≤ c ∧ c ≤ lo + w - 1)
    (hchk : checkAll M lo w cs = true)
    (hh : ∀ k' : ℕ, 10 ^ 9 < k' → lo ≤ k' % 500 → k' % 500 ≤ lo + w - 1 →
      M.testBit (k' % 500 - lo + w * (k' / 500 % 125)) = true → 0 ∈ Nat.digits 10 (2 ^ k')) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  have hrange := hb _ hmem
  have hrow : checkRow M lo w (k % 500) 125 0 (powStep (k % 500) u62500) = true := by
    unfold checkAll at hchk
    rw [List.all_eq_true] at hchk
    exact hchk (k % 500) hmem
  have hv0 : powStep (k % 500) u62500 = 2 ^ (k % 500 + 500 * 0 + 62500) % 10000000 := by
    rw [← u62500_eq, powStep_eq (k % 500) (2 ^ 62500)]
    simp [← pow_add]
  have hq : k / 500 % 125 < 125 := Nat.mod_lt _ (by norm_num)
  have hsplit : k % 62500 = k % 500 + 500 * (k / 500 % 125) := by
    have h1 : k % 62500 % 500 = k % 500 := Nat.mod_mod_of_dvd k (by norm_num)
    have h2 : k % 62500 / 500 = k / 500 % 125 := by
      rw [show (62500 : ℕ) = 500 * 125 by norm_num]
      exact Nat.mod_mul_right_div_self k 500 125
    rw [← h1, ← h2, add_comm]
    exact (Nat.div_add_mod (k % 62500) 500).symm
  rcases checkRow_sound M lo w (k % 500) 125 0 _ hv0 hrow (k / 500 % 125) (Nat.zero_le _) hq with
    hbit | hz
  · exact hh k hk hrange.1 hrange.2 hbit
  · exact zero_of_hasZero7 hk hsplit hz

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a007377_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 k hk hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_chunk hk m1 bounds1 all_check.1 h1
  · exact solve_chunk hk m2 bounds2 all_check.2.1 h2
  · exact solve_chunk hk m3 bounds3 all_check.2.2.1 h3
  · exact solve_chunk hk m4 bounds4 all_check.2.2.2 h4

end OMA.R_oeis_a007377_R1_H2_R1_H3_R1
