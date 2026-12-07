import OMAReductions.R_oeis_a057368_R1_H3_R1_H1_R1

namespace A057368Mod8R5

/-- Trial division up to `s`: no `d` with `2 ≤ d ≤ s` divides `m`. -/
private def noSmallDiv (m s : ℕ) : Bool :=
  (List.range' 2 (s - 1)).all (fun d => m % d != 0)

/-- Primality certificate: `m ≥ 2`, `(s + 1)^2 > m`, and no divisor in `[2, s]`. -/
private def primeCert (m s : ℕ) : Bool :=
  decide (2 ≤ m) && decide (m < (s + 1) * (s + 1)) && noSmallDiv m s

private theorem prime_of_primeCert {m s : ℕ} (h : primeCert m s = true) : m.Prime := by
  simp only [primeCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hs⟩, hdiv⟩ := h
  by_contra hp
  have hm0 : 0 < m := by omega
  have hm1 : m ≠ 1 := by omega
  have hsq := Nat.minFac_sq_le_self hm0 hp
  have hge := Nat.minFac_prime hm1
  have hp2 := hge.two_le
  set p := m.minFac with hpdef
  have hps : p ≤ s := by
    by_contra hcon
    have : (s + 1) * (s + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  have hmem : p ∈ List.range' 2 (s - 1) := by
    rw [List.mem_range'_1]
    omega
  have := List.all_eq_true.mp hdiv p hmem
  simp only [bne_iff_ne, ne_eq] at this
  exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

/-- Witness table: `(n, b, s)` with `n ^ 2 + b ^ 2` certified prime by trial division up to `s`. -/
private def tab : List (ℕ × ℕ × ℕ) :=
  [(5, 2, 5),
    (13, 2, 13),
    (29, 4, 29),
    (37, 2, 37),
    (53, 10, 53),
    (61, 10, 61),
    (101, 10, 101),
    (109, 4, 109),
    (149, 14, 149),
    (157, 10, 157),
    (173, 10, 173),
    (181, 6, 181),
    (197, 8, 197),
    (229, 4, 229),
    (269, 10, 269),
    (277, 2, 277),
    (293, 2, 293),
    (317, 2, 317),
    (349, 14, 349),
    (373, 2, 373),
    (389, 4, 389),
    (397, 18, 397),
    (421, 4, 421),
    (461, 6, 461),
    (509, 14, 509),
    (541, 6, 541),
    (557, 8, 557),
    (613, 2, 613),
    (653, 12, 653),
    (661, 6, 661),
    (677, 2, 677),
    (701, 4, 701),
    (709, 6, 709),
    (733, 22, 733),
    (757, 38, 757),
    (773, 8, 773),
    (797, 10, 797),
    (821, 4, 821),
    (829, 6, 829),
    (853, 2, 853),
    (877, 12, 877),
    (941, 4, 941),
    (997, 2, 997),
    (1013, 12, 1013),
    (1021, 26, 1021),
    (1061, 26, 1061),
    (1069, 4, 1069),
    (1093, 30, 1093),
    (1109, 4, 1109),
    (1117, 2, 1117),
    (1181, 4, 1181),
    (1213, 8, 1213),
    (1229, 6, 1229),
    (1237, 2, 1237),
    (1277, 10, 1277),
    (1301, 6, 1301),
    (1373, 20, 1373),
    (1381, 14, 1381),
    (1429, 6, 1429),
    (1453, 10, 1453),
    (1493, 8, 1493),
    (1549, 14, 1549),
    (1597, 32, 1597),
    (1613, 2, 1613),
    (1621, 4, 1621),
    (1637, 2, 1637),
    (1669, 4, 1669),
    (1693, 58, 1693),
    (1709, 14, 1709),
    (1733, 8, 1733),
    (1741, 16, 1741),
    (1789, 6, 1789),
    (1861, 6, 1861),
    (1877, 22, 1877),
    (1901, 6, 1901),
    (1933, 10, 1933),
    (1949, 6, 1949),
    (1973, 10, 1973),
    (1997, 8, 1997),
    (2029, 4, 2029),
    (2053, 10, 2053),
    (2069, 24, 2069),
    (2141, 14, 2141),
    (2213, 10, 2213),
    (2221, 40, 2221),
    (2237, 20, 2237),
    (2269, 14, 2269),
    (2293, 10, 2293),
    (2309, 10, 2309),
    (2333, 2, 2333),
    (2341, 4, 2341),
    (2357, 28, 2357),
    (2381, 20, 2381),
    (2389, 6, 2389),
    (2437, 8, 2437),
    (2477, 2, 2477),
    (2549, 26, 2549),
    (2557, 8, 2557),
    (2621, 6, 2621),
    (2677, 20, 2677),
    (2693, 2, 2693),
    (2741, 14, 2741),
    (2749, 34, 2749),
    (2789, 6, 2789),
    (2797, 20, 2797),
    (2837, 12, 2837),
    (2861, 10, 2861),
    (2909, 14, 2909),
    (2917, 2, 2917),
    (2957, 2, 2957),
    (3037, 2, 3037),
    (3061, 6, 3061),
    (3109, 24, 3109),
    (3181, 24, 3181),
    (3221, 6, 3221),
    (3229, 10, 3229),
    (3253, 22, 3253),
    (3301, 4, 3301),
    (3373, 10, 3373),
    (3389, 14, 3389),
    (3413, 12, 3413),
    (3461, 10, 3461),
    (3469, 6, 3469),
    (3517, 18, 3517),
    (3533, 30, 3533),
    (3541, 24, 3541),
    (3557, 2, 3557),
    (3581, 14, 3581),
    (3613, 20, 3613),
    (3637, 20, 3637),
    (3677, 2, 3677),
    (3701, 36, 3701),
    (3709, 4, 3709),
    (3733, 2, 3733),
    (3797, 2, 3797),
    (3821, 6, 3821),
    (3853, 2, 3853),
    (3877, 22, 3877),
    (3917, 2, 3917),
    (3989, 30, 3989),
    (4013, 10, 4013),
    (4021, 24, 4021),
    (4093, 2, 4093),
    (4133, 2, 4133),
    (4157, 8, 4157),
    (4229, 4, 4229),
    (4253, 20, 4253),
    (4261, 4, 4261),
    (4349, 20, 4349),
    (4357, 8, 4357),
    (4373, 2, 4373),
    (4397, 12, 4397),
    (4421, 6, 4421),
    (4493, 8, 4493),
    (4517, 2, 4517),
    (4549, 14, 4549),
    (4597, 10, 4597),
    (4621, 16, 4621),
    (4637, 10, 4637),
    (4733, 12, 4733),
    (4789, 6, 4789),
    (4813, 10, 4813),
    (4861, 6, 4861),
    (4877, 22, 4877),
    (4909, 6, 4909),
    (4933, 8, 4933),
    (4957, 2, 4957),
    (4973, 8, 4973)]

/-- `n` has a divisor `d` with `2 ≤ d < n` and `d < 71`. -/
private def smallFactor (n : ℕ) : Bool :=
  (List.range' 2 69).any (fun d => decide (d < n) && n % d == 0)

private def rowOK (n : ℕ) : ℕ × ℕ × ℕ → Bool
  | (a, b, s) => a == n && decide (1 ≤ b) && decide (b ≤ n) && primeCert (n ^ 2 + b ^ 2) s

private def cert (n : ℕ) : Bool :=
  decide (n < 2) || smallFactor n || tab.any (rowOK n)

private theorem not_prime_of_smallFactor {n : ℕ} (h : smallFactor n = true) : ¬ n.Prime := by
  intro hp
  simp only [smallFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, hd, hdn, hmod⟩ := h
  rw [List.mem_range'_1] at hd
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1 <;> omega

private theorem good_of_cert {n : ℕ} (h : cert n = true) (hp : n.Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  simp only [cert, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · exact absurd hp (not_prime_of_smallFactor h)
  · obtain ⟨⟨a, b, s⟩, -, hrow⟩ := List.any_eq_true.mp h
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
    obtain ⟨⟨⟨-, hb1⟩, hb2⟩, hc⟩ := hrow
    exact ⟨b, hb1, hb2, prime_of_primeCert hc⟩

private theorem cert_chunk0 : ∀ i : Fin 501, (0 + i.val) % 8 = 5 → cert (0 + i.val) = true := by
  decide +kernel

private theorem cert_chunk1 : ∀ i : Fin 501, (501 + i.val) % 8 = 5 → cert (501 + i.val) = true := by
  decide +kernel

private theorem cert_chunk2 : ∀ i : Fin 501, (1002 + i.val) % 8 = 5 → cert (1002 + i.val) = true := by
  decide +kernel

private theorem cert_chunk3 : ∀ i : Fin 501, (1503 + i.val) % 8 = 5 → cert (1503 + i.val) = true := by
  decide +kernel

private theorem cert_chunk4 : ∀ i : Fin 501, (2004 + i.val) % 8 = 5 → cert (2004 + i.val) = true := by
  decide +kernel

private theorem cert_chunk5 : ∀ i : Fin 501, (2505 + i.val) % 8 = 5 → cert (2505 + i.val) = true := by
  decide +kernel

private theorem cert_chunk6 : ∀ i : Fin 501, (3006 + i.val) % 8 = 5 → cert (3006 + i.val) = true := by
  decide +kernel

private theorem cert_chunk7 : ∀ i : Fin 501, (3507 + i.val) % 8 = 5 → cert (3507 + i.val) = true := by
  decide +kernel

private theorem cert_chunk8 : ∀ i : Fin 501, (4008 + i.val) % 8 = 5 → cert (4008 + i.val) = true := by
  decide +kernel

private theorem cert_chunk9 : ∀ i : Fin 501, (4509 + i.val) % 8 = 5 → cert (4509 + i.val) = true := by
  decide +kernel

theorem H2_proof : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H2 := by
  intro n hp hr hle
  apply good_of_cert _ hp
  have key : cert n = true := by
    by_cases h0 : n < 501
    · have := cert_chunk0 ⟨n - 0, by omega⟩ (show (0 + (n - 0)) % 8 = 5 by omega)
      rw [show n = 0 + (n - 0) by omega]
      exact this
    by_cases h1 : n < 1002
    · have := cert_chunk1 ⟨n - 501, by omega⟩ (show (501 + (n - 501)) % 8 = 5 by omega)
      rw [show n = 501 + (n - 501) by omega]
      exact this
    by_cases h2 : n < 1503
    · have := cert_chunk2 ⟨n - 1002, by omega⟩ (show (1002 + (n - 1002)) % 8 = 5 by omega)
      rw [show n = 1002 + (n - 1002) by omega]
      exact this
    by_cases h3 : n < 2004
    · have := cert_chunk3 ⟨n - 1503, by omega⟩ (show (1503 + (n - 1503)) % 8 = 5 by omega)
      rw [show n = 1503 + (n - 1503) by omega]
      exact this
    by_cases h4 : n < 2505
    · have := cert_chunk4 ⟨n - 2004, by omega⟩ (show (2004 + (n - 2004)) % 8 = 5 by omega)
      rw [show n = 2004 + (n - 2004) by omega]
      exact this
    by_cases h5 : n < 3006
    · have := cert_chunk5 ⟨n - 2505, by omega⟩ (show (2505 + (n - 2505)) % 8 = 5 by omega)
      rw [show n = 2505 + (n - 2505) by omega]
      exact this
    by_cases h6 : n < 3507
    · have := cert_chunk6 ⟨n - 3006, by omega⟩ (show (3006 + (n - 3006)) % 8 = 5 by omega)
      rw [show n = 3006 + (n - 3006) by omega]
      exact this
    by_cases h7 : n < 4008
    · have := cert_chunk7 ⟨n - 3507, by omega⟩ (show (3507 + (n - 3507)) % 8 = 5 by omega)
      rw [show n = 3507 + (n - 3507) by omega]
      exact this
    by_cases h8 : n < 4509
    · have := cert_chunk8 ⟨n - 4008, by omega⟩ (show (4008 + (n - 4008)) % 8 = 5 by omega)
      rw [show n = 4008 + (n - 4008) by omega]
      exact this
    have := cert_chunk9 ⟨n - 4509, by omega⟩ (show (4509 + (n - 4509)) % 8 = 5 by omega)
    rw [show n = 4509 + (n - 4509) by omega]
    exact this
  exact key

end A057368Mod8R5

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H2 :=
  A057368Mod8R5.H2_proof
