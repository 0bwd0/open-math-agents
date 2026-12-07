import OMAReductions.R_oeis_a057368_R1_H3_R1_H1_R1

namespace A057368Mod8R1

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
  [(17, 2, 17),
    (41, 4, 41),
    (73, 2, 73),
    (89, 4, 89),
    (97, 2, 97),
    (113, 18, 114),
    (137, 2, 137),
    (193, 2, 193),
    (233, 2, 233),
    (241, 16, 241),
    (257, 18, 257),
    (281, 4, 281),
    (313, 2, 313),
    (337, 20, 337),
    (353, 8, 353),
    (401, 4, 401),
    (409, 6, 409),
    (433, 12, 433),
    (449, 10, 449),
    (457, 12, 457),
    (521, 14, 521),
    (569, 6, 569),
    (577, 2, 577),
    (593, 2, 593),
    (601, 4, 601),
    (617, 8, 617),
    (641, 26, 641),
    (673, 10, 673),
    (761, 20, 761),
    (769, 4, 769),
    (809, 26, 809),
    (857, 10, 857),
    (881, 4, 881),
    (929, 40, 929),
    (937, 12, 937),
    (953, 2, 953),
    (977, 18, 977),
    (1009, 4, 1009),
    (1033, 20, 1033),
    (1049, 24, 1049),
    (1097, 10, 1097),
    (1129, 20, 1129),
    (1153, 10, 1153),
    (1193, 30, 1193),
    (1201, 6, 1201),
    (1217, 8, 1217),
    (1249, 6, 1249),
    (1289, 6, 1289),
    (1297, 22, 1297),
    (1321, 4, 1321),
    (1361, 36, 1361),
    (1409, 6, 1409),
    (1433, 8, 1433),
    (1481, 14, 1481),
    (1489, 14, 1489),
    (1553, 20, 1553),
    (1601, 4, 1601),
    (1609, 4, 1609),
    (1657, 28, 1657),
    (1697, 8, 1697),
    (1721, 6, 1721),
    (1753, 2, 1753),
    (1777, 10, 1777),
    (1801, 6, 1801),
    (1873, 20, 1873),
    (1889, 4, 1889),
    (1913, 22, 1913),
    (1993, 8, 1993),
    (2017, 8, 2017),
    (2081, 10, 2081),
    (2089, 10, 2089),
    (2113, 18, 2113),
    (2129, 4, 2129),
    (2137, 10, 2137),
    (2153, 8, 2153),
    (2161, 34, 2161),
    (2273, 12, 2273),
    (2281, 10, 2281),
    (2297, 30, 2297),
    (2377, 2, 2377),
    (2393, 10, 2393),
    (2417, 10, 2417),
    (2441, 20, 2441),
    (2473, 12, 2473),
    (2521, 4, 2521),
    (2593, 38, 2593),
    (2609, 4, 2609),
    (2617, 10, 2617),
    (2633, 2, 2633),
    (2657, 30, 2657),
    (2689, 26, 2689),
    (2713, 10, 2713),
    (2729, 10, 2729),
    (2753, 8, 2753),
    (2777, 2, 2777),
    (2801, 10, 2801),
    (2833, 2, 2833),
    (2857, 8, 2857),
    (2897, 12, 2897),
    (2953, 18, 2953),
    (2969, 26, 2969),
    (3001, 14, 3001),
    (3041, 14, 3041),
    (3049, 6, 3049),
    (3089, 4, 3089),
    (3121, 10, 3121),
    (3137, 8, 3137),
    (3169, 14, 3169),
    (3209, 30, 3209),
    (3217, 8, 3217),
    (3257, 12, 3257),
    (3313, 12, 3313),
    (3329, 4, 3329),
    (3361, 10, 3361),
    (3433, 2, 3433),
    (3449, 50, 3449),
    (3457, 2, 3457),
    (3529, 26, 3529),
    (3593, 2, 3593),
    (3617, 8, 3617),
    (3673, 8, 3673),
    (3697, 58, 3697),
    (3761, 26, 3761),
    (3769, 4, 3769),
    (3793, 18, 3793),
    (3833, 40, 3833),
    (3881, 6, 3881),
    (3889, 20, 3889),
    (3929, 20, 3929),
    (4001, 6, 4001),
    (4049, 10, 4049),
    (4057, 20, 4057),
    (4073, 8, 4073),
    (4129, 10, 4129),
    (4153, 2, 4153),
    (4177, 22, 4177),
    (4201, 14, 4201),
    (4217, 18, 4217),
    (4241, 6, 4241),
    (4273, 22, 4273),
    (4289, 4, 4289),
    (4297, 32, 4297),
    (4337, 10, 4337),
    (4409, 6, 4409),
    (4441, 20, 4441),
    (4457, 18, 4457),
    (4481, 4, 4481),
    (4513, 12, 4513),
    (4561, 6, 4561),
    (4649, 6, 4649),
    (4657, 10, 4657),
    (4673, 12, 4673),
    (4721, 4, 4721),
    (4729, 10, 4729),
    (4793, 2, 4793),
    (4801, 4, 4801),
    (4817, 2, 4817),
    (4889, 16, 4889),
    (4937, 8, 4937),
    (4969, 26, 4969),
    (4993, 22, 4993),
    (5009, 4, 5009)]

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

private theorem cert_chunk0 : ∀ i : Fin 501, (0 + i.val) % 8 = 1 → cert (0 + i.val) = true := by
  decide +kernel

private theorem cert_chunk1 : ∀ i : Fin 501, (501 + i.val) % 8 = 1 → cert (501 + i.val) = true := by
  decide +kernel

private theorem cert_chunk2 : ∀ i : Fin 501, (1002 + i.val) % 8 = 1 → cert (1002 + i.val) = true := by
  decide +kernel

private theorem cert_chunk3 : ∀ i : Fin 501, (1503 + i.val) % 8 = 1 → cert (1503 + i.val) = true := by
  decide +kernel

private theorem cert_chunk4 : ∀ i : Fin 501, (2004 + i.val) % 8 = 1 → cert (2004 + i.val) = true := by
  decide +kernel

private theorem cert_chunk5 : ∀ i : Fin 501, (2505 + i.val) % 8 = 1 → cert (2505 + i.val) = true := by
  decide +kernel

private theorem cert_chunk6 : ∀ i : Fin 501, (3006 + i.val) % 8 = 1 → cert (3006 + i.val) = true := by
  decide +kernel

private theorem cert_chunk7 : ∀ i : Fin 501, (3507 + i.val) % 8 = 1 → cert (3507 + i.val) = true := by
  decide +kernel

private theorem cert_chunk8 : ∀ i : Fin 501, (4008 + i.val) % 8 = 1 → cert (4008 + i.val) = true := by
  decide +kernel

private theorem cert_chunk9 : ∀ i : Fin 501, (4509 + i.val) % 8 = 1 → cert (4509 + i.val) = true := by
  decide +kernel

theorem H1_proof : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H1 := by
  intro n hp hr hle
  apply good_of_cert _ hp
  have key : cert n = true := by
    by_cases h0 : n < 501
    · have := cert_chunk0 ⟨n - 0, by omega⟩ (show (0 + (n - 0)) % 8 = 1 by omega)
      rw [show n = 0 + (n - 0) by omega]
      exact this
    by_cases h1 : n < 1002
    · have := cert_chunk1 ⟨n - 501, by omega⟩ (show (501 + (n - 501)) % 8 = 1 by omega)
      rw [show n = 501 + (n - 501) by omega]
      exact this
    by_cases h2 : n < 1503
    · have := cert_chunk2 ⟨n - 1002, by omega⟩ (show (1002 + (n - 1002)) % 8 = 1 by omega)
      rw [show n = 1002 + (n - 1002) by omega]
      exact this
    by_cases h3 : n < 2004
    · have := cert_chunk3 ⟨n - 1503, by omega⟩ (show (1503 + (n - 1503)) % 8 = 1 by omega)
      rw [show n = 1503 + (n - 1503) by omega]
      exact this
    by_cases h4 : n < 2505
    · have := cert_chunk4 ⟨n - 2004, by omega⟩ (show (2004 + (n - 2004)) % 8 = 1 by omega)
      rw [show n = 2004 + (n - 2004) by omega]
      exact this
    by_cases h5 : n < 3006
    · have := cert_chunk5 ⟨n - 2505, by omega⟩ (show (2505 + (n - 2505)) % 8 = 1 by omega)
      rw [show n = 2505 + (n - 2505) by omega]
      exact this
    by_cases h6 : n < 3507
    · have := cert_chunk6 ⟨n - 3006, by omega⟩ (show (3006 + (n - 3006)) % 8 = 1 by omega)
      rw [show n = 3006 + (n - 3006) by omega]
      exact this
    by_cases h7 : n < 4008
    · have := cert_chunk7 ⟨n - 3507, by omega⟩ (show (3507 + (n - 3507)) % 8 = 1 by omega)
      rw [show n = 3507 + (n - 3507) by omega]
      exact this
    by_cases h8 : n < 4509
    · have := cert_chunk8 ⟨n - 4008, by omega⟩ (show (4008 + (n - 4008)) % 8 = 1 by omega)
      rw [show n = 4008 + (n - 4008) by omega]
      exact this
    have := cert_chunk9 ⟨n - 4509, by omega⟩ (show (4509 + (n - 4509)) % 8 = 1 by omega)
    rw [show n = 4509 + (n - 4509) by omega]
    exact this
  exact key

end A057368Mod8R1

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H1 :=
  A057368Mod8R1.H1_proof
