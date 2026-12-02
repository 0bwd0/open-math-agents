import OMAReductions.R_oeis_a103674_R1

namespace FactorialSubstring

-- A ten-bit window with value 720 gives the required digit decomposition.
private theorem contains (v k : ℕ) (h : v / 2^k % 1024 = 720) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 v).reverse := by
  let y := v / 2^k
  let lo := v % 2^k
  have hy : 0 < y := by
    change y % 1024 = 720 at h
    have hy720 : 720 ≤ y := h ▸ Nat.mod_le y 1024
    exact lt_of_lt_of_le (by decide : 0 < 720) hy720
  have hlen : (Nat.digits 2 lo).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) lo).mpr (Nat.mod_lt _ (by positivity))
  have hlow := Nat.digits_append_zeroes_append_digits (b:=2) (n:=lo) (m:=y)
    (k:=k - (Nat.digits 2 lo).length) (by decide) hy
  rw [show (Nat.digits 2 lo).length + (k - (Nat.digits 2 lo).length) = k by omega] at hlow
  have he : lo + 2^k*y = v := Nat.mod_add_div v (2^k)
  rw [he] at hlow
  have hhigh := Nat.digits_append_digits (b:=2) (n:=720) (m:=y/1024) (by decide)
  have hp : 2 ^ (Nat.digits 2 720).length = 1024 := by decide
  have hsplit : 720 + 1024 * (y/1024) = y := by
    calc
      720 + 1024 * (y/1024) = y % 1024 + 1024 * (y/1024) := by rw [←h]
      _ = y := Nat.mod_add_div y 1024
  rw [hp, hsplit] at hhigh
  apply List.IsInfix.reverse
  refine ⟨Nat.digits 2 lo ++ List.replicate (k - (Nat.digits 2 lo).length) 0,
    Nat.digits 2 (y/1024), ?_⟩
  simpa only [List.append_assoc, hhigh] using hlow

private def offsets : Array ℕ := #[
  0x3d4b1c497e453264bfa8b9637d1d716e496a4513d89798fe06eb5f215814f849019f205185e8ac2ef10664384ae1cf9630a2e5ac,
  0x1fc10f06b080494c9b4da709612f2920cc789ed5e10d2cfa84102bb8e5490c3b52229a7c737973410a14c9084cc21d1934c44359,
  0x4aa9615226ea92dc915d8304995430de4e703811b5b120cd63971b427a4ab08f51b18eac8ae85f676a635d306a51efbaf4cfa6fc,
  0x47516c51fed111dd977883b1a4222c06da928c65c3274494a6f026f8f5c710b8f320b864aa062d27e126084cf0590ba1a06f8647,
  0x31c115891c6412c11018e4a4d93821fcc75c3d626f28e59da6a41d4323eae45f22d213fdf30b0b237970d67643658698395c6af6,
  0x3c5ae996783dc2050fe5092a74db331c49803dca79ac008ead9f2db9a24a8c7812599dd87c279e22e12e077ea1f24ea6cc77649d,
  0x20eb214aca55b4d81b25e384c821928853d058e2d544f8bbe49e2349b290006042ed13107d83f322224d08c29e84a11474c883d8,
  0x221be989d8603239a2f8a56eb82bc276d26069539e252a1ef11a6809309b766a840e1528bc1339231105121e4d24392c8951a401,
  0x33616d496ef1b40f176486694d58110c18044412e918a4d5c4ca9ad12c49d84c22bb93b590a7e249595317da5c820f2de0d8c4fc,
  0x6b096c48b26ae8e4c600e0484223429a119a74a2ffc138ed45732ba29196ec7412e72b10b9a6743f621089408ac6df3ebcbf4502,
  0x9aa21a0d7450956c335c95a4e42a091bd8f65472f89d68e82bfe4b292d09208c42d02b35dc252231d1420b9a8049a330363ccca7,
  0x3c115a90ce5d2a871c1f1d4c6a52992e24644b32b52d14a8f2922b242b0cb0853326173d0d65bf36c28ccd2e9c62ab151e988559,
  0x3ed1a9cb146655d624359eab2a2ef1550a144ac6b9948ceb64c22fba37931c7f072dc1a561671725094e4d448483f199910164ee,
  0x2f01df09b08014a81d80ac2ad149f30e1158b3a8f69d30c6658c450134cfcc55844ea798e1e7eb2ef2548e7885a46116bd94a6d5,
  0xb3c9849ad2de780e9f0cba86192ac3128f6e7a6297222cb2a636663be7cba6f6328d9c5191b3e75b598dcc4e82040399518c08c8,
  0x7661b61c48a942a29d750ccac6389195d0505e278041e0ecca8f37a15594f6b4b30ea460fe05d232f1af8c0a5a1316a414ce2509,
  0x2d6ca8a74853b2be1b761fc8742e216354ec5af34e9830ae8bef5881c68b369212e72628c12d3a29814e5e8651d5b8b5c931ca65,
  0x389ab525c884c2f995493aea552eb9aa0ac4967323c458e3876b674a14159c684964e854a8756e376395a04a8f04369b9cac0754,
  0x46896d13b87368da4a20cbaa2f35e9fc4db6ef02e3db64c9502c3cfa54514a774671a345c1a5b53c916f4c0e9332d61b49438d49,
  0x3c353391c6ae28df17d0da67142f8972a2586696931b30cf697638d1fa677eda86289aa4f0a5a95b2240ce8fabc34496dcbc259f,
  0x5803378ed45da33f99bd0348c94321880f5cc41914cc15fba5cc8c4205989502531098c4b449db3082a7569ed444b61768de8918,
  0xcdc5f05301bc8bdf20f55a972911e7983051b90e4e8043e29c4a0068c255332114a85cf9d39f0d848719
]

private def bitOffset (n : ℕ) :=
  let i := n-803
  (offsets[i/32]?.getD 0) / 2^(13*(i%32)) % 8192

private def verify (n f : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (f / 2^(bitOffset n) % 1024 = 720) &&
      verify (n+1) ((n+1)*f) k

private theorem sound (fuel n m : ℕ) (h : verify n n.factorial fuel = true)
    (hl : n ≤ m) (hu : m < n+fuel) :
    m.factorial / 2^(bitOffset m) % 1024 = 720 := by
  induction fuel generalizing n with
  | zero => omega
  | succ k ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : m=n
    · subst m
      exact of_decide_eq_true head
    · exact ih (n+1) tail (by omega) (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 803 (Nat.factorial 803) 698 = true := by decide +kernel

theorem result : OMA.R_oeis_a103674_R1.H1 := by
  intro n hlo hhi
  exact contains _ _ (sound 698 803 n checked (by omega) (by omega))

end FactorialSubstring

theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := FactorialSubstring.result
