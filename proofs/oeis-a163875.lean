import OMAStatements.S_oeis_a163875

/-! Multiplicity of values in Daniel Platt's OEIS sequence A163875. -/

open OMA.S_oeis_a163875

/- The quotient sequence is Hofstadter's G. Its successive differences
are zero or one, with no two consecutive zero differences. -/
private noncomputable def gAux (n : ℕ) : {x : ℕ // x ≤ n} :=
  Nat.strongRecOn n fun m ih =>
    if h : m = 0 then ⟨0, by omega⟩
    else
      let x := ih (m-1) (by omega)
      let y := ih x.val (by have := x.property; omega)
      ⟨m-y.val, by omega⟩

private noncomputable def g (n : ℕ) := (gAux n).val

private lemma gle (n : ℕ) : g n ≤ n := (gAux n).property
private lemma gzero : g 0 = 0 := by unfold g; rw [gAux, Nat.strongRecOn_eq]; simp
private lemma grec (n : ℕ) : g (n+1) + g (g n) = n+1 := by
  have b := gle (g n)
  have c := gle n
  change (gAux (n+1)).val + g (g n) = n+1
  conv_lhs => lhs; rw [gAux, Nat.strongRecOn_eq]
  simp only [Nat.succ_ne_zero, ↓reduceDIte] at *
  change n+1-g (g n)+g (g n) = n+1
  omega

private lemma gstep (n : ℕ) : g (n+1) = g n ∨ g (n+1) = g n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => have h := grec 0; rw [gzero, gzero] at h; rw [gzero]; omega
    | succ k =>
      have h := grec k
      have h' := grec (k+1)
      rcases ih k (by omega) with he | he
      · rw [he] at h'
        omega
      · rw [he] at h'
        rcases ih (g k) (by have := gle k; omega) with h1 | h1 <;> omega

private noncomputable def d : ℕ → ℕ
  | 0 => 0
  | n+1 => g (n+1) - g n

private lemma dbin (n : ℕ) : d n = 0 ∨ d n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => rw [d]; rcases gstep n with h | h <;> omega

private lemma gdiff (n : ℕ) : g (n+1) = g n + d (n+1) := by
  rw [d]; rcases gstep n with h | h <;> omega

private lemma drec (n : ℕ) : d (n+1) + d n * d (g n) = 1 := by
  cases n with
  | zero =>
    have h := grec 0
    rw [gzero, gzero] at h
    simp [d, gzero, h]
  | succ k =>
    have h := grec k
    have h' := grec (k+1)
    have u := gdiff k
    have w := gdiff (k+1)
    rcases dbin (k+1) with hz | ho
    · simp [hz] at u ⊢
      rw [u] at h'
      omega
    · simp [ho] at u ⊢
      rw [u] at h'
      rw [gdiff (g k)] at h'
      rw [u]
      omega

private lemma azero (j : ℕ) (hj : j < 4) : a j = 0 := by
  unfold a
  rw [aAux, Nat.strongRecOn_eq]
  simp [show j ≤ 3 by omega]

private lemma arec (n : ℕ) : a (n+4) = n+4-a (a n) := by
  change (aAux (n+4)).val = _
  conv_lhs => rw [aAux, Nat.strongRecOn_eq]
  simp only [dif_neg (show ¬ n+4 ≤ 3 by omega)]
  change n+4-a (a (n+4-4)) = n+4-a (a n)
  rw [Nat.add_sub_cancel]

private lemma block (n j : ℕ) (hj : j < 4) : a (4*n+j) = 4*g n+j*d n := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => simp [gzero, d, azero j hj]
    | succ k =>
      rw [show 4*(k+1)+j = (4*k+j)+4 by omega, arec, ih k (by omega) j hj]
      have h1 : j*d k < 4 := by rcases dbin k with e | e <;> simp [e, hj]
      rw [ih (g k) (by have := gle k; omega) _ h1]
      have h := grec k
      have t := drec k
      rcases dbin k with b | b <;> rcases dbin (g k) with c | c <;>
        rcases dbin (k+1) with v | v <;> simp [b,c,v] at t ⊢ <;> omega

private lemma gmono : Monotone g :=
  monotone_nat_of_le_succ fun n => by rcases gstep n with h | h <;> omega

private lemma after_flat (n : ℕ) (h : g (n+1) = g n) : g (n+2) = g n+1 := by
  have z : d (n+1) = 0 := by rw [d, h, Nat.sub_self]
  have t := drec (n+1)
  simp [z] at t
  have q := gdiff (n+1)
  change g (n+2) = g (n+1)+d (n+2) at q
  change d (n+2) = 1 at t
  omega

private lemma first_rise (k : ℕ) : ∃ s, g s = k ∧ g (s+1) = k+1 := by
  induction k with
  | zero =>
    have t := grec 0
    rw [gzero, gzero] at t
    exact ⟨0, gzero, by omega⟩
  | succ k ih =>
    obtain ⟨s, hs, ht⟩ := ih
    rcases gstep (s+1) with h | h
    · have u := after_flat (s+1) h
      change g (s+2) = g (s+1) at h
      change g (s+2+1) = g (s+1)+1 at u
      exact ⟨s+2, by omega, by omega⟩
    · exact ⟨s+1, ht, by omega⟩

private lemma block_index {k s i : ℕ} (h0 : g s = k) (h1 : g (s+1) = k+1)
    (hi : g i = k+1) : i = s+1 ∨ i = s+2 := by
  have low : s < i := by
    by_contra! h
    have := gmono h
    omega
  have high : g (s+3) > k+1 := by
    rcases gstep (s+1) with h | h
    · have u := after_flat (s+1) h
      change g (s+3) = g (s+1)+1 at u
      omega
    · change g (s+2) = g (s+1)+1 at h
      have := gmono (show s+2 ≤ s+3 by omega)
      omega
  by_contra! h
  have := gmono (show s+3 ≤ i by omega)
  omega

private lemma at_index (n v : ℕ) : a n = v ↔
    g (n/4) = v/4 ∧ (n%4)*d (n/4) = v%4 := by
  have b := block (n/4) (n%4) (by omega)
  rw [show 4*(n/4)+n%4 = n by omega] at b
  rcases dbin (n/4) with e | e <;> simp [e] at b ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a163875.main := by
  intro v hv
  obtain ⟨s, hs, ht⟩ := first_rise (v/4-1)
  have he : v/4-1+1 = v/4 := by omega
  have d1 : d (s+1) = 1 := by rw [d]; omega
  have only (i : ℕ) (h : g i = v/4) : i = s+1 ∨ i = s+2 :=
    block_index hs ht (by omega)
  by_cases five : v%4 = 0 ∧ g (s+2) = v/4
  · right
    obtain ⟨hrem, hg⟩ := five
    have d2 : d (s+2) = 0 := by change g (s+2) - g (s+1) = 0; omega
    have mem (n : ℕ) : a n = v ↔ n = 4*(s+1) ∨ 4*(s+2) ≤ n ∧ n < 4*(s+3) := by
      rw [at_index]
      constructor
      · rintro ⟨h, h'⟩
        rcases only _ h with e | e <;> rw [e] at h' <;> simp [d1, d2] at h' <;> omega
      · rintro (rfl | h)
        · rw [show 4*(s+1)/4 = s+1 by omega, d1]
          omega
        · rw [show n/4 = s+2 by omega, d2]
          omega
    have eqs : {n : ℕ | a n = v} =
        insert (4*(s+1)) (Set.Ico (4*(s+2)) (4*(s+3))) := by
      ext n
      simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_Ico] using mem n
    rw [eqs, Set.ncard_insert_of_notMem (by simp [Set.mem_Ico]), Set.ncard_Ico_nat]
    omega
  · left
    have eqs : {n : ℕ | a n = v} = {4*(s+1)+v%4} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, at_index]
      constructor
      · rintro ⟨h, h'⟩
        rcases only _ h with e | e
        · rw [e, d1, Nat.mul_one] at h'
          omega
        · have hg : g (s+2) = v/4 := by simpa only [e] using h
          have d2 : d (s+2) = 0 := by change g (s+2) - g (s+1) = 0; omega
          rw [e, d2, Nat.mul_zero] at h'
          exact (five ⟨h'.symm, hg⟩).elim
      · rintro rfl
        rw [show (4*(s+1)+v%4)/4 = s+1 by omega, d1, Nat.mul_one]
        omega
    rw [eqs, Set.ncard_singleton]
