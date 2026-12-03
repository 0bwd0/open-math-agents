import OMAStatements.S_mo_366114

open scoped BigOperators
open Polynomial OMA.S_mo_366114

private lemma encode_repr {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) (x : ℕ) (i : Fin (n + 1)) :
    b.repr (encode b x) i = if x.testBit i.val then (1 : ZMod 2) else 0 := by
  rw [encode, map_sum, Finsupp.finsetSum_apply]
  simp_rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
  simp

private lemma encode_two_mul_add_one {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) (m : ℕ) :
    encode b (2 * m + 1) = encode b (2 * m) + b ⟨0, Nat.zero_lt_succ n⟩ := by
  apply b.repr.injective
  ext i
  rw [map_add, Finsupp.add_apply, encode_repr, encode_repr, b.repr_self, Finsupp.single_apply]
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (2 * m + 1).testBit (k + 1) = m.testBit k := by
      rw [Nat.testBit_succ]; congr 1; omega
    have h2 : (2 * m).testBit (k + 1) = m.testBit k := by
      rw [Nat.testBit_succ]; congr 1; omega
    simp [h1, h2]

private lemma encode_one {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) :
    encode b 1 = b ⟨0, Nat.zero_lt_succ n⟩ := by
  have h := encode_two_mul_add_one b 0
  have h0 : encode b 0 = 0 := by simp [encode]
  simpa [h0] using h

private lemma encode_two {n : ℕ} (hn : 1 ≤ n) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) K) :
    encode b 2 = b ⟨1, by omega⟩ := by
  apply b.repr.injective
  ext i
  rw [encode_repr, b.repr_self, Finsupp.single_apply]
  rcases i with ⟨k, hk⟩
  match k with
  | 0 =>
    simp
  | 1 =>
    have h21 : (2 : ℕ).testBit 1 = true := by decide
    simp [h21]
  | k + 2 =>
    have hne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 2, hk⟩ := by intro h; simp at h
    have hb : (2 : ℕ).testBit (k + 2) = false := by
      rw [Nat.testBit_succ, Nat.testBit_succ]
      simp
    simp [hne, hb]

theorem OMA.solution : type_of% @OMA.S_mo_366114.main := by
  classical
  intro n K _ _ b P hP
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have h1lt : 1 < 2 ^ (n + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let b0 : K := b ⟨0, Nat.zero_lt_succ n⟩
  let b1 : K := b ⟨1, by omega⟩
  let Q : Polynomial K := P.map (Polynomial.evalRingHom (encode b 1))
  let R : Polynomial K := Q - (Polynomial.X + Polynomial.C b0)
  have hQ_eval : ∀ x : ℕ, x < 2 ^ (n + 1) → Q.eval (encode b x) = encode b (x + 1) :=
    fun x hx => hP x 1 hx h1lt
  have hR_ne : R ≠ 0 := by
    intro hR0
    have h0 : R.eval (encode b 1) = 0 := by simp [hR0]
    have hadd : b0 + b0 = 0 := by
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc b0 + b0 = (1 : ZMod 2) • b0 + (1 : ZMod 2) • b0 := by simp
        _ = ((1 : ZMod 2) + 1) • b0 := (add_smul _ _ _).symm
        _ = 0 := by rw [h2, zero_smul]
    have hev : R.eval (encode b 1) = b1 := by
      simp only [R, eval_sub, eval_add, eval_X, eval_C]
      rw [hQ_eval 1 h1lt, encode_one, hadd, sub_zero]
      exact encode_two hn1 b
    have hb1_ne : b1 ≠ 0 := b.ne_zero ⟨1, by omega⟩
    exact hb1_ne (hev.symm.trans h0)
  let S : Finset K := (Finset.range (2 ^ n)).image (fun m => encode b (2 * m))
  have hS_inj : Set.InjOn (fun m => encode b (2 * m)) (Finset.range (2 ^ n) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · have hi := congrArg (fun v => b.repr v ⟨k + 1, by omega⟩) heq
      rw [encode_repr, encode_repr] at hi
      have h1 : (2 * m₁).testBit (k + 1) = m₁.testBit k := by
        rw [Nat.testBit_succ]; congr 1; omega
      have h2 : (2 * m₂).testBit (k + 1) = m₂.testBit k := by
        rw [Nat.testBit_succ]; congr 1; omega
      rw [h1, h2] at hi
      cases hm1b : m₁.testBit k <;> cases hm2b : m₂.testBit k <;> simp_all
    · have h1 : m₁.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : m₂.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  have hS_card : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS_sub : S ⊆ R.roots.toFinset := by
    intro a ha
    dsimp only [S] at ha
    rw [Finset.mem_image] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    rw [Finset.mem_range] at hm
    rw [Multiset.mem_toFinset, mem_roots hR_ne, IsRoot.def]
    simp only [R, eval_sub, eval_add, eval_X, eval_C]
    have hlt : 2 * m < 2 ^ (n + 1) := by
      rw [pow_succ]; omega
    rw [hQ_eval (2 * m) hlt, encode_two_mul_add_one, sub_self]
  have hR_deg : 2 ^ n ≤ R.natDegree := by
    calc 2 ^ n = S.card := hS_card.symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
  have hR_le : R.natDegree ≤ max Q.natDegree 1 := by
    refine (Polynomial.natDegree_sub_le Q (Polynomial.X + Polynomial.C b0)).trans ?_
    exact max_le_max_left _ (by rw [Polynomial.natDegree_X_add_C])
  have h2pow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
  have hQ_ge : 2 ^ n ≤ Q.natDegree := by omega
  have hP_ge : 2 ^ n ≤ P.natDegree := hQ_ge.trans Polynomial.natDegree_map_le
  omega
