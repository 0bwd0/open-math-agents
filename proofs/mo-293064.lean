import OMAStatements.S_mo_293064
import Mathlib

open OMA.S_mo_293064

/-! ### Part 1: Properties of `bitWeight` and `hartEdges` -/

private lemma bitWeight_zero : bitWeight 0 = 0 := by simp [bitWeight]

private lemma bitWeight_two_mul (m : ℕ) : bitWeight (2 * m) = bitWeight m := by
  cases m with
  | zero => simp [bitWeight]
  | succ m =>
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h, bitWeight]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

private lemma bitWeight_two_mul_add_one (m : ℕ) : bitWeight (2 * m + 1) = bitWeight m + 1 := by
  rw [bitWeight]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, add_comm]

private lemma bitWeight_one : bitWeight 1 = 1 := by
  simpa [bitWeight_zero] using bitWeight_two_mul_add_one 0

private lemma hartEdges_zero : hartEdges 0 = 0 := by
  simp [hartEdges]

private lemma hartEdges_one : hartEdges 1 = 0 := by
  simp [hartEdges, bitWeight_zero]

private lemma hartEdges_two : hartEdges 2 = 1 := by
  simp [hartEdges, Finset.sum_range_succ, bitWeight_zero, bitWeight_one]

private lemma hartEdges_succ (m : ℕ) : hartEdges (m + 1) = hartEdges m + bitWeight m := by
  simp [hartEdges, Finset.sum_range_succ]

private lemma hartEdges_two_mul (m : ℕ) : hartEdges (2 * m) = 2 * hartEdges m + m := by
  induction m with
  | zero => simp [hartEdges, Finset.sum_range_zero]
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, hartEdges_succ, hartEdges_succ, bitWeight_two_mul, bitWeight_two_mul_add_one,
      ih, hartEdges_succ]
    omega

private lemma hartEdges_two_mul_add_one (m : ℕ) :
    hartEdges (2 * m + 1) = hartEdges m + hartEdges (m + 1) + m := by
  rw [hartEdges_succ, hartEdges_two_mul, bitWeight_two_mul, hartEdges_succ]
  omega

private lemma hartEdges_add_ge_aux :
    ∀ (n a b : ℕ), a + b ≤ n → hartEdges a + hartEdges b + min a b ≤ hartEdges (a + b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [hartEdges_zero]
  | succ n ih =>
    intro a b hab
    wlog hba : b ≤ a generalizing a b
    · have hab' : a ≤ b := by omega
      have := this b a (by omega) hab'
      simpa [add_comm, min_comm] using this
    rw [min_eq_right hba]
    by_cases hb0 : b = 0
    · subst hb0; simp [hartEdges_zero]
    by_cases ha1 : a ≤ 1
    · have hb1 : b = 1 := by omega
      have ha_eq1 : a = 1 := by omega
      subst hb1; subst ha_eq1
      simp [hartEdges_one, hartEdges_two]
    · have ha_pos : 2 ≤ a := by omega
      have hb_pos : 1 ≤ b := by omega
      let a' := a / 2
      let b' := b / 2
      have ha'b' : b' ≤ a' := by omega
      have hsum1 : a' + b' ≤ n := by omega
      have hsum2 : (a' + 1) + b' ≤ n := by omega
      have hsum3 : a' + (b' + 1) ≤ n := by omega
      have ih1 := ih a' b' hsum1
      have ih2 := ih (a' + 1) b' hsum2
      have ih3 := ih a' (b' + 1) hsum3
      rw [show a' + 1 + b' = a' + b' + 1 by omega] at ih2
      rw [show a' + (b' + 1) = a' + b' + 1 by omega] at ih3
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1m <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0m | hb1m
      · have ha' : a = 2 * a' := by omega
        have hb' : b = 2 * b' := by omega
        rw [ha', hb', ← Nat.mul_add, hartEdges_two_mul, hartEdges_two_mul, hartEdges_two_mul]
        rw [min_eq_right ha'b'] at ih1
        omega
      · have ha' : a = 2 * a' := by omega
        have hb' : b = 2 * b' + 1 := by omega
        have hlt : b' + 1 ≤ a' := by omega
        rw [ha', hb', show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by omega]
        rw [hartEdges_two_mul, hartEdges_two_mul_add_one, hartEdges_two_mul_add_one]
        rw [min_eq_right ha'b'] at ih1
        rw [min_eq_right hlt] at ih3
        omega
      · have ha' : a = 2 * a' + 1 := by omega
        have hb' : b = 2 * b' := by omega
        rw [ha', hb', show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by omega]
        rw [hartEdges_two_mul_add_one, hartEdges_two_mul, hartEdges_two_mul_add_one]
        rw [min_eq_right ha'b'] at ih1
        rw [min_eq_right (by omega : b' ≤ a' + 1)] at ih2
        omega
      · have ha' : a = 2 * a' + 1 := by omega
        have hb' : b = 2 * b' + 1 := by omega
        rw [ha', hb', show (2 * a' + 1) + (2 * b' + 1) = 2 * (a' + b' + 1) by omega]
        rw [hartEdges_two_mul_add_one, hartEdges_two_mul_add_one, hartEdges_two_mul]
        rw [min_eq_right (by omega : b' ≤ a' + 1)] at ih2
        by_cases heq : a' = b'
        · rw [← heq] at ih2 ⊢
          rw [show a' + a' + 1 = 2 * a' + 1 by omega] at ih2 ⊢
          omega
        · have hlt : b' + 1 ≤ a' := by omega
          rw [min_eq_right hlt] at ih3
          omega

private lemma hartEdges_add_ge (a b : ℕ) :
    hartEdges a + hartEdges b + min a b ≤ hartEdges (a + b) :=
  hartEdges_add_ge_aux (a + b) a b le_rfl

private lemma bitWeight_two_pow_add (n j : ℕ) (hj : j < 2 ^ n) :
    bitWeight (2 ^ n + j) = bitWeight j + 1 := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa [bitWeight_zero] using bitWeight_one
  | succ n ih =>
    have hj' : j / 2 < 2 ^ n := by
      rw [pow_succ'] at hj
      omega
    have hih := ih (j / 2) hj'
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · have h1 : 2 ^ (n + 1) + j = 2 * (2 ^ n + j / 2) := by rw [pow_succ']; omega
      have h2 : j = 2 * (j / 2) := by omega
      rw [h1, bitWeight_two_mul, h2, bitWeight_two_mul, ← h2]
      exact hih
    · have h1 : 2 ^ (n + 1) + j = 2 * (2 ^ n + j / 2) + 1 := by rw [pow_succ']; omega
      have h2 : j = 2 * (j / 2) + 1 := by omega
      rw [h1, bitWeight_two_mul_add_one, hih]
      conv_rhs => rw [h2, bitWeight_two_mul_add_one]

private lemma hartEdges_two_pow (n : ℕ) : hartEdges (2 ^ n) = n * 2 ^ (n - 1) := by
  induction n with
  | zero => simp [hartEdges_one]
  | succ n ih =>
    rw [pow_succ', hartEdges_two_mul, ih]
    cases n with
    | zero => simp [hartEdges_one]
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [show 2 * ((n + 1) * 2 ^ n) = (n + 1) * (2 * 2 ^ n) by ring, ← pow_succ']
      ring

private lemma hartEdges_two_pow_add (n s : ℕ) (hs : s ≤ 2 ^ n) :
    hartEdges (2 ^ n + s) = n * 2 ^ (n - 1) + s + hartEdges s := by
  unfold hartEdges
  rw [Finset.sum_range_add, show ∑ j ∈ Finset.range (2 ^ n), bitWeight j = hartEdges (2 ^ n) from rfl,
    hartEdges_two_pow]
  have hsum : ∑ j ∈ Finset.range s, bitWeight (2 ^ n + j) =
      ∑ j ∈ Finset.range s, (bitWeight j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact bitWeight_two_pow_add n j (lt_of_lt_of_le hj hs)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

private lemma logb_strict_lt (k : ℕ) (hk : Even k) (hk6 : 6 ≤ k) :
    hartEdges (2 ^ (k - 1) + 1) <
      Nat.floor (((2 ^ (k - 1) + 1 : ℝ) * Real.logb 2 (2 ^ (k - 1) + 1)) / 2) := by
  have hk1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  rw [hartEdges_two_pow_add (k - 1) 1 hk1]
  have hhart1 : hartEdges 1 = 0 := hartEdges_one
  rw [hhart1, add_zero]
  have hnonneg : 0 ≤ ((2 ^ (k - 1) + 1 : ℝ) * Real.logb 2 (2 ^ (k - 1) + 1)) / 2 := by
    have h1 : (1 : ℝ) ≤ (2 ^ (k - 1) + 1 : ℝ) := by
      have : (1 : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by exact_mod_cast hk1
      linarith
    have hlog : 0 ≤ Real.logb 2 (2 ^ (k - 1) + 1) :=
      Real.logb_nonneg (by norm_num) h1
    positivity
  rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hnonneg]
  have hlog_ge : ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 ^ (k - 1) + 1) := by
    have hpow : (2 : ℝ) ^ (k - 1) ≤ (2 ^ (k - 1) + 1 : ℝ) := by norm_num
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    calc ((k - 1 : ℕ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (k - 1)) := by rw [Real.logb_pow]; simp
      _ ≤ Real.logb 2 (2 ^ (k - 1) + 1) := by
        apply Real.logb_le_logb_of_le (by norm_num) hpow_pos
        exact_mod_cast hpow
  have hdiv : ((2 ^ (k - 1) + 1 : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2 ≤
      ((2 ^ (k - 1) + 1 : ℝ) * Real.logb 2 (2 ^ (k - 1) + 1)) / 2 := by
    have hpos : (0 : ℝ) ≤ (2 ^ (k - 1) + 1 : ℝ) := by positivity
    nlinarith
  have hpow2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hk_real : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 5 ≤ k - 1 := by omega
    exact_mod_cast this
  have hpow2_real : (2 ^ (k - 1) : ℝ) = 2 * (2 ^ (k - 2) : ℝ) := by exact_mod_cast hpow2
  have hcast : (((k - 1) * 2 ^ (k - 2) + 1 + 1 : ℕ) : ℝ) =
      ((k - 1 : ℕ) : ℝ) * (2 ^ (k - 2) : ℝ) + 2 := by
    push_cast; ring
  rw [show k - 1 - 1 = k - 2 by omega, hcast]
  nlinarith

/-! ### Part 2: Hypercube Upper Bound (Hart's Theorem) -/

private instance cubeAdjDecidable (k : ℕ) : DecidableRel (cubeGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable ((Finset.univ.filter fun i => x i ≠ y i).card = 1))

private def inducedEdges (k : ℕ) (S : Finset (Fin k → Bool)) :
    Finset (Sym2 (Fin k → Bool)) :=
  (cubeGraph k).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

private lemma mem_inducedEdges {k : ℕ} {S : Finset (Fin k → Bool)} {e : Sym2 (Fin k → Bool)} :
    e ∈ inducedEdges k S ↔ e ∈ (cubeGraph k).edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  simp [inducedEdges]

private lemma sym2_eq_mk_of_mem {α : Type*} {e : Sym2 α} {a b : α}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim

private lemma cube_upper_bound :
    ∀ (k : ℕ) (S : Finset (Fin k → Bool)),
      (inducedEdges k S).card ≤ hartEdges S.card := by
  intro k
  induction k with
  | zero =>
    intro S
    have h0 : inducedEdges 0 S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inducedEdges] at he
      rcases e with ⟨u, v⟩
      have hadj : (cubeGraph 0).Adj u v := he.1
      simp [cubeGraph] at hadj
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  | succ k ih =>
    intro S
    by_cases hS : S.card ≤ 1
    · have hempty : inducedEdges (k + 1) S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_inducedEdges] at he
        rcases e with ⟨u, v⟩
        have hadj : (cubeGraph (k + 1)).Adj u v := he.1
        have hne : u ≠ v := (cubeGraph (k + 1)).ne_of_adj hadj
        have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
        have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hS2 : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS2
      have hcoord : ∃ i : Fin (k + 1), x i ≠ y i := by
        by_contra h
        push_neg at h
        exact hxy (funext h)
      obtain ⟨i, hi⟩ := hcoord
      let S0 := S.filter (fun v => v i = false)
      let S1 := S.filter (fun v => v i = true)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        simp only [S0, S1, Finset.mem_filter] at hv0 hv1
        rw [hv0.2] at hv1
        cases hv1.2
      have hunion : S0 ∪ S1 = S := by
        ext v
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hv
          by_cases hvi : v i = false
          · left; exact ⟨hv, hvi⟩
          · right; exact ⟨hv, by cases h : v i <;> simp_all⟩
      have hcard_split : S0.card + S1.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      let E0 := (inducedEdges (k + 1) S).filter (fun e => ∀ v ∈ e, v ∈ S0)
      let E1 := (inducedEdges (k + 1) S).filter (fun e => ∀ v ∈ e, v ∈ S1)
      let Ec := (inducedEdges (k + 1) S).filter
        (fun e => (∃ v ∈ e, v ∈ S0) ∧ (∃ v ∈ e, v ∈ S1))
      have hE_sub : inducedEdges (k + 1) S ⊆ E0 ∪ E1 ∪ Ec := by
        intro e he
        rw [mem_inducedEdges] at he
        rcases e with ⟨u, v⟩
        have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
        rw [← hunion] at hu hv
        simp only [E0, E1, Ec, Finset.mem_union, Finset.mem_filter]
        rcases Finset.mem_union.mp hu with hu0 | hu1 <;>
          rcases Finset.mem_union.mp hv with hv0 | hv1
        · left; left; refine ⟨(mem_inducedEdges.mpr he), fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · right; refine ⟨(mem_inducedEdges.mpr he), ⟨u, Sym2.mem_mk_left u v, hu0⟩,
            ⟨v, Sym2.mem_mk_right u v, hv1⟩⟩
        · right; refine ⟨(mem_inducedEdges.mpr he), ⟨v, Sym2.mem_mk_right u v, hv0⟩,
            ⟨u, Sym2.mem_mk_left u v, hu1⟩⟩
        · left; right; refine ⟨(mem_inducedEdges.mpr he), fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      have hE_card : (inducedEdges (k + 1) S).card ≤ E0.card + E1.card + Ec.card :=
        le_trans (Finset.card_le_card hE_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      -- Map S0 and S1 to Fin k -> Bool by deleting coordinate i
      let del : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun v j => v (i.succAbove j)
      have hdel_inj0 : Set.InjOn del S0 := by
        intro u hu v hv huv
        simp only [S0, Finset.mem_coe, Finset.mem_filter] at hu hv
        ext j
        by_cases hj : j = i
        · subst hj; rw [hu.2, hv.2]
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun huv j'
      have hdel_inj1 : Set.InjOn del S1 := by
        intro u hu v hv huv
        simp only [S1, Finset.mem_coe, Finset.mem_filter] at hu hv
        ext j
        by_cases hj : j = i
        · subst hj; rw [hu.2, hv.2]
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun huv j'
      have hdel_adj : ∀ {u v : Fin (k + 1) → Bool}, u i = v i →
          (cubeGraph (k + 1)).Adj u v → (cubeGraph k).Adj (del u) (del v) := by
        intro u v huv hadj
        simp only [cubeGraph] at hadj ⊢
        have hbij : (Finset.univ.filter fun j : Fin k => del u j ≠ del v j).card =
            (Finset.univ.filter fun j : Fin (k + 1) => u j ≠ v j).card := by
          refine Finset.card_bij (fun j _ => i.succAbove j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, del] at hj ⊢
            exact hj
          · intro a _ b _ hab
            exact Fin.succAbove_right_injective hab
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hji : j ≠ i := by
              intro h; subst h; exact hj huv
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
            exact ⟨j', by simp [del, hj], rfl⟩
        rw [hbij, hadj]
      have hE0_le : E0.card ≤ hartEdges S0.card := by
        have hmap : E0.card ≤ (inducedEdges k (S0.image del)).card := by
          refine Finset.card_le_card_of_injOn (Sym2.map del) ?_ ?_
          · intro e he
            simp only [E0, Finset.mem_coe, Finset.mem_filter] at he
            rcases e with ⟨u, v⟩
            have he' := mem_inducedEdges.mp he.1
            have hu : u ∈ S0 := he.2 u (Sym2.mem_mk_left u v)
            have hv : v ∈ S0 := he.2 v (Sym2.mem_mk_right u v)
            have hui : u i = false := (Finset.mem_filter.mp hu).2
            have hvi : v i = false := (Finset.mem_filter.mp hv).2
            rw [Finset.mem_coe, mem_inducedEdges]
            refine ⟨hdel_adj (hui.trans hvi.symm) he'.1, fun w hw => ?_⟩
            simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image_of_mem del hu
            · exact Finset.mem_image_of_mem del hv
          · intro e1 he1 e2 he2 h12
            simp only [E0, Finset.mem_coe, Finset.mem_filter] at he1 he2
            rcases e1 with ⟨u1, v1⟩
            rcases e2 with ⟨u2, v2⟩
            have hu1 : u1 ∈ S0 := he1.2 u1 (Sym2.mem_mk_left u1 v1)
            have hv1 : v1 ∈ S0 := he1.2 v1 (Sym2.mem_mk_right u1 v1)
            have hu2 : u2 ∈ S0 := he2.2 u2 (Sym2.mem_mk_left u2 v2)
            have hv2 : v2 ∈ S0 := he2.2 v2 (Sym2.mem_mk_right u2 v2)
            simp only [Sym2.map_pair_eq, Sym2.eq_iff] at h12
            rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hdel_inj0 hu1 hu2 h1, hdel_inj0 hv1 hv2 h2]
            · rw [hdel_inj0 hu1 hv2 h1, hdel_inj0 hv1 hu2 h2]
              exact Sym2.eq_swap
        have hcard0 : (S0.image del).card = S0.card := Finset.card_image_of_injOn hdel_inj0
        have hih0 := ih (S0.image del)
        rw [hcard0] at hih0
        exact le_trans hmap hih0
      have hE1_le : E1.card ≤ hartEdges S1.card := by
        have hmap : E1.card ≤ (inducedEdges k (S1.image del)).card := by
          refine Finset.card_le_card_of_injOn (Sym2.map del) ?_ ?_
          · intro e he
            simp only [E1, Finset.mem_coe, Finset.mem_filter] at he
            rcases e with ⟨u, v⟩
            have he' := mem_inducedEdges.mp he.1
            have hu : u ∈ S1 := he.2 u (Sym2.mem_mk_left u v)
            have hv : v ∈ S1 := he.2 v (Sym2.mem_mk_right u v)
            have hui : u i = true := (Finset.mem_filter.mp hu).2
            have hvi : v i = true := (Finset.mem_filter.mp hv).2
            rw [Finset.mem_coe, mem_inducedEdges]
            refine ⟨hdel_adj (hui.trans hvi.symm) he'.1, fun w hw => ?_⟩
            simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image_of_mem del hu
            · exact Finset.mem_image_of_mem del hv
          · intro e1 he1 e2 he2 h12
            simp only [E1, Finset.mem_coe, Finset.mem_filter] at he1 he2
            rcases e1 with ⟨u1, v1⟩
            rcases e2 with ⟨u2, v2⟩
            have hu1 : u1 ∈ S1 := he1.2 u1 (Sym2.mem_mk_left u1 v1)
            have hv1 : v1 ∈ S1 := he1.2 v1 (Sym2.mem_mk_right u1 v1)
            have hu2 : u2 ∈ S1 := he2.2 u2 (Sym2.mem_mk_left u2 v2)
            have hv2 : v2 ∈ S1 := he2.2 v2 (Sym2.mem_mk_right u2 v2)
            simp only [Sym2.map_pair_eq, Sym2.eq_iff] at h12
            rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hdel_inj1 hu1 hu2 h1, hdel_inj1 hv1 hv2 h2]
            · rw [hdel_inj1 hu1 hv2 h1, hdel_inj1 hv1 hu2 h2]
              exact Sym2.eq_swap
        have hcard1 : (S1.image del).card = S1.card := Finset.card_image_of_injOn hdel_inj1
        have hih1 := ih (S1.image del)
        rw [hcard1] at hih1
        exact le_trans hmap hih1
      -- Bound Ec by min S0.card S1.card
      have hEc_pair : ∀ {u v : Fin (k + 1) → Bool}, (cubeGraph (k + 1)).Adj u v →
          u ∈ S0 → v ∈ S1 → v = Function.update u i true := by
        intro u v hadj hu hv
        have hui : u i = false := (Finset.mem_filter.mp hu).2
        have hvi : v i = true := (Finset.mem_filter.mp hv).2
        have hdiff_i : i ∈ Finset.univ.filter (fun j => u j ≠ v j) := by
          simp [hui, hvi]
        have hcard1 : (Finset.univ.filter (fun j => u j ≠ v j)).card = 1 := hadj
        have hsub : Finset.univ.filter (fun j => u j ≠ v j) = {i} := by
          rw [Finset.card_eq_one] at hcard1
          obtain ⟨j, hj⟩ := hcard1
          rw [hj] at hdiff_i
          have hij : i = j := Finset.mem_singleton.mp hdiff_i
          rw [hj, hij]
        ext j
        by_cases hj : j = i
        · subst hj; simp [hvi]
        · have hj_not : j ∉ Finset.univ.filter (fun l => u l ≠ v l) := by
            rw [hsub, Finset.mem_singleton]; exact hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj_not
          simp [Function.update, hj, hj_not]
      have hEc_le0 : Ec.card ≤ S0.card := by
        have hinj : ∀ e ∈ Ec, ∃ u ∈ S0, u ∈ e := by
          intro e he
          obtain ⟨u, hue, huS⟩ := (Finset.mem_filter.mp he).2.1
          exact ⟨u, huS, hue⟩
        choose f hf0 hfe using fun e (he : e ∈ Ec) => hinj e he
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ Ec then f e h else x) ?_ ?_
        · intro e he
          simp only [Finset.mem_coe] at he ⊢
          simp [he, hf0 e he]
        · intro e1 he1 e2 he2 heq
          simp only [Finset.mem_coe] at he1 he2
          simp only [he1, he2, ↓reduceDIte] at heq
          have he1_f := Finset.mem_filter.mp he1
          have he2_f := Finset.mem_filter.mp he2
          obtain ⟨v1, hv1e, hv1S⟩ := he1_f.2.2
          obtain ⟨v2, hv2e, hv2S⟩ := he2_f.2.2
          have h1_mem : f e1 he1 ∈ e1 := hfe e1 he1
          have h2_mem : f e2 he2 ∈ e2 := hfe e2 he2
          have hne1 : f e1 he1 ≠ v1 := by
            intro h; rw [← h] at hv1S
            exact Finset.disjoint_left.mp hdisj (hf0 e1 he1) hv1S
          have hne2 : f e2 he2 ≠ v2 := by
            intro h; rw [← h] at hv2S
            exact Finset.disjoint_left.mp hdisj (hf0 e2 he2) hv2S
          have he1_eq : e1 = s(f e1 he1, v1) := sym2_eq_mk_of_mem h1_mem hv1e hne1
          have he2_eq : e2 = s(f e2 he2, v2) := sym2_eq_mk_of_mem h2_mem hv2e hne2
          have hadj1 : (cubeGraph (k + 1)).Adj (f e1 he1) v1 := by
            have := (mem_inducedEdges.mp he1_f.1).1
            rw [he1_eq] at this; exact this
          have hadj2 : (cubeGraph (k + 1)).Adj (f e2 he2) v2 := by
            have := (mem_inducedEdges.mp he2_f.1).1
            rw [he2_eq] at this; exact this
          have hv1_eq := hEc_pair hadj1 (hf0 e1 he1) hv1S
          have hv2_eq := hEc_pair hadj2 (hf0 e2 he2) hv2S
          have he1_eq' : e1 = s(f e1 he1, Function.update (f e1 he1) i true) :=
            he1_eq.trans (by rw [hv1_eq])
          have he2_eq' : e2 = s(f e2 he2, Function.update (f e2 he2) i true) :=
            he2_eq.trans (by rw [hv2_eq])
          rw [he1_eq', he2_eq', heq]
      have hEc_le1 : Ec.card ≤ S1.card := by
        have hinj : ∀ e ∈ Ec, ∃ v ∈ S1, v ∈ e := by
          intro e he
          obtain ⟨v, hve, hvS⟩ := (Finset.mem_filter.mp he).2.2
          exact ⟨v, hvS, hve⟩
        choose g hg1 hge using fun e (he : e ∈ Ec) => hinj e he
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ Ec then g e h else y) ?_ ?_
        · intro e he
          simp only [Finset.mem_coe] at he ⊢
          simp [he, hg1 e he]
        · intro e1 he1 e2 he2 heq
          simp only [Finset.mem_coe] at he1 he2
          simp only [he1, he2, ↓reduceDIte] at heq
          have he1_f := Finset.mem_filter.mp he1
          have he2_f := Finset.mem_filter.mp he2
          obtain ⟨u1, hu1e, hu1S⟩ := he1_f.2.1
          obtain ⟨u2, hu2e, hu2S⟩ := he2_f.2.1
          have h1_mem : g e1 he1 ∈ e1 := hge e1 he1
          have h2_mem : g e2 he2 ∈ e2 := hge e2 he2
          have hne1 : u1 ≠ g e1 he1 := by
            intro h
            exact Finset.disjoint_left.mp hdisj hu1S (by rw [h]; exact hg1 e1 he1)
          have hne2 : u2 ≠ g e2 he2 := by
            intro h
            exact Finset.disjoint_left.mp hdisj hu2S (by rw [h]; exact hg1 e2 he2)
          have he1_eq : e1 = s(u1, g e1 he1) := sym2_eq_mk_of_mem hu1e h1_mem hne1
          have he2_eq : e2 = s(u2, g e2 he2) := sym2_eq_mk_of_mem hu2e h2_mem hne2
          have hadj1 : (cubeGraph (k + 1)).Adj u1 (g e1 he1) := by
            have := (mem_inducedEdges.mp he1_f.1).1
            rw [he1_eq] at this; exact this
          have hadj2 : (cubeGraph (k + 1)).Adj u2 (g e2 he2) := by
            have := (mem_inducedEdges.mp he2_f.1).1
            rw [he2_eq] at this; exact this
          have hu1_eq : u1 = Function.update (g e1 he1) i false := by
            have h1 := hEc_pair hadj1 hu1S (hg1 e1 he1)
            ext j
            by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hu1S).2]
            · have := congrFun h1 j
              simp [Function.update, hj] at this ⊢
              exact this.symm
          have hu2_eq : u2 = Function.update (g e2 he2) i false := by
            have h2 := hEc_pair hadj2 hu2S (hg1 e2 he2)
            ext j
            by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hu2S).2]
            · have := congrFun h2 j
              simp [Function.update, hj] at this ⊢
              exact this.symm
          have he1_eq' : e1 = s(Function.update (g e1 he1) i false, g e1 he1) :=
            he1_eq.trans (by rw [hu1_eq])
          have he2_eq' : e2 = s(Function.update (g e2 he2) i false, g e2 he2) :=
            he2_eq.trans (by rw [hu2_eq])
          rw [he1_eq', he2_eq', heq]
      have hEc_le : Ec.card ≤ min S0.card S1.card := le_min hEc_le0 hEc_le1
      calc (inducedEdges (k + 1) S).card
          ≤ E0.card + E1.card + Ec.card := hE_card
        _ ≤ hartEdges S0.card + hartEdges S1.card + min S0.card S1.card := by omega
        _ ≤ hartEdges (S0.card + S1.card) := hartEdges_add_ge S0.card S1.card
        _ = hartEdges S.card := by rw [hcard_split]

/-! ### Part 3: Achievability (Lower Bound) -/

private def toVertex (k n : ℕ) : Fin k → Bool :=
  fun i => Nat.testBit n i.1

private lemma testBit_lt_two_pow {n m k : ℕ} (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : ∀ i : Fin k, Nat.testBit n i.1 = Nat.testBit m i.1) : n = m := by
  induction k generalizing n m with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    have hm0 : m = 0 := by simpa using hm
    omega
  | succ k ih =>
    have h0 : Nat.testBit n 0 = Nat.testBit m 0 := h ⟨0, Nat.zero_lt_succ k⟩
    have hn' : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    have hm' : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hdiv : n / 2 = m / 2 := by
      apply ih hn' hm'
      intro i
      have hi := h i.succ
      simpa [Nat.testBit_succ] using hi
    have hmod : n % 2 = m % 2 := by
      simp only [Nat.testBit_zero] at h0
      rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn0 <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm0 <;> simp_all
    omega

private lemma bitWeight_eq_card_testBit (n k : ℕ) (hn : n < 2 ^ k) :
    bitWeight n = (Finset.univ.filter fun i : Fin k => Nat.testBit n i.1 = true).card := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [bitWeight_zero]
  | succ k ih =>
    have hn' : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    have hih := ih (n / 2) hn'
    have hsplit : (Finset.univ.filter fun i : Fin (k + 1) => Nat.testBit n i.1 = true).card =
        (if Nat.testBit n 0 then 1 else 0) +
        (Finset.univ.filter fun i : Fin k => Nat.testBit (n / 2) i.1 = true).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Nat.testBit_succ]
      rfl
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have hn_eq : n = 2 * (n / 2) := by omega
      rw [hn_eq, bitWeight_two_mul, ← hn_eq, hih]
      have h0 : Nat.testBit n 0 = false := by simp [Nat.testBit_zero, hm]
      rw [hsplit, h0]
      simp
    · have hn_eq : n = 2 * (n / 2) + 1 := by omega
      rw [hn_eq, bitWeight_two_mul_add_one, ← hn_eq, hih]
      have h0 : Nat.testBit n 0 = true := by simp [Nat.testBit_zero, hm]
      rw [hsplit, h0]
      simp [add_comm]

private lemma testBit_sub_two_pow (i j : ℕ) (hi : Nat.testBit j i = true) :
    2 ^ i ≤ j ∧ ∀ t : ℕ, Nat.testBit (j - 2 ^ i) t = if t = i then false else Nat.testBit j t := by
  induction i generalizing j with
  | zero =>
    have hj : j % 2 = 1 := by
      simpa [Nat.testBit_zero] using hi
    refine ⟨by omega, fun t => ?_⟩
    cases t with
    | zero =>
      have hj1 : (j - 1) % 2 = 0 := by omega
      simp [Nat.testBit_zero, hj1]
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero,
        Nat.testBit_succ]
      have hj_eq : j = 2 * (j / 2) + 1 := by linarith [Nat.div_add_mod j 2]
      have hdiv1 : (j - 1) / 2 = j / 2 := by
        conv_lhs => rw [hj_eq, Nat.add_sub_cancel]
        exact Nat.mul_div_right (j / 2) (by omega)
      rw [hdiv1]
  | succ i ih =>
    have hi' : Nat.testBit (j / 2) i = true := by
      simpa [Nat.testBit_succ] using hi
    obtain ⟨hle, hbit⟩ := ih (j / 2) hi'
    have hpow : 2 ^ (i + 1) ≤ j := by
      calc 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
        _ ≤ (j / 2) * 2 := Nat.mul_le_mul_right 2 hle
        _ ≤ j := by rw [mul_comm]; exact Nat.mul_div_le j 2
    refine ⟨hpow, fun t => ?_⟩
    have hdiv : (j - 2 ^ (i + 1)) / 2 = j / 2 - 2 ^ i := by
      have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
      rw [h2, Nat.sub_mul_div]
    have hmod : (j - 2 ^ (i + 1)) % 2 = j % 2 := by
      have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
      have hpow2 : 2 * 2 ^ i ≤ j := by rw [← h2]; exact hpow
      have hsub : j = (j - 2 * 2 ^ i) + 2 * 2 ^ i := (Nat.sub_add_cancel hpow2).symm
      rw [h2]
      conv_rhs => rw [hsub, Nat.add_mul_mod_self_left]
    cases t with
    | zero =>
      simp [Nat.testBit_zero, hmod]
    | succ t' =>
      simp only [Nat.succ.injEq, Nat.testBit_succ, hdiv]
      exact hbit t'

private lemma cube_achievable (k m : ℕ) (hm : m ≤ 2 ^ k) :
    ∃ (H : (cubeGraph k).Subgraph),
      H.verts.ncard = m ∧ H.edgeSet.ncard = hartEdges m := by
  let S : Finset (Fin k → Bool) := (Finset.range m).image (toVertex k)
  have hinj : Set.InjOn (toVertex k) (Finset.range m) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    exact testBit_lt_two_pow (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) (congrFun hab)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let H : (cubeGraph k).Subgraph :=
    { verts := (S : Set (Fin k → Bool))
      Adj := fun u v => u ∈ S ∧ v ∈ S ∧ (cubeGraph k).Adj u v
      adj_sub := fun h => h.2.2
      edge_vert := fun h => h.1
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, (cubeGraph k).symm.symm _ _ h.2.2⟩⟩ }
  have hverts : H.verts.ncard = m := by
    change (S : Set (Fin k → Bool)).ncard = m
    rw [Set.ncard_coe_finset, hS_card]
  have hedges_sub : H.edgeSet ⊆ (inducedEdges k S : Set (Sym2 (Fin k → Bool))) := by
    intro e he
    rw [Finset.mem_coe, mem_inducedEdges]
    refine ⟨SimpleGraph.Subgraph.edgeSet_subset H he, fun v hv => ?_⟩
    rcases e with ⟨u, w⟩
    have hadj : H.Adj u w := he
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hadj.1
    · exact hadj.2.1
  have hedges_sup : (inducedEdges k S : Set (Sym2 (Fin k → Bool))) ⊆ H.edgeSet := by
    intro e he
    rw [Finset.mem_coe, mem_inducedEdges] at he
    rcases e with ⟨u, v⟩
    exact ⟨he.2 u (Sym2.mem_mk_left u v), he.2 v (Sym2.mem_mk_right u v), he.1⟩
  have hedges_eq : H.edgeSet = (inducedEdges k S : Set (Sym2 (Fin k → Bool))) :=
    Set.Subset.antisymm hedges_sub hedges_sup
  have hncard_eq : H.edgeSet.ncard = (inducedEdges k S).card := by
    rw [hedges_eq, Set.ncard_coe_finset]
  let P : Finset (Σ j : ℕ, Fin k) :=
    (Finset.range m).sigma (fun j => Finset.univ.filter fun i : Fin k => Nat.testBit j i.1 = true)
  have hP_card : P.card = hartEdges m := by
    rw [Finset.card_sigma, hartEdges]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact (bitWeight_eq_card_testBit j k (lt_of_lt_of_le hj hm)).symm
  have hP_inj : P.card ≤ (inducedEdges k S).card := by
    let f : (Σ j : ℕ, Fin k) → Sym2 (Fin k → Bool) :=
      fun p => s(toVertex k (p.1 - 2 ^ p.2.1), toVertex k p.1)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hj, hi⟩
      obtain ⟨hpow_le, hbit_eq⟩ := testBit_sub_two_pow p.2.1 p.1 hi
      have hlt_j : p.1 - 2 ^ p.2.1 < p.1 :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hpow_le) (Nat.two_pow_pos _)
      have hmem1 : toVertex k (p.1 - 2 ^ p.2.1) ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_trans hlt_j hj))
      have hmem2 : toVertex k p.1 ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
      have hadj : (cubeGraph k).Adj (toVertex k (p.1 - 2 ^ p.2.1)) (toVertex k p.1) := by
        dsimp only [cubeGraph]
        have hdiff : Finset.univ.filter (fun l : Fin k =>
            toVertex k (p.1 - 2 ^ p.2.1) l ≠ toVertex k p.1 l) = {p.2} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          dsimp only [toVertex]
          rw [hbit_eq l.1]
          by_cases hl : l = p.2
          · subst hl; rw [if_pos rfl, hi]; exact ⟨fun _ => rfl, fun _ => Bool.false_ne_true⟩
          · have hl' : l.1 ≠ p.2.1 := Fin.val_ne_of_ne hl
            rw [if_neg hl']
            exact ⟨fun h => (h rfl).elim, fun h => (hl h).elim⟩
        rw [hdiff, Finset.card_singleton]
      rw [Finset.mem_coe, mem_inducedEdges]
      refine ⟨hadj, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    · intro p1 hp1 p2 hp2 heq
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨hj1, hi1⟩
      rcases hp2 with ⟨hj2, hi2⟩
      obtain ⟨hpow1, _⟩ := testBit_sub_two_pow p1.2.1 p1.1 hi1
      obtain ⟨hpow2, _⟩ := testBit_sub_two_pow p2.2.1 p2.1 hi2
      have hlt1 : p1.1 - 2 ^ p1.2.1 < p1.1 :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hpow1) (Nat.two_pow_pos _)
      have hlt2 : p2.1 - 2 ^ p2.2.1 < p2.1 :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hpow2) (Nat.two_pow_pos _)
      have hinj_full : ∀ a b, a < 2 ^ k → b < 2 ^ k → toVertex k a = toVertex k b → a = b :=
        fun a b ha hb hab => testBit_lt_two_pow ha hb (congrFun hab)
      simp only [f, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hj_eq : p1.1 = p2.1 :=
          hinj_full p1.1 p2.1 (lt_of_lt_of_le hj1 hm) (lt_of_lt_of_le hj2 hm) hb
        have hsub_eq : p1.1 - 2 ^ p1.2.1 = p2.1 - 2 ^ p2.2.1 :=
          hinj_full _ _ (lt_trans hlt1 (lt_of_lt_of_le hj1 hm))
            (lt_trans hlt2 (lt_of_lt_of_le hj2 hm)) ha
        rw [hj_eq] at hpow1 hsub_eq
        have hpow_eq : 2 ^ p1.2.1 = 2 ^ p2.2.1 := by omega
        have hi_eq : p1.2 = p2.2 := Fin.ext (Nat.pow_right_injective (by omega) hpow_eq)
        rcases p1 with ⟨j1, i1⟩; rcases p2 with ⟨j2, i2⟩
        simp only at hj_eq hi_eq
        subst hj_eq; subst hi_eq; rfl
      · have h1 : p1.1 - 2 ^ p1.2.1 = p2.1 :=
          hinj_full _ _ (lt_trans hlt1 (lt_of_lt_of_le hj1 hm)) (lt_of_lt_of_le hj2 hm) ha
        have h2 : p1.1 = p2.1 - 2 ^ p2.2.1 :=
          hinj_full _ _ (lt_of_lt_of_le hj1 hm) (lt_trans hlt2 (lt_of_lt_of_le hj2 hm)) hb
        omega
  have hle : (inducedEdges k S).card ≤ hartEdges m := by
    rw [← hS_card]
    exact cube_upper_bound k S
  exact ⟨H, hverts, by rw [hncard_eq]; omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k s hk hs1 hs2
  have hk_ge2 : 2 ≤ k := by
    rcases hk with ⟨m, rfl⟩
    by_contra hlt
    have hm : m = 0 := by omega
    subst hm
    simp at hs2
    omega
  have hm_le : 2 ^ (k - 1) + s ≤ 2 ^ k := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  refine ⟨?_, cube_achievable k (2 ^ (k - 1) + s) hm_le, ?_, ?_⟩
  · intro H hverts
    let _ : Fintype H.verts := Fintype.ofFinite _
    let S : Finset (Fin k → Bool) := H.verts.toFinset
    have hS_card : S.card = 2 ^ (k - 1) + s := by
      rw [Set.toFinset_card]
      simpa [Set.ncard_eq_toFinset_card] using hverts
    have hedges_sub : H.edgeSet ⊆ (inducedEdges k S : Set (Sym2 (Fin k → Bool))) := by
      intro e he
      rw [Finset.mem_coe, mem_inducedEdges]
      refine ⟨SimpleGraph.Subgraph.edgeSet_subset H he, fun v hv => ?_⟩
      rw [Set.mem_toFinset]
      induction e using Sym2.ind with
      | _ u w =>
        have hadj : H.Adj u w := he
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact H.edge_vert hadj
        · exact H.edge_vert (H.symm.symm _ _ hadj)
    calc H.edgeSet.ncard
        ≤ (inducedEdges k S : Set (Sym2 (Fin k → Bool))).ncard :=
          Set.ncard_le_ncard hedges_sub (Set.toFinite _)
      _ = (inducedEdges k S).card := Set.ncard_coe_finset _
      _ ≤ hartEdges S.card := cube_upper_bound k S
      _ = hartEdges (2 ^ (k - 1) + s) := by rw [hS_card]
  · have hs_le : s ≤ 2 ^ (k - 1) := by omega
    rw [hartEdges_two_pow_add (k - 1) s hs_le, show k - 1 - 1 = k - 2 by omega]
  · intro hk6 hs_eq
    subst hs_eq
    exact logb_strict_lt k hk hk6
