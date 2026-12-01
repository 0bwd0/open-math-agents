import OMAStatements.S_oeis_a121255

namespace OMA.Proof_oeis_a121255

open OMA.S_oeis_a121255
open PowerSeries

/-! ### Part 1: States outside `{0, 3, 12, 15}` never yield cycle weight `10` -/

private def inA (s : Pair) : Bool :=
  s == 0 || s == 3 || s == 12 || s == 15

private def pot (s : Pair) : Fin 4 :=
  if s == 1 || s == 2 || s == 4 || s == 8 then 1
  else if s == 7 || s == 11 || s == 13 || s == 14 then 2
  else 0

private lemma unitSteps_outA :
    ∀ s : Pair, inA s = false →
      ∀ u ∈ unitSteps s, inA u.1 = false ∧ (pot s).val + u.2 ≡ (pot u.1).val [MOD 4] := by
  decide

private lemma walks_outA_mod4 (n : ℕ) :
    ∀ s : Pair, inA s = false →
      ∀ v ∈ walks n s, inA v.1 = false ∧ (pot s).val + v.2 ≡ (pot v.1).val [MOD 4] := by
  induction n with
  | zero =>
    intro s hs v hv
    simp only [walks, List.mem_singleton] at hv
    subst hv
    exact ⟨hs, by simp [Nat.ModEq]⟩
  | succ n ih =>
    intro s hs v hv
    simp only [walks, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨u, hu, w, hw, rfl⟩
    have hu_prop := unitSteps_outA s hs u hu
    have hw_prop := ih u.1 hu_prop.1 w hw
    refine ⟨hw_prop.1, ?_⟩
    have h1 := hu_prop.2
    have h2 := hw_prop.2
    simp only [Nat.ModEq] at h1 h2 ⊢
    omega

private lemma count_outA_eq_zero (n : ℕ) (s : Pair) (hs : inA s = false) :
    (walks n s).count (s, 10) = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  have hmod := (walks_outA_mod4 n s hs (s, 10) hmem).2
  simp only [Nat.ModEq] at hmod
  omega

/-! ### Part 2: Transfer matrix on `A = {0, 3, 12, 15}` over `ℤ[x]/(x^11)` -/

private def mapIdx : Fin 4 → Pair
  | 0 => 0
  | 1 => 3
  | 2 => 12
  | 3 => 15

private abbrev Poly11 := Fin 11 → ℤ

private def pZero : Poly11 := fun _ => 0

private def pOne : Poly11 := fun d => if d.val = 0 then 1 else 0

private def pAdd (f g : Poly11) : Poly11 := fun d => f d + g d

private def pSub (f g : Poly11) : Poly11 := fun d => f d - g d

private def pNeg (f : Poly11) : Poly11 := fun d => -f d

private def pMul (f g : Poly11) : Poly11 := fun d =>
  ∑ i : Fin 11, if i.val ≤ d.val then f i * g ⟨d.val - i.val, by omega⟩ else 0

private lemma pMul_eq_sum_univ (f g : Poly11) (d : Fin 11) :
    pMul f g d = ∑ i : Fin 11, if i.val ≤ d.val then f i * g ⟨d.val - i.val, by omega⟩ else 0 :=
  rfl

private lemma pMul_eq_double_sum (f g : Poly11) (d : Fin 11) :
    pMul f g d = ∑ i : Fin 11, ∑ j : Fin 11, if i.val + j.val = d.val then f i * g j else 0 := by
  dsimp [pMul]
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ d.val
  · rw [if_pos hi, Finset.sum_eq_single ⟨d.val - i.val, by omega⟩]
    · simp [show i.val + (d.val - i.val) = d.val by omega]
    · intro j _ hne
      rw [if_neg]
      intro heq
      apply hne
      ext
      dsimp
      omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro j _
    rw [if_neg]
    omega

private lemma pMul_comm (f g : Poly11) : pMul f g = pMul g f := by
  ext d
  rw [pMul_eq_double_sum, pMul_eq_double_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm i.val j.val]
  split_ifs <;> ring

private lemma pMul_add (f g h : Poly11) : pMul f (pAdd g h) = pAdd (pMul f g) (pMul f h) := by
  ext d
  dsimp [pMul, pAdd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma pAdd_mul (f g h : Poly11) : pMul (pAdd f g) h = pAdd (pMul f h) (pMul g h) := by
  rw [pMul_comm, pMul_add, pMul_comm h f, pMul_comm h g]

private lemma pMul_sub (f g h : Poly11) : pMul f (pSub g h) = pSub (pMul f g) (pMul f h) := by
  ext d
  dsimp [pMul, pSub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma pSub_mul (f g h : Poly11) : pMul (pSub f g) h = pSub (pMul f h) (pMul g h) := by
  rw [pMul_comm, pMul_sub, pMul_comm h f, pMul_comm h g]

private lemma pMul_assoc (f g h : Poly11) : pMul (pMul f g) h = pMul f (pMul g h) := by
  ext d
  rw [pMul_eq_double_sum, pMul_eq_double_sum]
  have h_ite_sum : ∀ (P : Prop) [Decidable P] (F : Fin 11 → ℤ),
      (if P then ∑ x : Fin 11, F x else 0) = ∑ x : Fin 11, if P then F x else 0 := by
    intro P _ F; split_ifs <;> simp
  have hcollapse1 : ∀ k a b : Fin 11,
      (∑ i : Fin 11, if i.val + k.val = d.val then
        (if a.val + b.val = i.val then f a * g b * h k else 0) else 0) =
        if a.val + b.val + k.val = d.val then f a * g b * h k else 0 := by
    intro k a b
    by_cases hab : a.val + b.val < 11
    · rw [Finset.sum_eq_single ⟨a.val + b.val, hab⟩]
      · simp
      · intro i _ hne
        by_cases h1 : i.val + k.val = d.val
        · rw [if_pos h1, if_neg]
          intro h2; apply hne; ext; dsimp; omega
        · rw [if_neg h1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero, if_neg (by omega)]
      intro i _
      by_cases h1 : i.val + k.val = d.val
      · rw [if_pos h1, if_neg (by omega)]
      · rw [if_neg h1]
  have hcollapse2 : ∀ a b c : Fin 11,
      (∑ i : Fin 11, if a.val + i.val = d.val then
        (if b.val + c.val = i.val then f a * (g b * h c) else 0) else 0) =
        if a.val + b.val + c.val = d.val then f a * g b * h c else 0 := by
    intro a b c
    by_cases hbc : b.val + c.val < 11
    · rw [Finset.sum_eq_single ⟨b.val + c.val, hbc⟩]
      · simp [add_assoc, mul_assoc]
      · intro i _ hne
        by_cases h1 : a.val + i.val = d.val
        · rw [if_pos h1, if_neg]
          intro h2; apply hne; ext; dsimp; omega
        · rw [if_neg h1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero, if_neg (by omega)]
      intro i _
      by_cases h1 : a.val + i.val = d.val
      · rw [if_pos h1, if_neg (by omega)]
      · rw [if_neg h1]
  have lhs_eq : (∑ i : Fin 11, ∑ k : Fin 11, if i.val + k.val = d.val then pMul f g i * h k else 0) =
      ∑ a : Fin 11, ∑ b : Fin 11, ∑ c : Fin 11,
        if a.val + b.val + c.val = d.val then f a * g b * h c else 0 := by
    simp only [pMul_eq_double_sum, Finset.sum_mul, ite_mul, zero_mul, h_ite_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin 11, ∑ i : Fin 11, ∑ a : Fin 11, ∑ b : Fin 11,
        if i.val + k.val = d.val then (if a.val + b.val = i.val then f a * g b * h k else 0) else 0) =
        ∑ k : Fin 11, ∑ a : Fin 11, ∑ b : Fin 11,
          if a.val + b.val + k.val = d.val then f a * g b * h k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => hcollapse1 k a b
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have rhs_eq : (∑ a : Fin 11, ∑ i : Fin 11, if a.val + i.val = d.val then f a * pMul g h i else 0) =
      ∑ a : Fin 11, ∑ b : Fin 11, ∑ c : Fin 11,
        if a.val + b.val + c.val = d.val then f a * g b * h c else 0 := by
    simp only [pMul_eq_double_sum, Finset.mul_sum, mul_ite, mul_zero, h_ite_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => hcollapse2 a b c
  rw [lhs_eq, rhs_eq]

private abbrev Mat4 := Fin 4 → Fin 4 → Poly11

private def mOne : Mat4 := fun i j => if i = j then pOne else pZero

private def mAdd (A B : Mat4) : Mat4 := fun i j => pAdd (A i j) (B i j)

private def mSub (A B : Mat4) : Mat4 := fun i j => pSub (A i j) (B i j)

private def mSMul (c : Poly11) (A : Mat4) : Mat4 := fun i j => pMul c (A i j)

private def mMul (A B : Mat4) : Mat4 := fun i j =>
  pAdd (pAdd (pMul (A i 0) (B 0 j)) (pMul (A i 1) (B 1 j)))
       (pAdd (pMul (A i 2) (B 2 j)) (pMul (A i 3) (B 3 j)))

private lemma mMul_add (A B C : Mat4) : mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  ext i j d
  simp only [mMul, mAdd, pAdd, pMul_add]
  ring

private lemma mMul_sub (A B C : Mat4) : mMul A (mSub B C) = mSub (mMul A B) (mMul A C) := by
  ext i j d
  simp only [mMul, mSub, pAdd, pSub, pMul_sub]
  ring

private lemma mMul_smul (A B : Mat4) (c : Poly11) : mMul A (mSMul c B) = mSMul c (mMul A B) := by
  ext i j d
  have h0 : pMul (A i 0) (pMul c (B 0 j)) = pMul c (pMul (A i 0) (B 0 j)) := by
    rw [← pMul_assoc, pMul_comm (A i 0) c, pMul_assoc]
  have h1 : pMul (A i 1) (pMul c (B 1 j)) = pMul c (pMul (A i 1) (B 1 j)) := by
    rw [← pMul_assoc, pMul_comm (A i 1) c, pMul_assoc]
  have h2 : pMul (A i 2) (pMul c (B 2 j)) = pMul c (pMul (A i 2) (B 2 j)) := by
    rw [← pMul_assoc, pMul_comm (A i 2) c, pMul_assoc]
  have h3 : pMul (A i 3) (pMul c (B 3 j)) = pMul c (pMul (A i 3) (B 3 j)) := by
    rw [← pMul_assoc, pMul_comm (A i 3) c, pMul_assoc]
  have hmat : mMul A (mSMul c B) i j = mSMul c (mMul A B) i j := by
    dsimp [mMul, mSMul]
    rw [h0, h1, h2, h3, ← pMul_add, ← pMul_add, ← pMul_add]
  exact congrFun hmat d

private lemma mMul_assoc (A B C : Mat4) : mMul (mMul A B) C = mMul A (mMul B C) := by
  ext i j d
  simp only [mMul, pAdd_mul, pMul_add, pMul_assoc, pAdd]
  ring

private lemma pMul_pOne (f : Poly11) : pMul f pOne = f := by
  ext d
  dsimp [pMul, pOne]
  rw [Finset.sum_eq_single d]
  · simp
  · intro i _ hne
    by_cases hi : i.val ≤ d.val
    · rw [if_pos hi, if_neg (fun h => hne (Fin.ext (by omega))), mul_zero]
    · rw [if_neg hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma pOne_pMul (f : Poly11) : pMul pOne f = f := by
  ext d
  dsimp [pMul, pOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hne
    have hiv : i.val ≠ 0 := fun h => hne (Fin.ext h)
    by_cases hi : i.val ≤ d.val
    · rw [if_pos hi, if_neg hiv, zero_mul]
    · rw [if_neg hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma pMul_pZero (f : Poly11) : pMul f pZero = pZero := by
  ext d; simp [pMul, pZero]

private lemma pZero_pMul (f : Poly11) : pMul pZero f = pZero := by
  ext d; simp [pMul, pZero]

private lemma mMul_one (A : Mat4) : mMul A mOne = A := by
  ext i j d
  fin_cases j <;> simp [mMul, mOne, pAdd, pZero, pMul_pOne, pMul_pZero]

private lemma one_mMul (A : Mat4) : mMul mOne A = A := by
  ext i j d
  fin_cases i <;> simp [mMul, mOne, pAdd, pZero, pOne_pMul, pZero_pMul]

private def M : Mat4 := fun i j d =>
  ((unitSteps (mapIdx i)).count (mapIdx j, d.val) : ℤ)

private def matPow (A : Mat4) : ℕ → Mat4
  | 0 => mOne
  | n + 1 => mMul (matPow A n) A

private lemma matPow_succ_left (A : Mat4) (n : ℕ) :
    matPow A (n + 1) = mMul A (matPow A n) := by
  induction n with
  | zero => simp [matPow, one_mMul, mMul_one]
  | succ n ih =>
    calc
      matPow A (n + 2) = mMul (matPow A (n + 1)) A := rfl
      _ = mMul (mMul A (matPow A n)) A := by rw [ih]
      _ = mMul A (mMul (matPow A n) A) := mMul_assoc A (matPow A n) A
      _ = mMul A (matPow A (n + 1)) := rfl

private lemma count_flatMap {α β : Type*} [BEq β] (L : List α) (f : α → List β) (b : β) :
    (L.flatMap f).count b = (L.map fun x => (f x).count b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma count_map_add_snd (L : List (Pair × ℕ)) (w1 : ℕ) (p : Pair) (d : ℕ) :
    (L.map fun v => (v.1, w1 + v.2)).count (p, d) =
      if w1 ≤ d then L.count (p, d - w1) else 0 := by
  induction L with
  | nil => simp
  | cons v L ih =>
    by_cases hw : w1 ≤ d
    · rw [List.map_cons, List.count_cons, ih, if_pos hw, if_pos hw, List.count_cons]
      have hbeq : ((v.1, w1 + v.2) == (p, d)) = (v == (p, d - w1)) := by
        rcases v with ⟨v1, v2⟩
        by_cases h1 : v1 = p <;> by_cases h2 : v2 = d - w1
        · subst h1
          subst h2
          have hadd : w1 + (d - w1) = d := by omega
          simp [hadd]
        · have hne : w1 + v2 ≠ d := by omega
          simp [h1, h2, hne]
        · simp [h1]
        · simp [h1]
      rw [hbeq]
    · rw [List.map_cons, List.count_cons, ih, if_neg hw, if_neg hw]
      have hneq : ((v.1, w1 + v.2) == (p, d)) = false := by
        rcases v with ⟨v1, v2⟩
        have hne : w1 + v2 ≠ d := by omega
        simp [hne]
      rw [hneq]
      simp

private lemma unitSteps_inA :
    ∀ i : Fin 4, ∀ u ∈ unitSteps (mapIdx i), ∃ k : Fin 4, u.1 = mapIdx k := by
  decide



private lemma mapIdx_inj : Function.Injective mapIdx := by
  decide

private lemma unitSteps_lt11 :
    ∀ i : Fin 4, ∀ u ∈ unitSteps (mapIdx i), (∃ k : Fin 4, u.1 = mapIdx k) ∧ u.2 < 11 := by
  decide

private lemma list_sum_map_eq_sum_count (L : List (Pair × ℕ)) (g : Pair × ℕ → ℤ)
    (hL : ∀ u ∈ L, (∃ k : Fin 4, u.1 = mapIdx k) ∧ u.2 < 11) :
    (L.map g).sum =
      ∑ k : Fin 4, ∑ w : Fin 11, (L.count (mapIdx k, w.val) : ℤ) * g (mapIdx k, w.val) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hL a (by simp)
    rcases ha with ⟨⟨k0, hk0⟩, hw0⟩
    have hL' : ∀ u ∈ L, (∃ k : Fin 4, u.1 = mapIdx k) ∧ u.2 < 11 :=
      fun u hu => hL u (by simp [hu])
    rw [List.map_cons, List.sum_cons, ih hL']
    have hcnt : ∀ k : Fin 4, ∀ w : Fin 11,
        (((a :: L).count (mapIdx k, w.val) : ℤ) * g (mapIdx k, w.val)) =
          (L.count (mapIdx k, w.val) : ℤ) * g (mapIdx k, w.val) +
            if k = k0 ∧ w = ⟨a.2, hw0⟩ then g a else 0 := by
      intro k w
      rw [List.count_cons]
      by_cases hkw : k = k0 ∧ w = ⟨a.2, hw0⟩
      · rcases hkw with ⟨hk, hw⟩
        subst hk
        subst hw
        have heq : (mapIdx k, (⟨a.2, hw0⟩ : Fin 11).val) = a := Prod.ext hk0.symm rfl
        have hbeq : (a == (mapIdx k, (⟨a.2, hw0⟩ : Fin 11).val)) = true := beq_iff_eq.mpr heq.symm
        rw [hbeq, if_pos rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul, heq,
          if_pos ⟨rfl, rfl⟩]
      · have hne : a ≠ (mapIdx k, w.val) := by
          intro heq
          apply hkw
          have h1 : mapIdx k0 = mapIdx k := hk0.symm.trans (congrArg Prod.fst heq)
          have h2 : a.2 = w.val := congrArg Prod.snd heq
          exact ⟨(mapIdx_inj h1).symm, Fin.ext h2.symm⟩
        have hbeq : (a == (mapIdx k, w.val)) = false := beq_false_of_ne hne
        simp [hbeq, hkw]
    simp_rw [hcnt, Finset.sum_add_distrib]
    have hsingle : (∑ k : Fin 4, ∑ w : Fin 11,
        if k = k0 ∧ w = ⟨a.2, hw0⟩ then g a else 0) = g a := by
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single ⟨a.2, hw0⟩]
        · simp
        · intro w _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro k _ hne
        rw [Finset.sum_eq_zero]
        intro w _
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    ring

private lemma walks_inA_zero :
    ∀ i j : Fin 4, ∀ d : Fin 11,
      ((walks 0 (mapIdx i)).count (mapIdx j, d.val) : ℤ) = matPow M 0 i j d := by
  decide

private lemma walks_inA_eq_matPow (n : ℕ) :
    ∀ i j : Fin 4, ∀ d : Fin 11,
      ((walks n (mapIdx i)).count (mapIdx j, d.val) : ℤ) = matPow M n i j d := by
  induction n with
  | zero => exact walks_inA_zero
  | succ n ih =>
    intro i j d
    rw [matPow_succ_left]
    dsimp only [walks]
    rw [count_flatMap]
    let g : Pair × ℕ → ℤ := fun u =>
      ∑ k : Fin 4, if u.1 = mapIdx k ∧ u.2 ≤ d.val then
        matPow M n k j ⟨d.val - u.2, by omega⟩ else 0
    have hmap : ∀ u ∈ unitSteps (mapIdx i),
        (((walks n u.1).map fun v => (v.1, u.2 + v.2)).count (mapIdx j, d.val) : ℤ) = g u := by
      intro u hu
      rcases unitSteps_inA i u hu with ⟨k, hku⟩
      rw [count_map_add_snd]
      have hsum : g u = if u.2 ≤ d.val then matPow M n k j ⟨d.val - u.2, by omega⟩ else 0 := by
        dsimp [g]
        rw [Finset.sum_eq_single k]
        · simp [hku]
        · intro k' _ hne
          rw [if_neg]
          intro h
          exact hne (mapIdx_inj (h.1.symm.trans hku))
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      split_ifs with hle
      · simpa [hku] using ih k j ⟨d.val - u.2, by omega⟩
      · rfl
    have hcast : (((unitSteps (mapIdx i)).map fun u =>
        ((walks n u.1).map fun v => (v.1, u.2 + v.2)).count (mapIdx j, d.val)).sum : ℤ) =
        ((unitSteps (mapIdx i)).map g).sum := by
      have hgen : ∀ L : List (Pair × ℕ), ∀ f1 : Pair × ℕ → ℕ, ∀ f2 : Pair × ℕ → ℤ,
          (∀ u ∈ L, (f1 u : ℤ) = f2 u) → ((L.map f1).sum : ℤ) = (L.map f2).sum := by
        intro L f1 f2 hf
        induction L with
        | nil => simp
        | cons a L ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [hf a (by simp), ihL (fun u hu => hf u (by simp [hu]))]
      exact hgen _ _ _ hmap
    rw [hcast, list_sum_map_eq_sum_count _ g (unitSteps_lt11 i)]
    have hg_eval : ∀ k : Fin 4, ∀ w : Fin 11,
        g (mapIdx k, w.val) = if w.val ≤ d.val then matPow M n k j ⟨d.val - w.val, by omega⟩ else 0 := by
      intro k w
      dsimp [g]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne
        rw [if_neg]
        intro h
        exact hne (mapIdx_inj h.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hg_eval]
    have hmul_eq : ∀ k : Fin 4,
        (∑ w : Fin 11, ((unitSteps (mapIdx i)).count (mapIdx k, w.val) : ℤ) *
          (if w.val ≤ d.val then matPow M n k j ⟨d.val - w.val, by omega⟩ else 0)) =
          pMul (M i k) (matPow M n k j) d := by
      intro k
      rw [pMul_eq_sum_univ]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp [M]
    simp_rw [hmul_eq, Fin.sum_univ_four]
    simp [mMul, pAdd]
    ring

/-! ### Part 3: Characteristic polynomial, recurrences, generating function, and closed form -/

private def trMat (A : Mat4) : Poly11 :=
  pAdd (pAdd (A 0 0) (A 1 1)) (pAdd (A 2 2) (A 3 3))

private def trPow (n : ℕ) : Poly11 := trMat (matPow M n)

private lemma trMat_add (A B : Mat4) : trMat (mAdd A B) = pAdd (trMat A) (trMat B) := by
  ext d; simp [trMat, mAdd, pAdd]; ring

private lemma trMat_sub (A B : Mat4) : trMat (mSub A B) = pSub (trMat A) (trMat B) := by
  ext d; simp [trMat, mSub, pAdd, pSub]; ring

private lemma trMat_smul (c : Poly11) (A : Mat4) : trMat (mSMul c A) = pMul c (trMat A) := by
  ext d; simp [trMat, mSMul, pAdd, pMul_add]

private lemma matPow_add (A : Mat4) (m n : ℕ) :
    matPow A (m + n) = mMul (matPow A m) (matPow A n) := by
  induction n with
  | zero => simp [matPow, mMul_one]
  | succ n ih =>
    calc
      matPow A (m + (n + 1)) = mMul (matPow A (m + n)) A := rfl
      _ = mMul (mMul (matPow A m) (matPow A n)) A := by rw [ih]
      _ = mMul (matPow A m) (mMul (matPow A n) A) := mMul_assoc _ _ _
      _ = mMul (matPow A m) (matPow A (n + 1)) := rfl

private lemma circuits_ten_eq_trPow (n : ℕ) :
    circuits n 10 = trPow n (10 : Fin 11) := by
  dsimp [circuits, trPow, trMat, pAdd]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Pair) (fun s => inA s = true)]
  have hzero : (∑ s ∈ Finset.univ.filter (fun s : Pair => ¬inA s = true),
      ((walks n s).count (s, 10) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hs
    rw [count_outA_eq_zero n s hs, Nat.cast_zero]
  rw [hzero, add_zero]
  have hA : Finset.univ.filter (fun s : Pair => inA s = true) = {0, 3, 12, 15} := by
    decide
  rw [hA]
  have h0123 : (∑ s ∈ ({0, 3, 12, 15} : Finset Pair), ((walks n s).count (s, 10) : ℤ)) =
      ((walks n (mapIdx 0)).count (mapIdx 0, 10) : ℤ) +
        ((walks n (mapIdx 1)).count (mapIdx 1, 10) : ℤ) +
        (((walks n (mapIdx 2)).count (mapIdx 2, 10) : ℤ) +
          ((walks n (mapIdx 3)).count (mapIdx 3, 10) : ℤ)) := by
    simp [mapIdx]
    ring
  have e10 : (10 : Fin 11).val = 10 := by decide
  rw [h0123]
  simp only [← e10]
  rw [walks_inA_eq_matPow n 0 0 (10 : Fin 11), walks_inA_eq_matPow n 1 1 (10 : Fin 11),
    walks_inA_eq_matPow n 2 2 (10 : Fin 11), walks_inA_eq_matPow n 3 3 (10 : Fin 11)]

private def c2 : Poly11 := fun d =>
  if d.val = 0 then 3 else if d.val = 6 then 4 else if d.val = 8 then 1 else 0

private def c1 : Poly11 := fun d =>
  if d.val = 0 then 1 else if d.val = 6 then 4 else if d.val = 8 then 3 else if d.val = 10 then -4 else 0

private def c0 : Poly11 := fun d =>
  if d.val = 8 then 1 else 0

private def M0 : Mat4 := fun i j d =>
  match i.val, j.val with
  | 0, 0 => if d.val = 0 ∨ d.val = 6 then 2 else 0
  | 0, 1 => if d.val = 5 ∨ d.val = 9 then 1 else 0
  | 0, 2 => if d.val = 5 ∨ d.val = 9 then 1 else 0
  | 0, 3 => if d.val = 0 then 1 else 0
  | 1, 0 => if d.val = 1 ∨ d.val = 5 then 1 else 0
  | 1, 1 => if d.val = 6 ∨ d.val = 8 then 1 else 0
  | 1, 2 => if d.val = 6 then 1 else 0
  | 1, 3 => if d.val = 1 then 1 else 0
  | 2, 0 => if d.val = 1 ∨ d.val = 5 then 1 else 0
  | 2, 1 => if d.val = 6 then 1 else 0
  | 2, 2 => if d.val = 6 ∨ d.val = 8 then 1 else 0
  | 2, 3 => if d.val = 1 then 1 else 0
  | 3, 0 => if d.val = 0 then 1 else 0
  | 3, 1 => if d.val = 5 then 1 else 0
  | 3, 2 => if d.val = 5 then 1 else 0
  | 3, 3 => if d.val = 0 then 1 else 0
  | _, _ => 0

private def M2 : Mat4 := fun i j d =>
  match i.val, j.val with
  | 0, 0 => if d.val = 0 then 5 else if d.val = 6 then 10 else if d.val = 10 then 4 else 0
  | 0, 1 => if d.val = 5 then 3 else if d.val = 9 then 2 else 0
  | 0, 2 => if d.val = 5 then 3 else if d.val = 9 then 2 else 0
  | 0, 3 => if d.val = 0 then 3 else if d.val = 6 then 4 else if d.val = 10 then 2 else 0
  | 1, 0 => if d.val = 1 then 3 else if d.val = 5 then 2 else if d.val = 7 then 4 else if d.val = 9 then 1 else 0
  | 1, 1 => if d.val = 6 ∨ d.val = 10 then 2 else 0
  | 1, 2 => if d.val = 6 ∨ d.val = 10 then 2 else 0
  | 1, 3 => if d.val = 1 ∨ d.val = 7 then 2 else if d.val = 5 ∨ d.val = 9 then 1 else 0
  | 2, 0 => if d.val = 1 then 3 else if d.val = 5 then 2 else if d.val = 7 then 4 else if d.val = 9 then 1 else 0
  | 2, 1 => if d.val = 6 ∨ d.val = 10 then 2 else 0
  | 2, 2 => if d.val = 6 ∨ d.val = 10 then 2 else 0
  | 2, 3 => if d.val = 1 ∨ d.val = 7 then 2 else if d.val = 5 ∨ d.val = 9 then 1 else 0
  | 3, 0 => if d.val = 0 then 3 else if d.val = 6 then 4 else if d.val = 10 then 2 else 0
  | 3, 1 => if d.val = 5 then 2 else if d.val = 9 then 1 else 0
  | 3, 2 => if d.val = 5 then 2 else if d.val = 9 then 1 else 0
  | 3, 3 => if d.val = 0 ∨ d.val = 6 then 2 else 0
  | _, _ => 0

private lemma M_eq_M0_pt : ∀ i j : Fin 4, ∀ d : Fin 11, M i j d = M0 i j d := by decide
private lemma M_eq_M0 : M = M0 := by ext i j d; exact M_eq_M0_pt i j d

private lemma M0_sq_eq_M2_pt : ∀ i j : Fin 4, ∀ d : Fin 11, mMul M0 M0 i j d = M2 i j d := by decide
private lemma matPow_one_eq : matPow M 1 = M0 := by simp [matPow, one_mMul, M_eq_M0]
private lemma matPow_two_eq : matPow M 2 = M2 := by
  change mMul (matPow M 1) M = M2
  rw [matPow_one_eq, M_eq_M0]
  ext i j d; exact M0_sq_eq_M2_pt i j d

private lemma M_minpoly_pt :
    ∀ i j : Fin 4, ∀ d : Fin 11,
      mMul M2 M0 i j d =
        (mAdd (mSub (mSMul c2 M2) (mSMul c1 M0)) (mSMul c0 mOne)) i j d := by
  decide

private lemma M_minpoly :
    matPow M 3 = mAdd (mSub (mSMul c2 (matPow M 2)) (mSMul c1 (matPow M 1))) (mSMul c0 (matPow M 0)) := by
  have h3 : matPow M 3 = mMul M2 M0 := by
    change mMul (matPow M 2) M = mMul M2 M0
    rw [matPow_two_eq, M_eq_M0]
  rw [h3, matPow_two_eq, matPow_one_eq]
  change _ = mAdd (mSub (mSMul c2 M2) (mSMul c1 M0)) (mSMul c0 mOne)
  ext i j d
  exact M_minpoly_pt i j d

private lemma trPow_rec (n : ℕ) :
    trPow (n + 3) = pAdd (pSub (pMul c2 (trPow (n + 2))) (pMul c1 (trPow (n + 1)))) (pMul c0 (trPow n)) := by
  dsimp [trPow]
  have hmat : matPow M (n + 3) =
      mAdd (mSub (mSMul c2 (matPow M (n + 2))) (mSMul c1 (matPow M (n + 1)))) (mSMul c0 (matPow M n)) := by
    calc
      matPow M (n + 3) = mMul (matPow M n) (matPow M 3) := matPow_add M n 3
      _ = mMul (matPow M n)
            (mAdd (mSub (mSMul c2 (matPow M 2)) (mSMul c1 (matPow M 1))) (mSMul c0 (matPow M 0))) := by
          rw [M_minpoly]
      _ = mAdd (mSub (mSMul c2 (mMul (matPow M n) (matPow M 2)))
            (mSMul c1 (mMul (matPow M n) (matPow M 1))))
            (mSMul c0 (mMul (matPow M n) (matPow M 0))) := by
          rw [mMul_add, mMul_sub, mMul_smul, mMul_smul, mMul_smul]
      _ = mAdd (mSub (mSMul c2 (matPow M (n + 2))) (mSMul c1 (matPow M (n + 1))))
            (mSMul c0 (matPow M n)) := by
          rw [← matPow_add M n 2, ← matPow_add M n 1]
          have h0 : mMul (matPow M n) (matPow M 0) = matPow M n := mMul_one _
          rw [h0]
  rw [hmat, trMat_add, trMat_sub, trMat_smul, trMat_smul, trMat_smul]

private lemma trPow_support_base :
    ∀ n : Fin 3, ∀ d : Fin 11,
      d.val ≠ 0 → d.val ≠ 6 → d.val ≠ 8 → d.val ≠ 10 → trPow n.val d = 0 := by
  intro n d h0 h6 h8 h10
  fin_cases n
  · dsimp [trPow, matPow]
    revert d h0 h6 h8 h10; decide
  · dsimp [trPow]; rw [matPow_one_eq]
    revert d h0 h6 h8 h10; decide
  · dsimp [trPow]; rw [matPow_two_eq]
    revert d h0 h6 h8 h10; decide

private lemma trPow_support (n : ℕ) :
    ∀ d : Fin 11, d.val ≠ 0 → d.val ≠ 6 → d.val ≠ 8 → d.val ≠ 10 → trPow n d = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d h0 h6 h8 h10
    rcases Nat.lt_trichotomy n 3 with hlt | heq | hgt
    · exact trPow_support_base ⟨n, hlt⟩ d h0 h6 h8 h10
    · subst heq
      have hrec := congrFun (trPow_rec 0) d
      dsimp [pAdd, pSub] at hrec
      have hp : ∀ c : Poly11, (∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c a = 0) →
          ∀ k < 3, pMul c (trPow k) d = 0 := by
        intro c hc k hk
        dsimp [pMul]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjle : j.val ≤ d.val
        · rw [if_pos hjle]
          by_cases hj0 : j.val = 0 ∨ j.val = 6 ∨ j.val = 8 ∨ j.val = 10
          · have hsub : d.val - j.val ≠ 0 ∧ d.val - j.val ≠ 6 ∧ d.val - j.val ≠ 8 ∧ d.val - j.val ≠ 10 := by
              omega
            rw [ih k hk ⟨d.val - j.val, by omega⟩ hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2, mul_zero]
          · push Not at hj0
            rw [hc j hj0.1 hj0.2.1 hj0.2.2.1 hj0.2.2.2, zero_mul]
        · rw [if_neg hjle]
      have hc2 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c2 a = 0 := by
        intro a ha0 ha6 ha8 _; simp [c2, ha0, ha6, ha8]
      have hc1 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c1 a = 0 := by
        intro a ha0 ha6 ha8 ha10; simp [c1, ha0, ha6, ha8, ha10]
      have hc0 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c0 a = 0 := by
        intro a _ _ ha8 _; simp [c0, ha8]
      rw [hrec, hp c2 hc2 2 (by omega), hp c1 hc1 1 (by omega), hp c0 hc0 0 (by omega)]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hrec := congrFun (trPow_rec m) d
      dsimp [pAdd, pSub] at hrec
      have hp : ∀ c : Poly11, (∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c a = 0) →
          ∀ k < m + 3, pMul c (trPow k) d = 0 := by
        intro c hc k hk
        dsimp [pMul]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjle : j.val ≤ d.val
        · rw [if_pos hjle]
          by_cases hj0 : j.val = 0 ∨ j.val = 6 ∨ j.val = 8 ∨ j.val = 10
          · have hsub : d.val - j.val ≠ 0 ∧ d.val - j.val ≠ 6 ∧ d.val - j.val ≠ 8 ∧ d.val - j.val ≠ 10 := by
              omega
            rw [ih k hk ⟨d.val - j.val, by omega⟩ hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2, mul_zero]
          · push Not at hj0
            rw [hc j hj0.1 hj0.2.1 hj0.2.2.1 hj0.2.2.2, zero_mul]
        · rw [if_neg hjle]
      have hc2 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c2 a = 0 := by
        intro a ha0 ha6 ha8 _; simp [c2, ha0, ha6, ha8]
      have hc1 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c1 a = 0 := by
        intro a ha0 ha6 ha8 ha10; simp [c1, ha0, ha6, ha8, ha10]
      have hc0 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c0 a = 0 := by
        intro a _ _ ha8 _; simp [c0, ha8]
      rw [hrec, hp c2 hc2 (m + 2) (by omega), hp c1 hc1 (m + 1) (by omega), hp c0 hc0 m (by omega)]
      ring

private lemma pMul_zero_pt (c f : Poly11) :
    pMul c f (0 : Fin 11) = c (0 : Fin 11) * f (0 : Fin 11) := by
  dsimp [pMul]
  rw [Finset.sum_eq_single (0 : Fin 11)]
  · simp
  · intro i _ hne
    have hiv : i.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [hiv]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma trPow_zero_rec (n : ℕ) :
    trPow (n + 3) (0 : Fin 11) =
      3 * trPow (n + 2) (0 : Fin 11) - trPow (n + 1) (0 : Fin 11) := by
  have h := congrFun (trPow_rec n) (0 : Fin 11)
  dsimp [pAdd, pSub] at h
  rw [pMul_zero_pt, pMul_zero_pt, pMul_zero_pt] at h
  have hv : c2 (0 : Fin 11) = 3 ∧ c1 (0 : Fin 11) = 1 ∧ c0 (0 : Fin 11) = 0 := by decide
  rw [hv.1, hv.2.1, hv.2.2] at h
  linarith

private lemma pMul_ten (c : Poly11)
    (hc : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c a = 0) (k : ℕ) :
    pMul c (trPow k) (10 : Fin 11) =
      c (0 : Fin 11) * trPow k (10 : Fin 11) + c (10 : Fin 11) * trPow k (0 : Fin 11) := by
  rw [pMul_eq_sum_univ]
  have e10 : (10 : Fin 11).val = 10 := by decide
  have hterm : ∀ i : Fin 11,
      (if i.val ≤ (10 : Fin 11).val then c i * trPow k ⟨(10 : Fin 11).val - i.val, by omega⟩ else 0) =
        (if i = 0 then c 0 * trPow k 10 else 0) + (if i = 10 then c 10 * trPow k 0 else 0) := by
    intro i
    have hle : i.val ≤ (10 : Fin 11).val := by omega
    rw [if_pos hle]
    by_cases h0 : i = 0
    · subst h0
      simp
    · by_cases h10 : i = 10
      · subst h10
        simp
      · have hiv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hiv10 : i.val ≠ 10 := fun h => h10 (Fin.ext (by simpa using h))
        by_cases h6 : i.val = 6
        · have ht : trPow k ⟨(10 : Fin 11).val - i.val, by omega⟩ = 0 :=
            trPow_support k _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          rw [ht, mul_zero, if_neg h0, if_neg h10, add_zero]
        · by_cases h8 : i.val = 8
          · have ht : trPow k ⟨(10 : Fin 11).val - i.val, by omega⟩ = 0 :=
              trPow_support k _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            rw [ht, mul_zero, if_neg h0, if_neg h10, add_zero]
          · have hc0 : c i = 0 := hc i hiv0 h6 h8 hiv10
            rw [hc0, zero_mul, if_neg h0, if_neg h10, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

private lemma trPow_ten_rec (n : ℕ) :
    trPow (n + 3) (10 : Fin 11) =
      3 * trPow (n + 2) (10 : Fin 11) - trPow (n + 1) (10 : Fin 11) +
        4 * trPow (n + 1) (0 : Fin 11) := by
  have h := congrFun (trPow_rec n) (10 : Fin 11)
  dsimp [pAdd, pSub] at h
  have hc2 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c2 a = 0 := by
    intro a ha0 ha6 ha8 _; simp [c2, ha0, ha6, ha8]
  have hc1 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c1 a = 0 := by
    intro a ha0 ha6 ha8 ha10; simp [c1, ha0, ha6, ha8, ha10]
  have hc0 : ∀ a : Fin 11, a.val ≠ 0 → a.val ≠ 6 → a.val ≠ 8 → a.val ≠ 10 → c0 a = 0 := by
    intro a _ _ ha8 _; simp [c0, ha8]
  rw [pMul_ten c2 hc2 (n + 2), pMul_ten c1 hc1 (n + 1), pMul_ten c0 hc0 n] at h
  have hv : c2 (0 : Fin 11) = 3 ∧ c2 (10 : Fin 11) = 0 ∧
      c1 (0 : Fin 11) = 1 ∧ c1 (10 : Fin 11) = -4 ∧
      c0 (0 : Fin 11) = 0 ∧ c0 (10 : Fin 11) = 0 := by
    decide
  rcases hv with ⟨h20, h210, h10, h110, h00, h010⟩
  rw [h20, h210, h10, h110, h00, h010] at h
  linarith

private lemma trPow_vals_init :
    trPow 0 (10 : Fin 11) = 0 ∧ trPow 1 (10 : Fin 11) = 0 ∧
      trPow 2 (10 : Fin 11) = 8 ∧
      trPow 0 (0 : Fin 11) = 4 ∧ trPow 1 (0 : Fin 11) = 3 ∧ trPow 2 (0 : Fin 11) = 7 := by
  dsimp [trPow]
  rw [matPow_one_eq, matPow_two_eq]
  decide

private lemma trPow_three_ten : trPow 3 (10 : Fin 11) = 36 := by
  have h3 := trPow_ten_rec 0
  have hv := trPow_vals_init
  linarith

private lemma circuits_diff_zero (n : ℕ) :
    difference (fun m => circuits m 10) n = 0 := by
  cases n with
  | zero =>
    dsimp [difference]
    simp only [circuits_ten_eq_trPow]
    have h4 := trPow_ten_rec 1
    have h3 := trPow_three_ten
    have hv := trPow_vals_init
    linarith
  | succ m =>
    dsimp [difference]
    simp only [circuits_ten_eq_trPow]
    have h1 := trPow_ten_rec m
    have h2 := trPow_ten_rec (m + 1)
    have h3 := trPow_ten_rec (m + 2)
    have hz := trPow_zero_rec m
    linarith

private lemma fib_two_step (k : ℕ) :
    (Nat.fib (k + 4) : ℤ) = 3 * (Nat.fib (k + 2) : ℤ) - (Nat.fib k : ℤ) := by
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  omega

private lemma stride_step (k : ℕ) :
    stride 0 (k + 2) = 3 * stride 0 (k + 1) - stride 0 k := by
  dsimp [stride]
  have hf := fib_two_step (2 * k)
  rw [show 2 * (k + 2) = 2 * k + 4 by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega]
  exact hf

private lemma formula_diff_zero (n : ℕ) :
    difference (formula 0) n = 0 := by
  cases n with
  | zero =>
    dsimp [difference, formula, stride]
    have hf4 : Nat.fib 4 = 3 := by decide
    have hf6 : Nat.fib 6 = 8 := by decide
    simp [hf4, hf6]
  | succ m =>
    dsimp [difference, formula]
    have h1 := stride_step m
    have h2 := stride_step (m + 1)
    have h3 := stride_step (m + 2)
    linear_combination 4 * (m + 5 : ℤ) * h3 - 4 * (3 * m + 9 : ℤ) * h2 + 4 * (m + 1 : ℤ) * h1

private lemma trPow_init :
    trPow 0 (10 : Fin 11) = formula 0 0 ∧
      trPow 1 (10 : Fin 11) = formula 0 1 ∧
      trPow 2 (10 : Fin 11) = formula 0 2 ∧
      trPow 3 (10 : Fin 11) = formula 0 3 := by
  have hv := trPow_vals_init
  have h3 := trPow_three_ten
  have hf : formula 0 0 = 0 ∧ formula 0 1 = 0 ∧ formula 0 2 = 8 ∧ formula 0 3 = 36 := by
    dsimp [formula, stride]
    have hf4 : Nat.fib 4 = 3 := by decide
    simp [hf4]
  omega

private lemma circuits_eq_formula : (fun n => circuits n 10) = formula 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | m
    · rw [circuits_ten_eq_trPow]; exact trPow_init.1
    · rw [circuits_ten_eq_trPow]; exact trPow_init.2.1
    · rw [circuits_ten_eq_trPow]; exact trPow_init.2.2.1
    · rw [circuits_ten_eq_trPow]; exact trPow_init.2.2.2
    · have hc := circuits_diff_zero m
      have hf := formula_diff_zero m
      dsimp [difference] at hc hf
      have ih3 := ih (m + 3) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      linarith

private lemma coeff_mul_X_pow_gen (p : S) (k n : ℕ) :
    PowerSeries.coeff n (p * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) p else 0 := by
  by_cases h : k ≤ n
  · rw [if_pos h]
    have hadd : n = (n - k) + k := (Nat.sub_add_cancel h).symm
    conv_lhs => rw [hadd]
    exact PowerSeries.coeff_mul_X_pow p k (n - k)
  · rw [if_neg h, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hab' : ab.1 + ab.2 = n := by simpa using hab
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma series_eq :
    series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  have hlhs : series 10 * (1 - 3 * X + X ^ 2 : S) ^ 2 =
      series 10 + C (-6 : ℤ) * (series 10 * X ^ 1) +
        C (11 : ℤ) * (series 10 * X ^ 2) +
        C (-6 : ℤ) * (series 10 * X ^ 3) +
        series 10 * X ^ 4 := by
    simp only [map_neg, map_ofNat]
    ring
  have hrhs : (4 * X ^ 2 * (2 - 3 * X) : S) =
      C (8 : ℤ) * (1 * X ^ 2) + C (-12 : ℤ) * (1 * X ^ 3) := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_mul_X_pow_gen, PowerSeries.coeff_one]
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (series 10) = circuits k 10 := fun k =>
    PowerSeries.coeff_mk k _
  have h0 : circuits 0 10 = 0 := by rw [circuits_ten_eq_trPow]; exact trPow_init.1
  have h1 : circuits 1 10 = 0 := by rw [circuits_ten_eq_trPow]; exact trPow_init.2.1
  have h2 : circuits 2 10 = 8 := by rw [circuits_ten_eq_trPow, trPow_init.2.2.1]; decide
  have h3 : circuits 3 10 = 36 := by rw [circuits_ten_eq_trPow, trPow_init.2.2.2]; decide
  rcases n with _ | _ | _ | _ | m
  · simp [hcoeff, h0]
  · simp [hcoeff, h0, h1]
  · simp [hcoeff, h0, h1, h2]
  · simp [hcoeff, h0, h1, h2, h3]
  · have hd := circuits_diff_zero m
    dsimp [difference] at hd
    simp only [hcoeff, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, show 4 ≤ m + 4 by omega, ↓reduceIte,
      show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega,
      show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, mul_zero, add_zero]
    linarith

private theorem main_proved :
    (∀ n : ℕ, difference (fun m => circuits m 10) n = 0) ∧
      (series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X)) ∧
      ((fun n => circuits n 10) = formula 0) :=
  ⟨circuits_diff_zero, series_eq, circuits_eq_formula⟩

end OMA.Proof_oeis_a121255

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main :=
  OMA.Proof_oeis_a121255.main_proved
