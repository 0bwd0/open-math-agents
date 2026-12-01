import OMAStatements.S_mo_219106

open OMA.S_mo_219106
open scoped Matrix

private def g24Arr : Array (BitVec 24) :=
  #[10727425, 13066242, 9359364, 10330120, 12271632, 16154656, 15536192, 14299264, 11825408, 15262208, 13751296, 8386560]

private def golayPrefix : ℕ → BitVec 12 → BitVec 24
  | 0, _ => 0
  | k + 1, mask => golayPrefix k mask ^^^ (if mask.getLsbD k then g24Arr[k]! else 0)

private def golayWord (mask : BitVec 12) : BitVec 24 := golayPrefix 12 mask

private lemma termXor (c₁ c₂ : Bool) (v : BitVec 24) :
    (if (c₁ ^^ c₂) then v else 0) = (if c₁ then v else 0) ^^^ (if c₂ then v else 0) := by
  cases c₁ <;> cases c₂ <;> simp

private lemma golayPrefix_xor (k : ℕ) (a b : BitVec 12) :
    golayPrefix k (a ^^^ b) = golayPrefix k a ^^^ golayPrefix k b := by
  induction k with
  | zero => simp [golayPrefix]
  | succ k ih =>
    simp only [golayPrefix, BitVec.getLsbD_xor, termXor, ih]
    ac_rfl

private lemma golayWord_xor (a b : BitVec 12) :
    golayWord (a ^^^ b) = golayWord a ^^^ golayWord b :=
  golayPrefix_xor 12 a b

private lemma golayWord_zero : golayWord 0 = 0 := by decide

private lemma golayWord_allOnes : golayWord (BitVec.allOnes 12) = BitVec.allOnes 24 := by decide

private lemma sum_eq_foldl {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) (init : M) :
    init + ∑ i : Fin n, f i = Fin.foldl n (fun acc i => acc + f i) init := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.foldl_succ, ← add_assoc]
    exact ih (fun i => f i.succ) (init + f 0)

private def weight24 (v : BitVec 24) : ℕ :=
  Fin.foldl 24 (fun acc i => if v.getLsbD i.1 then acc + 1 else acc) 0

private lemma weight24_eq_sum (v : BitVec 24) :
    weight24 v = ∑ i : Fin 24, if v.getLsbD i.1 then 1 else 0 := by
  rw [← zero_add (∑ i : Fin 24, _), sum_eq_foldl]
  dsimp [weight24]
  congr 1
  ext acc i
  split_ifs <;> omega

private lemma weight24_xor (a b : BitVec 24) :
    weight24 (a ^^^ b) + 2 * weight24 (a &&& b) = weight24 a + weight24 b := by
  simp only [weight24_eq_sum, BitVec.getLsbD_xor, BitVec.getLsbD_and, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a.getLsbD i.1 <;> cases b.getLsbD i.1 <;> simp

private lemma g24_self_orth :
    (∀ i : Fin 12, weight24 g24Arr[i.1]! % 4 = 0) ∧
    (∀ i j : Fin 12, weight24 (g24Arr[i.1]! &&& g24Arr[j.1]!) % 2 = 0) := by
  decide

private lemma golayPrefix_mod4 (k : ℕ) (hk : k ≤ 12) (mask : BitVec 12) :
    weight24 (golayPrefix k mask) % 4 = 0 ∧
      ∀ j : Fin 12, weight24 (golayPrefix k mask &&& g24Arr[j.1]!) % 2 = 0 := by
  induction k with
  | zero =>
    simp [golayPrefix, weight24_eq_sum]
  | succ k ih =>
    obtain ⟨hw, horth⟩ := ih (by omega)
    dsimp [golayPrefix]
    by_cases hb : mask.getLsbD k
    · simp only [hb, ↓reduceIte]
      let kFin : Fin 12 := ⟨k, by omega⟩
      have hk4 : weight24 g24Arr[k]! % 4 = 0 := g24_self_orth.1 kFin
      have hk_orth : weight24 (golayPrefix k mask &&& g24Arr[k]!) % 2 = 0 := horth kFin
      have hwx := weight24_xor (golayPrefix k mask) g24Arr[k]!
      constructor
      · omega
      · intro j
        have hdist : (golayPrefix k mask ^^^ g24Arr[k]!) &&& g24Arr[j.1]! =
            (golayPrefix k mask &&& g24Arr[j.1]!) ^^^ (g24Arr[k]! &&& g24Arr[j.1]!) := by
          apply BitVec.eq_of_getLsbD_eq
          intro t _
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
          cases (golayPrefix k mask).getLsbD t <;> cases g24Arr[k]!.getLsbD t <;>
            cases g24Arr[j.1]!.getLsbD t <;> rfl
        rw [hdist]
        have hwx2 := weight24_xor (golayPrefix k mask &&& g24Arr[j.1]!) (g24Arr[k]! &&& g24Arr[j.1]!)
        have hj1 := horth j
        have hj2 : weight24 (g24Arr[k]! &&& g24Arr[j.1]!) % 2 = 0 := g24_self_orth.2 kFin j
        omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
      exact ⟨hw, horth⟩

private lemma golay_mod4 (mask : BitVec 12) : weight24 (golayWord mask) % 4 = 0 :=
  (golayPrefix_mod4 12 (le_refl 12) mask).1

private lemma g24_low12 : ∀ (i j : Fin 12), g24Arr[i.1]!.getLsbD j.1 = decide (i = j) := by
  decide

private lemma golayPrefix_low12 (k : ℕ) (hk : k ≤ 12) (mask : BitVec 12) (j : Fin 12) :
    (golayPrefix k mask).getLsbD j.1 = if j.1 < k then mask.getLsbD j.1 else false := by
  induction k with
  | zero => simp [golayPrefix]
  | succ k ih =>
    have hih := ih (by omega)
    dsimp [golayPrefix]
    rw [BitVec.getLsbD_xor, hih]
    have hlow : g24Arr[k]!.getLsbD j.1 = decide (k = j.1) := by
      simpa [Fin.ext_iff] using g24_low12 ⟨k, by omega⟩ j
    by_cases hm : mask.getLsbD k
    · simp only [hm, ↓reduceIte]
      rw [hlow]
      by_cases hjk : j.1 < k
      · have hne : decide (k = j.1) = false := by simp; omega
        have hjk1 : j.1 < k + 1 := by omega
        simp [hjk, hjk1, hne]
      · by_cases hjeq : j.1 = k
        · have hne : decide (k = j.1) = true := by simp [hjeq]
          have hjk1 : j.1 < k + 1 := by omega
          subst hjeq
          simp [hjk1, hm]
        · have hjk1 : ¬ j.1 < k + 1 := by omega
          have hne : decide (k = j.1) = false := by simp; omega
          simp [hjk, hjk1, hne]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.xor_false]
      by_cases hjk : j.1 < k
      · have hjk1 : j.1 < k + 1 := by omega
        simp [hjk, hjk1]
      · by_cases hjeq : j.1 = k
        · have hjk1 : j.1 < k + 1 := by omega
          subst hjeq
          simp [hjk1]
          simpa using hm
        · have hjk1 : ¬ j.1 < k + 1 := by omega
          simp [hjk, hjk1]

private lemma golayWord_low12 (mask : BitVec 12) (j : Fin 12) :
    (golayWord mask).getLsbD j.1 = mask.getLsbD j.1 := by
  simpa [golayWord, j.isLt] using golayPrefix_low12 12 (le_refl 12) mask j

private def weight12Prefix : ℕ → BitVec 12 → ℕ
  | 0, _ => 0
  | k + 1, mask => weight12Prefix k mask + if mask.getLsbD k then 1 else 0

private lemma weight12Prefix_eq_sum (k : ℕ) (mask : BitVec 12) :
    weight12Prefix k mask = ∑ i : Fin k, if mask.getLsbD i.1 then 1 else 0 := by
  induction k with
  | zero => simp [weight12Prefix]
  | succ k ih =>
    rw [weight12Prefix, Fin.sum_univ_castSucc, ih]
    rfl

private lemma golayPrefix_zero_of_weight12_zero (k : ℕ) (mask : BitVec 12)
    (h : weight12Prefix k mask = 0) : golayPrefix k mask = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [weight12Prefix, Nat.add_eq_zero_iff] at h
    have h1 := ih h.1
    have hb : mask.getLsbD k = false := by
      cases hc : mask.getLsbD k <;> simp_all
    simp [golayPrefix, h1, hb]

private def checkLowWeight : ℕ → ℕ → BitVec 24 → Bool
  | 0, _, acc => acc == 0 || 8 ≤ weight24 acc
  | _ + 1, 0, acc => acc == 0 || 8 ≤ weight24 acc
  | k + 1, r + 1, acc => checkLowWeight k (r + 1) acc && checkLowWeight k r (acc ^^^ g24Arr[k]!)

private lemma checkLowWeight_ok : checkLowWeight 12 4 0 = true := by decide

private lemma checkLowWeight_sound (k r : ℕ) (acc : BitVec 24)
    (h : checkLowWeight k r acc = true) (mask : BitVec 12)
    (hr : weight12Prefix k mask ≤ r) :
    ((acc ^^^ golayPrefix k mask) == 0 || decide (8 ≤ weight24 (acc ^^^ golayPrefix k mask))) = true := by
  induction k generalizing r acc with
  | zero =>
    simpa [checkLowWeight, golayPrefix] using h
  | succ k ih =>
    cases r with
    | zero =>
      have hw0 : weight12Prefix (k + 1) mask = 0 := Nat.le_zero.mp hr
      have hg0 := golayPrefix_zero_of_weight12_zero (k + 1) mask hw0
      rw [hg0, show (0 : BitVec 24) = 0#24 from rfl, BitVec.xor_zero]
      simpa [checkLowWeight] using h
    | succ r =>
      simp only [checkLowWeight, Bool.and_eq_true] at h
      dsimp [golayPrefix]
      by_cases hb : mask.getLsbD k
      · simp only [hb, ↓reduceIte]
        have hr' : weight12Prefix k mask ≤ r := by
          simp only [weight12Prefix, hb, ↓reduceIte] at hr; omega
        rw [BitVec.xor_comm (golayPrefix k mask) g24Arr[k]!, ← BitVec.xor_assoc]
        exact ih r (acc ^^^ g24Arr[k]!) h.2 hr'
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
        have hr' : weight12Prefix k mask ≤ r + 1 := by
          simp only [weight12Prefix, hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hr; exact hr
        exact ih (r + 1) acc h.1 hr'

private lemma golay_weight_ok :
    ∀ mask : BitVec 12, mask ≠ 0 → 8 ≤ weight24 (golayWord mask) ∧ weight24 (golayWord mask) % 4 = 0 := by
  intro mask hne
  refine ⟨?_, golay_mod4 mask⟩
  have h12_le : weight12Prefix 12 mask ≤ weight24 (golayWord mask) := by
    rw [weight12Prefix_eq_sum, weight24_eq_sum]
    have hinj : Function.Injective (Fin.castAdd 12 : Fin 12 → Fin 24) := fun a b hab => by
      simpa [Fin.ext_iff] using hab
    calc
      ∑ i : Fin 12, (if mask.getLsbD i.1 then 1 else 0)
          = ∑ i : Fin 12, (if (golayWord mask).getLsbD (Fin.castAdd 12 i).1 then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [golayWord_low12]
      _ = ∑ j ∈ Finset.univ.image (Fin.castAdd 12), if (golayWord mask).getLsbD j.1 then 1 else 0 := by
            rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      _ ≤ ∑ i : Fin 24, if (golayWord mask).getLsbD i.1 then 1 else 0 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  by_cases h5 : 5 ≤ weight12Prefix 12 mask
  · have hm4 := golay_mod4 mask
    omega
  · have h4 : weight12Prefix 12 mask ≤ 4 := by omega
    have hchk := checkLowWeight_sound 12 4 0 checkLowWeight_ok mask h4
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hz0 : (0 : BitVec 24) = 0#24 := rfl
    rw [hz0, BitVec.zero_xor] at hchk
    rcases hchk with h0 | h8
    · exfalso
      apply hne
      ext j hj
      have hl := golayWord_low12 mask ⟨j, hj⟩
      change (golayPrefix 12 mask).getLsbD j = _ at hl
      rw [h0, BitVec.getLsbD_zero] at hl
      simp only [BitVec.getLsbD_eq_getElem hj] at hl
      have hz12 : (0 : BitVec 12) = 0#12 := rfl
      rw [← hl, hz12, BitVec.getElem_zero]
    · exact h8

private lemma mod4_of_bit (x m : ℤ) (hm : m = 0 ∨ m = 1) (hr : x % 2 = m) (b : Bool) :
    (((x - m) / 2) % 2 = if b then 1 else 0) ↔ x % 4 = m + if b then 2 else 0 := by
  have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hq : x = 4 * (x / 4) + x % 4 := by omega
  rcases hm with rfl | rfl <;> rcases h4 with h | h | h | h
  · have hd : (x - 0) / 2 = 2 * (x / 4) := by omega
    rw [hd]; cases b <;> simp <;> omega
  · omega
  · have hd : (x - 0) / 2 = 2 * (x / 4) + 1 := by omega
    rw [hd]; cases b <;> simp <;> omega
  · omega
  · omega
  · have hd : (x - 1) / 2 = 2 * (x / 4) := by omega
    rw [hd]; cases b <;> simp <;> omega
  · omega
  · have hd : (x - 1) / 2 = 2 * (x / 4) + 1 := by omega
    rw [hd]; cases b <;> simp <;> omega

private def InLeech (z : Fin 24 → ℤ) : Prop :=
  ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ (∀ i, z i % 2 = m) ∧ (∑ i : Fin 24, z i) % 8 = 4 * m ∧
    ∃ mask : BitVec 12, ∀ i : Fin 24,
      ((z i - m) / 2) % 2 = if (golayWord mask).getLsbD i.1 then 1 else 0

private lemma leech_zero : InLeech 0 := by
  refine ⟨0, Or.inl rfl, fun _ => rfl, rfl, 0, fun _ => ?_⟩
  rw [golayWord_zero]
  simp

private lemma allOnes24_getLsbD (i : Fin 24) : (BitVec.allOnes 24).getLsbD i.1 = true := by
  revert i; decide

private lemma zero24_getLsbD (i : Fin 24) : (0 : BitVec 24).getLsbD i.1 = false := by
  revert i; decide

private lemma inLeech_neg {z : Fin 24 → ℤ} (hz : InLeech z) : InLeech (-z) := by
  obtain ⟨m, hm, hmod, hsum, mask, hmask⟩ := hz
  rcases hm with rfl | rfl
  · refine ⟨0, Or.inl rfl, fun i => ?_, ?_, mask, fun i => ?_⟩
    · have hzi := hmod i; simp only [Pi.neg_apply]; omega
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega
    · have hzi := hmod i
      have hmi := hmask i
      have hneg : (-z) i % 2 = 0 := by simp only [Pi.neg_apply]; omega
      rw [mod4_of_bit ((-z) i) 0 (Or.inl rfl) hneg]
      rw [mod4_of_bit (z i) 0 (Or.inl rfl) hzi] at hmi
      simp only [Pi.neg_apply]
      cases hgb : (golayWord mask).getLsbD i.1 <;>
        simp only [hgb, Bool.false_eq_true, ↓reduceIte, add_zero] at hmi ⊢ <;> omega
  · refine ⟨1, Or.inr rfl, fun i => ?_, ?_, mask ^^^ BitVec.allOnes 12, fun i => ?_⟩
    · have hzi := hmod i; simp only [Pi.neg_apply]; omega
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega
    · have hzi := hmod i
      have hmi := hmask i
      have hneg : (-z) i % 2 = 1 := by simp only [Pi.neg_apply]; omega
      rw [mod4_of_bit ((-z) i) 1 (Or.inr rfl) hneg, golayWord_xor, golayWord_allOnes,
        BitVec.getLsbD_xor, allOnes24_getLsbD i]
      rw [mod4_of_bit (z i) 1 (Or.inr rfl) hzi] at hmi
      simp only [Pi.neg_apply]
      cases hgb : (golayWord mask).getLsbD i.1 <;>
        simp only [hgb] at hmi ⊢ <;> norm_num at hmi ⊢ <;> omega

private lemma inLeech_add {z₁ z₂ : Fin 24 → ℤ} (h₁ : InLeech z₁) (h₂ : InLeech z₂) :
    InLeech (z₁ + z₂) := by
  obtain ⟨m₁, hm₁, hmod₁, hsum₁, mask₁, hmask₁⟩ := h₁
  obtain ⟨m₂, hm₂, hmod₂, hsum₂, mask₂, hmask₂⟩ := h₂
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · refine ⟨0, Or.inl rfl, fun i => by have := hmod₁ i; have := hmod₂ i; simp; omega, ?_,
        mask₁ ^^^ mask₂, fun i => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, mul_zero]; omega
    · have a₁ := hmod₁ i; have a₂ := hmod₂ i
      have aS : (z₁ + z₂) i % 2 = 0 := by simp only [Pi.add_apply]; omega
      have b₁ := hmask₁ i; have b₂ := hmask₂ i
      rw [mod4_of_bit (z₁ i) 0 (Or.inl rfl) a₁] at b₁
      rw [mod4_of_bit (z₂ i) 0 (Or.inl rfl) a₂] at b₂
      rw [mod4_of_bit ((z₁ + z₂) i) 0 (Or.inl rfl) aS, golayWord_xor, BitVec.getLsbD_xor]
      simp only [Pi.add_apply]
      cases hg₁ : (golayWord mask₁).getLsbD i.1 <;> cases hg₂ : (golayWord mask₂).getLsbD i.1 <;>
        simp only [hg₁, hg₂] at b₁ b₂ ⊢ <;> norm_num at b₁ b₂ ⊢ <;> omega
  · refine ⟨1, Or.inr rfl, fun i => by have := hmod₁ i; have := hmod₂ i; simp; omega, ?_,
        mask₁ ^^^ mask₂, fun i => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, mul_one]; omega
    · have a₁ := hmod₁ i; have a₂ := hmod₂ i
      have aS : (z₁ + z₂) i % 2 = 1 := by simp only [Pi.add_apply]; omega
      have b₁ := hmask₁ i; have b₂ := hmask₂ i
      rw [mod4_of_bit (z₁ i) 0 (Or.inl rfl) a₁] at b₁
      rw [mod4_of_bit (z₂ i) 1 (Or.inr rfl) a₂] at b₂
      rw [mod4_of_bit ((z₁ + z₂) i) 1 (Or.inr rfl) aS, golayWord_xor, BitVec.getLsbD_xor]
      simp only [Pi.add_apply]
      cases hg₁ : (golayWord mask₁).getLsbD i.1 <;> cases hg₂ : (golayWord mask₂).getLsbD i.1 <;>
        simp only [hg₁, hg₂] at b₁ b₂ ⊢ <;> norm_num at b₁ b₂ ⊢ <;> omega
  · refine ⟨1, Or.inr rfl, fun i => by have := hmod₁ i; have := hmod₂ i; simp; omega, ?_,
        mask₁ ^^^ mask₂, fun i => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, mul_one]; omega
    · have a₁ := hmod₁ i; have a₂ := hmod₂ i
      have aS : (z₁ + z₂) i % 2 = 1 := by simp only [Pi.add_apply]; omega
      have b₁ := hmask₁ i; have b₂ := hmask₂ i
      rw [mod4_of_bit (z₁ i) 1 (Or.inr rfl) a₁] at b₁
      rw [mod4_of_bit (z₂ i) 0 (Or.inl rfl) a₂] at b₂
      rw [mod4_of_bit ((z₁ + z₂) i) 1 (Or.inr rfl) aS, golayWord_xor, BitVec.getLsbD_xor]
      simp only [Pi.add_apply]
      cases hg₁ : (golayWord mask₁).getLsbD i.1 <;> cases hg₂ : (golayWord mask₂).getLsbD i.1 <;>
        simp only [hg₁, hg₂] at b₁ b₂ ⊢ <;> norm_num at b₁ b₂ ⊢ <;> omega
  · refine ⟨0, Or.inl rfl, fun i => by have := hmod₁ i; have := hmod₂ i; simp; omega, ?_,
        mask₁ ^^^ mask₂ ^^^ BitVec.allOnes 12, fun i => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, mul_zero]; omega
    · have a₁ := hmod₁ i; have a₂ := hmod₂ i
      have aS : (z₁ + z₂) i % 2 = 0 := by simp only [Pi.add_apply]; omega
      have b₁ := hmask₁ i; have b₂ := hmask₂ i
      rw [mod4_of_bit (z₁ i) 1 (Or.inr rfl) a₁] at b₁
      rw [mod4_of_bit (z₂ i) 1 (Or.inr rfl) a₂] at b₂
      rw [mod4_of_bit ((z₁ + z₂) i) 0 (Or.inl rfl) aS,
        golayWord_xor, golayWord_xor, golayWord_allOnes, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        allOnes24_getLsbD i]
      simp only [Pi.add_apply]
      cases hg₁ : (golayWord mask₁).getLsbD i.1 <;> cases hg₂ : (golayWord mask₂).getLsbD i.1 <;>
        simp only [hg₁, hg₂] at b₁ b₂ ⊢ <;> norm_num at b₁ b₂ ⊢ <;> omega

private lemma inLeech_smul (k : ℤ) {z : Fin 24 → ℤ} (hz : InLeech z) : InLeech (k • z) := by
  induction k using Int.induction_on with
  | zero => simpa using leech_zero
  | succ k ih =>
    have h := inLeech_add ih hz
    convert h using 1
    ext i; simp; ring
  | pred k ih =>
    have h := inLeech_add ih (inLeech_neg hz)
    convert h using 1
    ext i; simp; ring

private lemma leech_min_norm {z : Fin 24 → ℤ} (hz : z ≠ 0) (hin : InLeech z) :
    32 ≤ ∑ i : Fin 24, z i ^ 2 := by
  obtain ⟨m, hm, hmod, hsum, mask, hmask⟩ := hin
  rcases hm with rfl | rfl
  · by_cases hmask0 : mask = 0
    · subst hmask0
      have hdiv4 : ∀ i, z i % 4 = 0 := by
        intro i
        have h1 := hmod i
        have h2 := hmask i
        rw [golayWord_zero, mod4_of_bit (z i) 0 (Or.inl rfl) h1, zero24_getLsbD i] at h2
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h2
        exact h2
      by_cases htwo : ∃ i j : Fin 24, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
      · obtain ⟨i, j, hij, hi, hj⟩ := htwo
        have hi4 : z i ≤ -4 ∨ 4 ≤ z i := by have := hdiv4 i; omega
        have hj4 : z j ≤ -4 ∨ 4 ≤ z j := by have := hdiv4 j; omega
        have hi16 : 16 ≤ z i ^ 2 := by rcases hi4 with h | h <;> nlinarith
        have hj16 : 16 ≤ z j ^ 2 := by rcases hj4 with h | h <;> nlinarith
        have hsum_ge : z i ^ 2 + z j ^ 2 ≤ ∑ k : Fin 24, z k ^ 2 := by
          have hsub : ({i, j} : Finset (Fin 24)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (z k))
          simpa [Finset.sum_pair hij] using hle
        linarith
      · push Not at htwo
        obtain ⟨i, hi⟩ : ∃ i : Fin 24, z i ≠ 0 := by
          by_contra! hall; exact hz (funext hall)
        have huniq : ∀ j : Fin 24, j ≠ i → z j = 0 := fun j hji => htwo i j hji.symm hi
        have hsum_eq : ∑ j : Fin 24, z j = z i :=
          Finset.sum_eq_single i (fun j _ hj => huniq j hj) (fun h => absurd (Finset.mem_univ i) h)
        rw [hsum_eq] at hsum
        have hi8 : z i ≤ -8 ∨ 8 ≤ z i := by omega
        have hsq64 : 64 ≤ z i ^ 2 := by rcases hi8 with h | h <;> nlinarith
        have hle : z i ^ 2 ≤ ∑ j : Fin 24, z j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
        linarith
    · have hw : 8 ≤ weight24 (golayWord mask) := (golay_weight_ok mask hmask0).1
      rw [weight24_eq_sum] at hw
      let S : Finset (Fin 24) := Finset.univ.filter (fun i => (golayWord mask).getLsbD i.1 = true)
      have hScard : 8 ≤ S.card := by
        simpa only [S, Finset.card_filter] using hw
      have hterm : ∀ i ∈ S, (4 : ℤ) ≤ z i ^ 2 := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 := hmod i
        have h2 := hmask i
        rw [mod4_of_bit (z i) 0 (Or.inl rfl) h1, hi] at h2
        simp only [↓reduceIte, zero_add] at h2
        have hi2 : z i ≤ -2 ∨ 2 ≤ z i := by omega
        rcases hi2 with h | h <;> nlinarith
      have hsum_S : (∑ _i ∈ S, (4 : ℤ)) ≤ ∑ i ∈ S, z i ^ 2 := Finset.sum_le_sum hterm
      have hsum_le : ∑ i ∈ S, z i ^ 2 ≤ ∑ i : Fin 24, z i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg (z i))
      have h4 : (32 : ℤ) ≤ ∑ _i ∈ S, (4 : ℤ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have : (8 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hScard
        linarith
      linarith
  · by_cases hbig : ∃ i : Fin 24, z i ≤ -3 ∨ 3 ≤ z i
    · obtain ⟨i, hi⟩ := hbig
      have hsq9 : 9 ≤ z i ^ 2 := by rcases hi with h | h <;> nlinarith
      have hother : ∀ j : Fin 24, j ≠ i → 1 ≤ z j ^ 2 := fun j _ => by
        have := hmod j
        have hj1 : z j ≤ -1 ∨ 1 ≤ z j := by omega
        rcases hj1 with h | h <;> nlinarith
      have hsum_ge : ∑ j : Fin 24, z j ^ 2 = z i ^ 2 + ∑ j ∈ Finset.univ.erase i, z j ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h23 : (23 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, z j ^ 2 := by
        have h1 : ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, z j ^ 2 :=
          Finset.sum_le_sum fun j hj => hother j (Finset.ne_of_mem_erase hj)
        simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h1
      linarith
    · push Not at hbig
      have hpm : ∀ i : Fin 24, z i = 1 - 2 * (if (golayWord mask).getLsbD i.1 then (1 : ℤ) else 0) := by
        intro i
        have h1 := hmod i
        have h2 := hmask i
        have h3 := hbig i
        rw [mod4_of_bit (z i) 1 (Or.inr rfl) h1] at h2
        cases hgb : (golayWord mask).getLsbD i.1 <;>
          simp only [hgb, Bool.false_eq_true, ↓reduceIte, add_zero] at h2 ⊢ <;> omega
      have hsum_eq : ∑ i : Fin 24, z i = 24 - 2 * (weight24 (golayWord mask) : ℤ) := by
        rw [weight24_eq_sum]
        calc
          ∑ i : Fin 24, z i
              = ∑ i : Fin 24, (1 - 2 * (if (golayWord mask).getLsbD i.1 then (1 : ℤ) else 0)) :=
                  Finset.sum_congr rfl fun i _ => hpm i
          _ = 24 - 2 * ∑ i : Fin 24, (if (golayWord mask).getLsbD i.1 then (1 : ℤ) else 0) := by
                simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
                push_cast; rfl
          _ = 24 - 2 * ((∑ i : Fin 24, if (golayWord mask).getLsbD i.1 then 1 else 0 : ℕ) : ℤ) := by
                push_cast; rfl
      have hmod4 := golay_mod4 mask
      omega

private def arrGet (A : Array (Array ℤ)) (i j : ℕ) : ℤ := (A.getD i #[]).getD j 0

private def B4Arr : Array (Array ℤ) := #[
  #[2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 6, 0, 6, 2, 0, 0, 2, 2, 4],
  #[0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 2, 6, 2, 6, 4, 0],
  #[0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 0, 4, 0, 0, 2, 2, 4, 4],
  #[0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 2, 6, 0, 4, 2, 6],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 0, 4, 0, 0, 6, 6],
  #[0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 2, 6, 0, 0, 6, 2],
  #[0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 4, 0, 4, 0, 0, 2, 2, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 4, 2, 2, 0, 0, 2, 2, 0, 4, 2, 6],
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 2, 6, 0, 4, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 4, 6, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 4, 2, 6, 2, 6, 0, 0, 0, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 2, 2, 2, 6, 6, 6],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 4, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
]
private def GArr : Array (Array ℤ) := #[
  #[8, 4, 5, 5, 5, 4, 5, 4, 2, 3, 6, 5, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 2],
  #[4, 9, 4, 6, 4, 5, 3, 3, 4, 5, 5, 5, 0, 1, 0, 3, 3, 3, 3, 3, 3, 2, 0],
  #[5, 4, 6, 4, 4, 3, 4, 4, 1, 3, 4, 5, 2, 3, 1, 3, 2, 2, 0, 3, 1, 2, 2],
  #[5, 6, 4, 8, 6, 5, 3, 5, 4, 4, 6, 6, 0, 3, 1, 3, 2, 4, 3, 3, 2, 1, 3],
  #[5, 4, 4, 6, 8, 6, 3, 4, 2, 4, 5, 6, 0, 4, 2, 4, 1, 4, 2, 3, 0, 3, 3],
  #[4, 5, 3, 5, 6, 7, 3, 3, 3, 4, 5, 5, 0, 3, 2, 3, 1, 4, 3, 2, 0, 3, 1],
  #[5, 3, 4, 3, 3, 3, 5, 3, 1, 2, 4, 4, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 1],
  #[4, 3, 4, 5, 4, 3, 3, 6, 3, 3, 4, 6, 2, 3, 1, 2, 0, 3, 1, 3, 2, 1, 3],
  #[2, 4, 1, 4, 2, 3, 1, 3, 5, 2, 3, 3, 0, 1, 1, 0, 0, 2, 3, 1, 2, 0, 0],
  #[3, 5, 3, 4, 4, 4, 2, 3, 2, 5, 3, 5, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 1],
  #[6, 5, 4, 6, 5, 5, 4, 4, 3, 3, 9, 4, 2, 2, 2, 3, 3, 3, 3, 1, 0, 0, 2],
  #[5, 5, 5, 6, 6, 5, 4, 6, 3, 5, 4, 9, 1, 4, 2, 3, 0, 4, 1, 5, 3, 3, 3],
  #[1, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 1, 3, 3, 4, 3, 2, 3, 1, 2, 2, 4, 0, 4, 2, 2, 0, 2, 0, 2, 0, 2, 2],
  #[3, 0, 1, 1, 2, 2, 2, 1, 1, 0, 2, 2, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 3, 3, 3, 4, 3, 2, 2, 0, 3, 3, 3, 0, 2, 0, 4, 2, 2, 0, 2, 0, 2, 2],
  #[3, 3, 2, 2, 1, 1, 2, 0, 0, 1, 3, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0],
  #[2, 3, 2, 4, 4, 4, 1, 3, 2, 3, 3, 4, 0, 2, 0, 2, 0, 4, 2, 2, 0, 2, 2],
  #[0, 3, 0, 3, 2, 3, 0, 1, 3, 1, 3, 1, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0],
  #[2, 3, 3, 3, 3, 2, 2, 3, 1, 3, 1, 5, 0, 2, 0, 2, 0, 2, 0, 4, 2, 2, 2],
  #[1, 3, 1, 2, 0, 0, 1, 2, 2, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0],
  #[1, 2, 2, 1, 3, 3, 1, 1, 0, 3, 0, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 0],
  #[2, 0, 2, 3, 3, 1, 1, 3, 0, 1, 2, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 4]
]
private def ULowArr : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def UUppArr : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def UArr : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def UinvArr : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 1, -1, -1, -1, 0, 0, -1, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def GUArr : Array (Array ℤ) := #[
  #[12, 4, 9, 9, 9, 4, 5, 8, 2, 3, 6, 5, 5, 7, 7, 7, 7, 6, 4, 6, 5, 5, 6],
  #[13, 9, 13, 15, 13, 5, 3, 12, 4, 5, 5, 5, 9, 10, 9, 12, 12, 12, 12, 12, 12, 11, 9],
  #[9, 4, 10, 8, 8, 3, 4, 8, 1, 3, 4, 5, 6, 7, 5, 7, 6, 6, 4, 7, 5, 6, 6],
  #[11, 6, 10, 14, 12, 5, 3, 11, 4, 4, 6, 6, 6, 9, 7, 9, 8, 10, 9, 9, 8, 7, 9],
  #[9, 4, 8, 10, 12, 6, 3, 8, 2, 4, 5, 6, 4, 8, 6, 8, 5, 8, 6, 7, 4, 7, 7],
  #[9, 5, 8, 10, 11, 7, 3, 8, 3, 4, 5, 5, 5, 8, 7, 8, 6, 9, 8, 7, 5, 8, 6],
  #[8, 3, 7, 6, 6, 3, 5, 6, 1, 2, 4, 4, 5, 5, 5, 5, 5, 4, 3, 5, 4, 4, 4],
  #[7, 3, 7, 8, 7, 3, 3, 9, 3, 3, 4, 6, 5, 6, 4, 5, 3, 6, 4, 6, 5, 4, 6],
  #[6, 4, 5, 8, 6, 3, 1, 7, 5, 2, 3, 3, 4, 5, 5, 4, 4, 6, 7, 5, 6, 4, 4],
  #[8, 5, 8, 9, 9, 4, 2, 8, 2, 5, 3, 5, 5, 7, 5, 8, 6, 8, 6, 8, 7, 8, 6],
  #[11, 5, 9, 11, 10, 5, 4, 9, 3, 3, 9, 4, 7, 7, 7, 8, 8, 8, 8, 6, 5, 5, 7],
  #[10, 5, 10, 11, 11, 5, 4, 11, 3, 5, 4, 9, 6, 9, 7, 8, 5, 9, 6, 10, 8, 8, 8],
  #[1, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4, 1, 4, 4, 5, 3, 2, 4, 1, 2, 2, 4, 1, 5, 3, 3, 1, 3, 1, 3, 1, 3, 3],
  #[3, 0, 1, 1, 2, 2, 2, 1, 1, 0, 2, 2, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0],
  #[6, 3, 6, 6, 7, 3, 2, 5, 0, 3, 3, 3, 3, 5, 3, 7, 5, 5, 3, 5, 3, 5, 5],
  #[6, 3, 5, 5, 4, 1, 2, 3, 0, 1, 3, 0, 3, 3, 3, 5, 7, 3, 3, 3, 3, 3, 3],
  #[5, 3, 5, 7, 7, 4, 1, 6, 2, 3, 3, 4, 3, 5, 3, 5, 3, 7, 5, 5, 3, 5, 5],
  #[3, 3, 3, 6, 5, 3, 0, 4, 3, 1, 3, 1, 3, 3, 3, 3, 3, 5, 7, 3, 3, 3, 3],
  #[5, 3, 6, 6, 6, 2, 2, 6, 1, 3, 1, 5, 3, 5, 3, 5, 3, 5, 3, 7, 5, 5, 5],
  #[4, 3, 4, 5, 3, 0, 1, 5, 2, 2, 0, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 3, 3],
  #[3, 2, 4, 3, 5, 3, 1, 3, 0, 3, 0, 3, 2, 4, 2, 4, 2, 4, 2, 4, 2, 6, 2],
  #[2, 0, 2, 3, 3, 1, 1, 3, 0, 1, 2, 3, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 4]
]
private def GpArr : Array (Array ℤ) := #[
  #[25, 13, 22, 24, 22, 9, 8, 20, 6, 8, 11, 10, 14, 17, 16, 19, 19, 18, 16, 18, 17, 16, 15],
  #[13, 9, 13, 15, 13, 5, 3, 12, 4, 5, 5, 5, 9, 10, 9, 12, 12, 12, 12, 12, 12, 11, 9],
  #[22, 13, 23, 23, 21, 8, 7, 20, 5, 8, 9, 10, 15, 17, 14, 19, 18, 18, 16, 19, 17, 17, 15],
  #[24, 15, 23, 29, 25, 10, 6, 23, 8, 9, 11, 11, 15, 19, 16, 21, 20, 22, 21, 21, 20, 18, 18],
  #[22, 13, 21, 25, 25, 11, 6, 20, 6, 9, 10, 11, 13, 18, 15, 20, 17, 20, 18, 19, 16, 18, 16],
  #[9, 5, 8, 10, 11, 7, 3, 8, 3, 4, 5, 5, 5, 8, 7, 8, 6, 9, 8, 7, 5, 8, 6],
  #[8, 3, 7, 6, 6, 3, 5, 6, 1, 2, 4, 4, 5, 5, 5, 5, 5, 4, 3, 5, 4, 4, 4],
  #[20, 12, 20, 23, 20, 8, 6, 21, 7, 8, 9, 11, 14, 16, 13, 17, 15, 18, 16, 18, 17, 15, 15],
  #[6, 4, 5, 8, 6, 3, 1, 7, 5, 2, 3, 3, 4, 5, 5, 4, 4, 6, 7, 5, 6, 4, 4],
  #[8, 5, 8, 9, 9, 4, 2, 8, 2, 5, 3, 5, 5, 7, 5, 8, 6, 8, 6, 8, 7, 8, 6],
  #[11, 5, 9, 11, 10, 5, 4, 9, 3, 3, 9, 4, 7, 7, 7, 8, 8, 8, 8, 6, 5, 5, 7],
  #[10, 5, 10, 11, 11, 5, 4, 11, 3, 5, 4, 9, 6, 9, 7, 8, 5, 9, 6, 10, 8, 8, 8],
  #[14, 9, 15, 15, 13, 5, 5, 14, 4, 5, 7, 6, 13, 10, 9, 12, 12, 12, 12, 12, 12, 11, 9],
  #[17, 10, 17, 19, 18, 8, 5, 16, 5, 7, 7, 9, 10, 15, 12, 15, 13, 15, 13, 15, 13, 14, 12],
  #[16, 9, 14, 16, 15, 7, 5, 13, 5, 5, 7, 7, 9, 12, 13, 12, 12, 12, 12, 12, 12, 11, 9],
  #[19, 12, 19, 21, 20, 8, 5, 17, 4, 8, 8, 8, 12, 15, 12, 19, 17, 17, 15, 17, 15, 16, 14],
  #[19, 12, 18, 20, 17, 6, 5, 15, 4, 6, 8, 5, 12, 13, 12, 17, 19, 15, 15, 15, 15, 14, 12],
  #[18, 12, 18, 22, 20, 9, 4, 18, 6, 8, 8, 9, 12, 15, 12, 17, 15, 19, 17, 17, 15, 16, 14],
  #[16, 12, 16, 21, 18, 8, 3, 16, 7, 6, 8, 6, 12, 13, 12, 15, 15, 17, 19, 15, 15, 14, 12],
  #[18, 12, 19, 21, 19, 7, 5, 18, 5, 8, 6, 10, 12, 15, 12, 17, 15, 17, 15, 19, 17, 16, 14],
  #[17, 12, 17, 20, 16, 5, 4, 17, 6, 7, 5, 8, 12, 13, 12, 15, 15, 15, 15, 17, 19, 14, 12],
  #[16, 11, 17, 18, 18, 8, 4, 15, 4, 8, 5, 8, 11, 14, 11, 16, 14, 16, 14, 16, 14, 17, 11],
  #[15, 9, 15, 18, 16, 6, 4, 15, 4, 6, 7, 8, 9, 12, 9, 14, 12, 14, 12, 14, 12, 11, 13]
]
private def GpinvArr : Array (Array ℤ) := #[
  #[4, -10, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 2, 2, 0, 2, 0, 0, 4, 2, 0, -1, -1],
  #[-10, 105, 1, 3, 5, 4, 5, 2, 5, 1, 7, 11, -8, -5, -9, -13, -6, -16, -20, -13, -14, 2, 6],
  #[-2, 1, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0, -2, -2, 0, 0, 0, 1, -1, -1, 1, 0, -1],
  #[0, 3, 0, 4, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 1, -2, -2, -1, 0, -2, 2, 0],
  #[-2, 5, 1, -2, 3, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, -2, 1, 1, -2, -1, 1, -1, 0],
  #[0, 4, 0, 0, 0, 4, -2, 0, 0, 0, 0, 0, 1, 0, -1, -2, 1, -2, -2, 1, 0, -1, 1],
  #[-2, 5, 1, 0, 1, -2, 3, 0, 1, 0, 1, 0, -2, -1, 0, 0, -1, 1, -1, -2, 0, 1, 0],
  #[0, 2, 0, 0, 0, 0, 0, 4, -2, 0, 0, 0, -2, -1, 0, 0, 0, -1, 1, 0, -1, 0, -2],
  #[-2, 5, 1, 0, 1, 0, 1, -2, 3, 0, 1, 0, 0, -1, 0, -1, 0, 0, -3, -1, 0, 1, 2],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 4, -2, 0, 1, 0, 1, -1, 1, -1, 1, 0, -2, -2, 1],
  #[-2, 7, 1, 0, 1, 0, 1, 0, 1, -2, 3, 0, -2, -1, -1, -1, -1, 0, -3, -1, 1, 2, 0],
  #[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -1, 0, -2, 0, 0, -2, 0, -2, -2, -1, -1],
  #[2, -8, -2, 0, -1, 1, -2, -2, 0, 1, -2, -1, 4, 2, 1, 0, 1, 0, 1, 2, 0, -1, 2],
  #[2, -5, -2, -2, 0, 0, -1, -1, -1, 0, -1, 0, 2, 4, -1, 0, 1, 1, 2, 1, 1, -2, 0],
  #[0, -9, 0, 1, -1, -1, 0, 0, 0, 1, -1, -2, 1, -1, 3, 1, 0, 1, 1, 1, 0, 1, 1],
  #[2, -13, 0, 1, -2, -2, 0, 0, -1, -1, -1, 0, 0, 0, 1, 5, -1, 2, 4, 1, 1, 0, -3],
  #[0, -6, 0, -2, 1, 1, -1, 0, 0, 1, -1, 0, 1, 1, 0, -1, 3, 1, 1, 1, 1, -2, 0],
  #[0, -16, 1, -2, 1, -2, 1, -1, 0, -1, 0, -2, 0, 1, 1, 2, 1, 6, 2, 1, 4, -1, -2],
  #[4, -20, -1, -1, -2, -2, -1, 1, -3, 1, -3, 0, 1, 2, 1, 4, 1, 2, 8, 2, 1, -2, -3],
  #[2, -13, -1, 0, -1, 1, -2, 0, -1, 0, -1, -2, 2, 1, 1, 1, 1, 1, 2, 4, 1, -1, -1],
  #[0, -14, 1, -2, 1, 0, 0, -1, 0, -2, 1, -2, 0, 1, 0, 1, 1, 4, 1, 1, 5, 0, -1],
  #[-1, 2, 0, 2, -1, -1, 1, 0, 1, -2, 2, -1, -1, -2, 1, 0, -2, -1, -2, -1, 0, 5, 2],
  #[-1, 6, -1, 0, 0, 1, 0, -2, 2, 1, 0, -1, 2, 0, 1, -3, 0, -2, -3, -1, -1, 2, 6]
]
private def SArr : Array (Array ℤ) := #[
  #[-12, -13, -22, -24, -22, -9, -8, -20, -6, -8, -11, -10, -14, -17, -16, -19, -19, -18, -16, -18, -17, -16, -15],
  #[0, -4, -13, -15, -13, -5, -3, -12, -4, -5, -5, -5, -9, -10, -9, -12, -12, -12, -12, -12, -12, -11, -9],
  #[0, 0, -11, -23, -21, -8, -7, -20, -5, -8, -9, -10, -15, -17, -14, -19, -18, -18, -16, -19, -17, -17, -15],
  #[0, 0, 0, -14, -25, -10, -6, -23, -8, -9, -11, -11, -15, -19, -16, -21, -20, -22, -21, -21, -20, -18, -18],
  #[0, 0, 0, 0, -12, -11, -6, -20, -6, -9, -10, -11, -13, -18, -15, -20, -17, -20, -18, -19, -16, -18, -16],
  #[0, 0, 0, 0, 0, -3, -3, -8, -3, -4, -5, -5, -5, -8, -7, -8, -6, -9, -8, -7, -5, -8, -6],
  #[0, 0, 0, 0, 0, 0, -2, -6, -1, -2, -4, -4, -5, -5, -5, -5, -5, -4, -3, -5, -4, -4, -4],
  #[0, 0, 0, 0, 0, 0, 0, -10, -7, -8, -9, -11, -14, -16, -13, -17, -15, -18, -16, -18, -17, -15, -15],
  #[0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -3, -3, -4, -5, -5, -4, -4, -6, -7, -5, -6, -4, -4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, -5, -5, -7, -5, -8, -6, -8, -6, -8, -7, -8, -6],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -7, -7, -7, -8, -8, -8, -8, -6, -5, -5, -7],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -6, -9, -7, -8, -5, -9, -6, -10, -8, -8, -8],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, -10, -9, -12, -12, -12, -12, -12, -12, -11, -9],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -12, -15, -13, -15, -13, -15, -13, -14, -12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, -12, -12, -12, -12, -12, -12, -11, -9],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -17, -17, -15, -17, -15, -16, -14],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -15, -15, -15, -15, -14, -12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -17, -17, -15, -16, -14],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -15, -15, -14, -12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -17, -16, -14],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -14, -12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -11],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6]
]
private def TArr : Array (Array ℤ) := #[
  #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2]
]
private def O23Arr : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, -2, 0, 0, 0, -2, -2, 0, 0, -2, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-3, 0, 0, 0, -2, -2, -2, 0, 0, 0, -2, -2, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 4, 2, 2, 2, 2, 2, 0, 0, 2, 4, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0],
  #[-3, -2, -2, -2, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0],
  #[1, 4, 0, 4, 2, 4, 0, 2, 4, 2, 4, 2, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0],
  #[1, -2, 0, -2, -2, -2, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0],
  #[1, 4, 2, 2, 0, 0, 2, 2, 2, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0],
  #[-1, -2, 0, -2, 0, 0, 0, -2, -2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0],
  #[3, 2, 4, 4, 6, 4, 2, 4, 0, 4, 2, 6, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4],
  #[-1, 2, 0, -2, 0, 2, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4]
]
private def shiftFlagsArr : Array ℤ := #[0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def mFlagsArr : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def masksArr : Array ℕ := #[2730, 7, 12, 16, 48, 67, 195, 256, 771, 1027, 3075, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def B4 : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet B4Arr i.1 j.1
private def G : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet GArr i.1 j.1
private def U_low : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet ULowArr i.1 j.1
private def U_upp : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet UUppArr i.1 j.1
private def Umat : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet UArr i.1 j.1
private def Uinv : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet UinvArr i.1 j.1
private def GUmat : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet GUArr i.1 j.1
private def Gp : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet GpArr i.1 j.1
private def Gpinv : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet GpinvArr i.1 j.1
private def Smat : Matrix (Fin 23) (Fin 23) ℤ := Matrix.of fun i j => arrGet SArr i.1 j.1
private def Tmat : Matrix (Fin 24) (Fin 23) ℤ := Matrix.of fun i j => arrGet TArr i.1 j.1
private def O23Mat : Matrix (Fin 24) (Fin 23) ℤ := Matrix.of fun i j => arrGet O23Arr i.1 j.1

private lemma foldl_and_true (n : ℕ) (p : Fin n → Bool) (init : Bool)
    (h : Fin.foldl n (fun ok i => ok && p i) init = true) :
    init = true ∧ ∀ i : Fin n, p i = true := by
  induction n generalizing init with
  | zero => exact ⟨h, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.foldl_succ] at h
    obtain ⟨hinit, hrest⟩ := ih (fun i => p i.succ) (init && p 0) h
    simp only [Bool.and_eq_true] at hinit
    refine ⟨hinit.1, fun i => Fin.cases hinit.2 hrest i⟩

private def checkMatMul (m k n : ℕ) (X : Matrix (Fin m) (Fin k) ℤ)
    (Y : Matrix (Fin k) (Fin n) ℤ) (Z : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  Fin.foldl m (fun ok i =>
    ok && Fin.foldl n (fun ok₂ j =>
      ok₂ && (Fin.foldl k (fun acc t => acc + X i t * Y t j) 0 == Z i j)) true) true

private def checkMatEq (m n : ℕ) (X Y : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  Fin.foldl m (fun ok i =>
    ok && Fin.foldl n (fun ok₂ j => ok₂ && (X i j == Y i j)) true) true

private lemma mat_mul_eq_of_bool {m k n : ℕ} (X : Matrix (Fin m) (Fin k) ℤ)
    (Y : Matrix (Fin k) (Fin n) ℤ) (Z : Matrix (Fin m) (Fin n) ℤ)
    (h : checkMatMul m k n X Y Z = true) :
    X * Y = Z := by
  ext i j
  rw [Matrix.mul_apply, ← zero_add (∑ t : Fin k, X i t * Y t j), sum_eq_foldl]
  have hi := (foldl_and_true m _ true h).2 i
  have hj := (foldl_and_true n _ true hi).2 j
  exact beq_iff_eq.mp hj

private lemma mat_eq_of_bool {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℤ)
    (h : checkMatEq m n X Y = true) :
    X = Y := by
  ext i j
  have hi := (foldl_and_true m _ true h).2 i
  have hj := (foldl_and_true n _ true hi).2 j
  exact beq_iff_eq.mp hj

private def checkLowerTri (n : ℕ) (X : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  Fin.foldl n (fun ok i =>
    ok && Fin.foldl n (fun ok₂ j => ok₂ && (!(decide (i.1 < j.1)) || (X i j == 0))) true) true

private lemma isLowerTri_of_bool {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ)
    (h : checkLowerTri n X = true) : X.IsLowerTriangular := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  have hi := (foldl_and_true n _ true h).2 i
  have hj := (foldl_and_true n _ true hi).2 j
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hj
  exact hj.resolve_left (not_not.mpr hij')

private lemma B4_mul_B4T : B4 * B4ᵀ = (16 : ℤ) • G := by
  apply mat_mul_eq_of_bool; decide
private lemma U_eq : U_low * U_upp = Umat := by
  apply mat_mul_eq_of_bool; decide
private lemma U_mul_inv : Umat * Uinv = 1 := by
  apply mat_mul_eq_of_bool; decide
private lemma inv_mul_U : Uinv * Umat = 1 := by
  apply mat_mul_eq_of_bool; decide
private lemma GU_eq : G * Umat = GUmat := by
  apply mat_mul_eq_of_bool; decide
private lemma Gp_eq : Umatᵀ * GUmat = Gp := by
  apply mat_mul_eq_of_bool; decide
private lemma Gp_mul_inv : Gp * Gpinv = 1 := by
  apply mat_mul_eq_of_bool; decide
private lemma inv_mul_Gp : Gpinv * Gp = 1 := by
  apply mat_mul_eq_of_bool; decide
private lemma Gp_symm : Gpᵀ = Gp := by
  apply mat_eq_of_bool; decide
private lemma Gpinv_symm : Gpinvᵀ = Gpinv := by
  apply mat_eq_of_bool; decide
private lemma Gp_S_eq : Gp + Smat + Smatᵀ = 1 := by
  apply mat_eq_of_bool; decide
private lemma T_B4T_eq : Tmat * B4ᵀ = (4 : ℤ) • O23Mat := by
  apply mat_mul_eq_of_bool; decide
private lemma TT_T_eq : Tmatᵀ * Tmat = (8 : ℤ) • (1 : Matrix (Fin 23) (Fin 23) ℤ) := by
  apply mat_mul_eq_of_bool; decide

private lemma Umat_mulVec_inj {x : Fin 23 → ℤ} (hx : Umat *ᵥ x = 0) : x = 0 := by
  have h1 : x = (Uinv * Umat) *ᵥ x := by rw [inv_mul_U, Matrix.one_mulVec]
  rw [h1, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

private def shiftVec : Fin 24 → ℤ := fun i => if i.1 < 2 then 2 else 0
private def v0Vec : Fin 24 → ℤ := fun i => if i.1 < 2 then 4 else 0

private lemma v0_eq_two_shift : v0Vec = (2 : ℤ) • shiftVec := by
  ext i; dsimp [v0Vec, shiftVec]; split_ifs <;> ring

private lemma shiftVec_sq : ∑ i : Fin 24, shiftVec i ^ 2 = 8 := by decide

private lemma v0_inLeech : InLeech v0Vec := by
  refine ⟨0, Or.inl rfl, ?_, ?_, 0, ?_⟩
  · decide
  · decide
  · intro i; revert i; decide

private lemma O23Col_dot_v0 : ∀ (j : Fin 23), (∑ i : Fin 24, O23Mat i j * v0Vec i) = 0 := by
  decide

private lemma O23Col_shifted_inLeech (j : Fin 23) :
    InLeech (fun i => O23Mat i j + shiftFlagsArr.getD j.1 0 * shiftVec i) := by
  refine ⟨mFlagsArr.getD j.1 0, ?_, ?_, ?_, BitVec.ofNat 12 (masksArr.getD j.1 0), ?_⟩
  · revert j; decide
  · revert j; decide
  · revert j; decide
  · intro i; revert j i; decide

private lemma G_pos_def {y : Fin 23 → ℤ} (hy : y ≠ 0) : 3 ≤ y ⬝ᵥ (G *ᵥ y) := by
  let zO23 : Fin 24 → ℤ := O23Mat *ᵥ y
  have hO23_sq : ∑ i : Fin 24, zO23 i ^ 2 = 8 * (y ⬝ᵥ (G *ᵥ y)) := by
    have h1 : (4 : ℤ) • zO23 = Tmat *ᵥ (B4ᵀ *ᵥ y) := by
      dsimp [zO23]
      rw [← Matrix.smul_mulVec, ← T_B4T_eq, Matrix.mulVec_mulVec]
    have h16 : ∑ i : Fin 24, ((4 : ℤ) • zO23) i ^ 2 = 16 * ∑ i : Fin 24, zO23 i ^ 2 := by
      simp [Finset.mul_sum]; ring_nf
    have hT : ∑ i : Fin 24, (Tmat *ᵥ (B4ᵀ *ᵥ y)) i ^ 2 = 8 * ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 := by
      let u := B4ᵀ *ᵥ y
      have hdot : ∑ i : Fin 24, (Tmat *ᵥ u) i ^ 2 = (Tmat *ᵥ u) ⬝ᵥ (Tmat *ᵥ u) := by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Tmat u, Matrix.vecMul_vecMul,
        TT_T_eq, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]
      dsimp [u]
      simp [dotProduct, sq]
    have hB4 : ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 = 16 * (y ⬝ᵥ (G *ᵥ y)) := by
      have hdot : ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 = (B4ᵀ *ᵥ y) ⬝ᵥ (B4ᵀ *ᵥ y) := by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B4ᵀ y, Matrix.vecMul_vecMul,
        Matrix.transpose_transpose, B4_mul_B4T, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hmul : 16 * ∑ i : Fin 24, zO23 i ^ 2 = 16 * (8 * (y ⬝ᵥ (G *ᵥ y))) := by
      calc
        16 * ∑ i : Fin 24, zO23 i ^ 2
            = ∑ i : Fin 24, ((4 : ℤ) • zO23) i ^ 2 := h16.symm
        _ = ∑ i : Fin 24, (Tmat *ᵥ (B4ᵀ *ᵥ y)) i ^ 2 := by rw [h1]
        _ = 8 * ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 := hT
        _ = 8 * (16 * (y ⬝ᵥ (G *ᵥ y))) := by rw [hB4]
        _ = 16 * (8 * (y ⬝ᵥ (G *ᵥ y))) := by ring
    linarith
  have hz_ne : zO23 ≠ 0 := by
    intro h0
    rw [h0] at hO23_sq
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hO23_sq
    have hGy0 : y ⬝ᵥ (G *ᵥ y) = 0 := by linarith
    have hB4_sq : ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 = 0 := by
      have hdot : ∑ i : Fin 23, (B4ᵀ *ᵥ y) i ^ 2 = (B4ᵀ *ᵥ y) ⬝ᵥ (B4ᵀ *ᵥ y) := by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B4ᵀ y, Matrix.vecMul_vecMul,
        Matrix.transpose_transpose, B4_mul_B4T, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, hGy0, mul_zero]
    have hB4_0 : B4ᵀ *ᵥ y = 0 := by
      ext i
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg ((B4ᵀ *ᵥ y) j)) (Finset.mem_univ i)
      rw [hB4_sq] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hG_0 : G *ᵥ y = 0 := by
      have h16 : (16 : ℤ) • (G *ᵥ y) = 0 := by
        rw [← Matrix.smul_mulVec, ← B4_mul_B4T, ← Matrix.mulVec_mulVec, hB4_0,
          Matrix.mulVec_zero]
      ext i
      have := congrFun h16 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at this
      exact this
    have hy0 : y = 0 := by
      have hUG : (Umat * Gpinv * Umatᵀ) * G = 1 := by
        calc
          (Umat * Gpinv * Umatᵀ) * G
              = Umat * Gpinv * (Umatᵀ * G) := by simp [Matrix.mul_assoc]
          _ = Umat * Gpinv * (Umatᵀ * G * (Umat * Uinv)) := by rw [U_mul_inv, Matrix.mul_one]
          _ = Umat * (Gpinv * (Umatᵀ * (G * Umat))) * Uinv := by simp [Matrix.mul_assoc]
          _ = Umat * (Gpinv * Gp) * Uinv := by rw [GU_eq, Gp_eq]
          _ = Umat * Uinv := by rw [inv_mul_Gp, Matrix.mul_one]
          _ = 1 := U_mul_inv
      have h1 : y = ((Umat * Gpinv * Umatᵀ) * G) *ᵥ y := by rw [hUG, Matrix.one_mulVec]
      rw [h1, ← Matrix.mulVec_mulVec, hG_0, Matrix.mulVec_zero]
    exact hy hy0
  let s : ℤ := ∑ j : Fin 23, y j * shiftFlagsArr.getD j.1 0
  let q : ℤ := s / 2
  let k : ℤ := s % 2
  have hsk : s = 2 * q + k := by dsimp [q, k]; omega
  let zShift : Fin 24 → ℤ := zO23 + k • shiftVec
  have hsum_inLeech : InLeech (∑ j : Fin 23, y j • (fun i => O23Mat i j + shiftFlagsArr.getD j.1 0 * shiftVec i)) := by
    refine Finset.sum_induction _ InLeech (fun _ _ h₁ h₂ => inLeech_add h₁ h₂) leech_zero ?_
    intro j _
    exact inLeech_smul (y j) (O23Col_shifted_inLeech j)
  have hsum_eq : (∑ j : Fin 23, y j • (fun i => O23Mat i j + shiftFlagsArr.getD j.1 0 * shiftVec i)) =
      zO23 + s • shiftVec := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, zO23, Matrix.mulVec,
      dotProduct, s, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hzShift_eq : zShift = (zO23 + s • shiftVec) + (-q) • v0Vec := by
    ext i
    dsimp [zShift]
    rw [v0_eq_two_shift]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsk]; ring
  have hzShift_inLeech : InLeech zShift := by
    rw [hzShift_eq, ← hsum_eq]
    exact inLeech_add hsum_inLeech (inLeech_smul (-q) v0_inLeech)
  have hdot_v0 : zO23 ⬝ᵥ v0Vec = 0 := by
    dsimp [zO23, dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc
      ∑ i : Fin 24, O23Mat i j * y j * v0Vec i
          = y j * ∑ i : Fin 24, O23Mat i j * v0Vec i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = y j * 0 := by rw [O23Col_dot_v0 j]
      _ = 0 := mul_zero _
  have hzShift_ne : zShift ≠ 0 := by
    by_cases hk0 : k = 0
    · simpa [zShift, hk0] using hz_ne
    · have hk1 : k = 1 := by dsimp [k] at hk0 ⊢; omega
      intro h0
      have hdot : zShift ⬝ᵥ v0Vec = 0 := by rw [h0]; simp
      have hv0sq : shiftVec ⬝ᵥ v0Vec = 16 := by decide
      have hcalc : zShift ⬝ᵥ v0Vec = zO23 ⬝ᵥ v0Vec + k * (shiftVec ⬝ᵥ v0Vec) := by
        dsimp [zShift]
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot_v0, hk1, hv0sq] at hcalc
      linarith
  have hmin := leech_min_norm hzShift_ne hzShift_inLeech
  have hdot_shift : zO23 ⬝ᵥ shiftVec = 0 := by
    have h2 : 2 * (zO23 ⬝ᵥ shiftVec) = zO23 ⬝ᵥ v0Vec := by
      rw [v0_eq_two_shift, dotProduct_smul, smul_eq_mul]
    linarith
  have hzShift_sq : ∑ i : Fin 24, zShift i ^ 2 = ∑ i : Fin 24, zO23 i ^ 2 + k ^ 2 * 8 := by
    calc
      ∑ i : Fin 24, zShift i ^ 2
          = ∑ i : Fin 24, (zO23 i ^ 2 + 2 * k * (zO23 i * shiftVec i) + k ^ 2 * shiftVec i ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [zShift]; ring
      _ = ∑ i : Fin 24, zO23 i ^ 2 + 2 * k * (zO23 ⬝ᵥ shiftVec) + k ^ 2 * ∑ i : Fin 24, shiftVec i ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, dotProduct]
      _ = ∑ i : Fin 24, zO23 i ^ 2 + k ^ 2 * 8 := by rw [hdot_shift, shiftVec_sq]; ring
  have hk_le : k ^ 2 ≤ 1 := by
    have h0 : 0 ≤ k := Int.emod_nonneg _ (by norm_num)
    have h2 : k < 2 := Int.emod_lt_of_pos _ (by norm_num)
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_219106.main := by
  let B : Matrix (Fin 23) (Fin 23) ℝ := (1 / 4 : ℝ) • B4ᵀ.map Int.cast
  let Uℝ : Matrix (Fin 23) (Fin 23) ℝ := Umat.map Int.cast
  let B1 : Matrix (Fin 23) (Fin 23) ℝ := B * Uℝ
  let D_B1 : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℝ := Matrix.fromBlocks B1 0 0 B1
  let Q0ℤ : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ := Matrix.fromBlocks 1 1 0 1
  let D_invℤ : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ := Matrix.fromBlocks 1 0 0 Gpinv
  let L_Sℤ : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ := Matrix.fromBlocks 1 0 Smat 1
  let R0ℤ : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ := Matrix.fromBlocks 1 (-1) 0 1
  let Pℤ : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ := Q0ℤ * D_invℤ * L_Sℤ * R0ℤ
  let M : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℝ := D_B1 * Pℤ.map Int.cast
  have hmap_one : (1 : Matrix (Fin 23) (Fin 23) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hmap_zero : (0 : Matrix (Fin 23) (Fin 23) ℤ).map (Int.cast : ℤ → ℝ) = 0 := by
    ext i j; simp
  have hmap_neg : ∀ (X : Matrix (Fin 23) (Fin 23) ℤ),
      (-X).map (Int.cast : ℤ → ℝ) = -(X.map Int.cast) := by
    intro X; ext i j; simp
  have hBT_B : Bᵀ * B = G.map Int.cast := by
    ext i j
    have hij : (B4 * B4ᵀ) i j = 16 * G i j := by
      rw [B4_mul_B4T]; simp
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul] at hij ⊢
    have hreal : (∑ k : Fin 23, (B4 i k : ℝ) * (B4 j k : ℝ)) = 16 * (G i j : ℝ) := by
      exact_mod_cast hij
    calc
      ∑ k : Fin 23, ((1 / 4 : ℝ) * (B4 i k : ℝ)) * ((1 / 4 : ℝ) * (B4 j k : ℝ))
          = (1 / 16 : ℝ) * ∑ k : Fin 23, (B4 i k : ℝ) * (B4 j k : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (G i j : ℝ) := by rw [hreal]; ring
  have hB1T_B1 : B1ᵀ * B1 = Gp.map Int.cast := by
    have h2 : G.map (Int.cast : ℤ → ℝ) * Umat.map Int.cast = GUmat.map Int.cast := by
      ext a b
      simpa [Matrix.mul_apply] using congrArg (fun A => (A a b : ℝ)) GU_eq
    have h1 : (Umat.map (Int.cast : ℤ → ℝ))ᵀ * (G.map Int.cast * Umat.map Int.cast) =
        Gp.map Int.cast := by
      rw [h2]
      ext i j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrArg (fun A => (A i j : ℝ)) Gp_eq
    dsimp [B1, Uℝ]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B _, hBT_B]
    exact h1
  have hsplit_pres : ∀ x : (Fin 23 ⊕ Fin 23) → ℝ, splitForm (M.mulVec x) = splitForm x := by
    let J : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℝ := Matrix.fromBlocks 1 0 0 (-1)
    have hsplit_eq : ∀ v : (Fin 23 ⊕ Fin 23) → ℝ, splitForm v = v ⬝ᵥ (J *ᵥ v) := by
      intro v
      dsimp [splitForm, J]
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Matrix.neg_mulVec, Finset.sum_neg_distrib, sub_eq_add_neg, sq]
    have hMJ : Mᵀ * J * M = J := by
      let Gpℝ : Matrix (Fin 23) (Fin 23) ℝ := Gp.map Int.cast
      let Gpinvℝ : Matrix (Fin 23) (Fin 23) ℝ := Gpinv.map Int.cast
      let Sℝ : Matrix (Fin 23) (Fin 23) ℝ := Smat.map Int.cast
      have hGp_Gpinv : Gpℝ * Gpinvℝ = 1 := by
        ext i j
        simpa [Gpℝ, Gpinvℝ, Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun A => (A i j : ℝ)) Gp_mul_inv
      have hGpinv_Gp : Gpinvℝ * Gpℝ = 1 := by
        ext i j
        simpa [Gpℝ, Gpinvℝ, Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun A => (A i j : ℝ)) inv_mul_Gp
      have hGpinvT : Gpinvℝᵀ = Gpinvℝ := by
        ext i j
        simpa [Gpinvℝ] using congrArg (fun A => (A i j : ℝ)) Gpinv_symm
      have hGp_S : Gpℝ + Sℝ + Sℝᵀ = 1 := by
        ext i j
        simpa [Gpℝ, Sℝ, Matrix.one_apply] using congrArg (fun A => (A i j : ℝ)) Gp_S_eq
      have h1 : D_B1ᵀ * J * D_B1 = Matrix.fromBlocks Gpℝ 0 0 (-Gpℝ) := by
        dsimp [D_B1, J]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp [hB1T_B1, Gpℝ]
      have h2 : (Q0ℤ.map Int.cast)ᵀ * Matrix.fromBlocks Gpℝ 0 0 (-Gpℝ) * (Q0ℤ.map Int.cast) =
          Matrix.fromBlocks Gpℝ Gpℝ Gpℝ 0 := by
        dsimp [Q0ℤ]
        simp only [Matrix.fromBlocks_map, hmap_one, hmap_zero,
          Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.fromBlocks_multiply]
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
      have h3 : (D_invℤ.map Int.cast)ᵀ * Matrix.fromBlocks Gpℝ Gpℝ Gpℝ 0 * (D_invℤ.map Int.cast) =
          Matrix.fromBlocks Gpℝ 1 1 0 := by
        dsimp [D_invℤ]
        simp only [Matrix.fromBlocks_map, hmap_one, hmap_zero,
          Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.fromBlocks_multiply]
        rw [hGpinvT]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        change Matrix.fromBlocks Gpℝ (Gpℝ * Gpinvℝ) (Gpinvℝ * Gpℝ) 0 = Matrix.fromBlocks Gpℝ 1 1 0
        rw [hGp_Gpinv, hGpinv_Gp]
      have h4 : (L_Sℤ.map Int.cast)ᵀ * Matrix.fromBlocks Gpℝ 1 1 0 * (L_Sℤ.map Int.cast) =
          Matrix.fromBlocks 1 1 1 0 := by
        dsimp [L_Sℤ]
        simp only [Matrix.fromBlocks_map, hmap_one, hmap_zero,
          Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        change Matrix.fromBlocks (Gpℝ + Sℝᵀ + Sℝ) 1 1 0 = Matrix.fromBlocks 1 1 1 0
        rw [show Gpℝ + Sℝᵀ + Sℝ = Gpℝ + Sℝ + Sℝᵀ by abel, hGp_S]
      have h5 : (R0ℤ.map Int.cast)ᵀ * Matrix.fromBlocks 1 1 1 0 * (R0ℤ.map Int.cast) = J := by
        dsimp [R0ℤ, J]
        simp only [Matrix.fromBlocks_map, hmap_one, hmap_zero, hmap_neg,
          Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.transpose_neg, Matrix.fromBlocks_multiply]
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
      have hmap_mul46 : ∀ (X Y : Matrix (Fin 23 ⊕ Fin 23) (Fin 23 ⊕ Fin 23) ℤ),
          (X * Y).map (Int.cast : ℤ → ℝ) = X.map Int.cast * Y.map Int.cast := by
        intro X Y; ext i j; simp [Matrix.mul_apply]
      dsimp [M, Pℤ]
      rw [hmap_mul46, hmap_mul46, hmap_mul46]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have h9 : (R0ℤ.map Int.cast)ᵀ * ((L_Sℤ.map Int.cast)ᵀ * ((D_invℤ.map Int.cast)ᵀ *
          ((Q0ℤ.map Int.cast)ᵀ * (D_B1ᵀ * J * D_B1) * Q0ℤ.map Int.cast) *
          D_invℤ.map Int.cast) * L_Sℤ.map Int.cast) * R0ℤ.map Int.cast = J := by
        rw [h1, h2, h3, h4, h5]
      simpa only [Matrix.mul_assoc] using h9
    intro x
    calc
      splitForm (M *ᵥ x)
          = (M *ᵥ x) ⬝ᵥ (J *ᵥ (M *ᵥ x)) := hsplit_eq (M *ᵥ x)
      _ = (x ᵥ* Mᵀ) ⬝ᵥ ((J * M) *ᵥ x) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose M x]
      _ = ((x ᵥ* Mᵀ) ᵥ* (J * M)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (x ᵥ* (Mᵀ * J * M)) ⬝ᵥ x := by
            rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
      _ = x ⬝ᵥ (J *ᵥ x) := by rw [hMJ, ← Matrix.dotProduct_mulVec]
      _ = splitForm x := (hsplit_eq x).symm
  refine ⟨23, M, by norm_num, ?_, hsplit_pres, ?_⟩
  · have hB4_tri : (B4ᵀ).IsLowerTriangular := isLowerTri_of_bool B4ᵀ (by decide)
    have hB4_det : (B4ᵀ).det = (4 : ℤ) ^ 23 := by
      rw [Matrix.det_of_isLowerTriangular B4ᵀ hB4_tri]
      decide
    have hB_det : B.det = 1 := by
      dsimp [B]
      rw [Matrix.det_smul, Fintype.card_fin]
      rw [show (B4ᵀ.map Int.cast).det = (B4ᵀ.det : ℝ) from
        (RingHom.map_det (Int.castRingHom ℝ) B4ᵀ).symm, hB4_det]
      norm_num
    have hUlow_tri : U_low.IsLowerTriangular := isLowerTri_of_bool U_low (by decide)
    have hUupp_tri : (U_uppᵀ).IsLowerTriangular := isLowerTri_of_bool U_uppᵀ (by decide)
    have hUlow_det : U_low.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular U_low hUlow_tri]
      decide
    have hUupp_det : U_upp.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isLowerTriangular U_uppᵀ hUupp_tri]
      decide
    have hU_det : Umat.det = 1 := by
      rw [← U_eq, Matrix.det_mul, hUlow_det, hUupp_det, mul_one]
    have hB1_det : B1.det = 1 := by
      dsimp [B1, Uℝ]
      rw [Matrix.det_mul, hB_det, show (Umat.map Int.cast).det = (Umat.det : ℝ) from
        (RingHom.map_det (Int.castRingHom ℝ) Umat).symm, hU_det]
      norm_num
    have hDB1_det : D_B1.det = 1 := by
      dsimp [D_B1]
      rw [Matrix.det_fromBlocks_zero₂₁, hB1_det, mul_one]
    have hGp_det : Gp.det = 1 := by
      have hGp_real : (Gp.det : ℝ) = 1 := by
        have hdet : (Gp.map Int.cast).det = (B1ᵀ * B1).det := congrArg Matrix.det hB1T_B1.symm
        rw [show (Gp.map Int.cast).det = (Gp.det : ℝ) from
          (RingHom.map_det (Int.castRingHom ℝ) Gp).symm] at hdet
        rw [Matrix.det_mul, Matrix.det_transpose, hB1_det, mul_one] at hdet
        exact hdet
      exact_mod_cast hGp_real
    have hGpinv_det : Gpinv.det = 1 := by
      have hmul : Gp.det * Gpinv.det = 1 := by
        rw [← Matrix.det_mul, Gp_mul_inv, Matrix.det_one]
      rw [hGp_det, one_mul] at hmul
      exact hmul
    have hP_det : Pℤ.det = 1 := by
      dsimp [Pℤ, Q0ℤ, D_invℤ, L_Sℤ, R0ℤ]
      simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, mul_one, hGpinv_det]
    dsimp [M]
    rw [Matrix.det_mul, hDB1_det, show (Pℤ.map Int.cast).det = (Pℤ.det : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) Pℤ).symm, hP_det]
    norm_num
  · intro z hz hsplitz
    let w : Fin 23 ⊕ Fin 23 → ℤ := Pℤ *ᵥ z
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hR : R0ℤ *ᵥ z = 0 → z = 0 := by
        intro h
        have h1 : (Matrix.fromBlocks (1 : Matrix (Fin 23) (Fin 23) ℤ) 1 0 1) * R0ℤ = 1 := by
          dsimp [R0ℤ]
          rw [Matrix.fromBlocks_multiply]
          simp
        rw [← Matrix.one_mulVec z, ← h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      have hL : ∀ v, L_Sℤ *ᵥ v = 0 → v = 0 := by
        intro v h
        have h1 : (Matrix.fromBlocks (1 : Matrix (Fin 23) (Fin 23) ℤ) 0 (-Smat) 1) * L_Sℤ = 1 := by
          dsimp [L_Sℤ]
          rw [Matrix.fromBlocks_multiply]
          simp
        rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      have hD : ∀ v, D_invℤ *ᵥ v = 0 → v = 0 := by
        intro v h
        have h1 : (Matrix.fromBlocks (1 : Matrix (Fin 23) (Fin 23) ℤ) 0 0 Gp) * D_invℤ = 1 := by
          dsimp [D_invℤ]
          rw [Matrix.fromBlocks_multiply]
          simp [Gp_mul_inv]
        rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      have hQ : ∀ v, Q0ℤ *ᵥ v = 0 → v = 0 := by
        intro v h
        have h1 : (Matrix.fromBlocks (1 : Matrix (Fin 23) (Fin 23) ℤ) (-1) 0 1) * Q0ℤ = 1 := by
          dsimp [Q0ℤ]
          rw [Matrix.fromBlocks_multiply]
          simp
        rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      dsimp [w, Pℤ] at hw0
      simp only [← Matrix.mulVec_mulVec] at hw0
      exact hz (hR (hL _ (hD _ (hQ _ hw0))))
    let w₁ : Fin 23 → ℤ := fun i => w (Sum.inl i)
    let w₂ : Fin 23 → ℤ := fun i => w (Sum.inr i)
    let y₁ : Fin 23 → ℤ := Umat *ᵥ w₁
    let y₂ : Fin 23 → ℤ := Umat *ᵥ w₂
    have hy_ne : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
      by_contra! h0
      have hw1 : w₁ = 0 := Umat_mulVec_inj h0.1
      have hw2 : w₂ = 0 := Umat_mulVec_inj h0.2
      apply hw_ne
      ext i; rcases i with i | i
      · exact congrFun hw1 i
      · exact congrFun hw2 i
    have hM_mul : M.mulVec (fun j => (z j : ℝ)) =
        Sum.elim (B *ᵥ fun i => (y₁ i : ℝ)) (B *ᵥ fun i => (y₂ i : ℝ)) := by
      have hw_real : (Pℤ.map Int.cast) *ᵥ (fun j => (z j : ℝ)) = fun j => (w j : ℝ) := by
        ext i
        simp [w, Matrix.mulVec, dotProduct]
      have hU_y1 : Uℝ *ᵥ (fun i => (w₁ i : ℝ)) = fun i => (y₁ i : ℝ) := by
        ext i; simp [y₁, Uℝ, w₁, Matrix.mulVec, dotProduct]
      have hU_y2 : Uℝ *ᵥ (fun i => (w₂ i : ℝ)) = fun i => (y₂ i : ℝ) := by
        ext i; simp [y₂, Uℝ, w₂, Matrix.mulVec, dotProduct]
      dsimp [M]
      rw [← Matrix.mulVec_mulVec, hw_real]
      dsimp [D_B1]
      rw [Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      have h1 : B1 *ᵥ ((fun j => (w j : ℝ)) ∘ Sum.inl) = B *ᵥ fun i => (y₁ i : ℝ) := by
        dsimp [B1]
        rw [show ((fun j => (w j : ℝ)) ∘ Sum.inl) = fun i => (w₁ i : ℝ) from rfl,
          ← Matrix.mulVec_mulVec, hU_y1]
      have h2 : B1 *ᵥ ((fun j => (w j : ℝ)) ∘ Sum.inr) = B *ᵥ fun i => (y₂ i : ℝ) := by
        dsimp [B1]
        rw [show ((fun j => (w j : ℝ)) ∘ Sum.inr) = fun i => (w₂ i : ℝ) from rfl,
          ← Matrix.mulVec_mulVec, hU_y2]
      rw [h1, h2]
    have hsq_eq : ∀ y : Fin 23 → ℤ,
        ∑ i : Fin 23, (B *ᵥ fun j => (y j : ℝ)) i ^ 2 = ((y ⬝ᵥ (G *ᵥ y) : ℤ) : ℝ) := by
      intro y
      let yℝ : Fin 23 → ℝ := fun j => (y j : ℝ)
      have h1 : ∑ i : Fin 23, (B *ᵥ yℝ) i ^ 2 = (B *ᵥ yℝ) ⬝ᵥ (B *ᵥ yℝ) := by
        simp [dotProduct, sq]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B yℝ, Matrix.vecMul_vecMul, hBT_B,
        ← Matrix.dotProduct_mulVec]
      simp [yℝ, dotProduct, Matrix.mulVec]
    have hsplit_zero : splitForm (M.mulVec (fun j => (z j : ℝ))) = 0 :=
      (hsplit_pres _).trans hsplitz
    have hnorm_eq : y₁ ⬝ᵥ (G *ᵥ y₁) = y₂ ⬝ᵥ (G *ᵥ y₂) := by
      have hsf : splitForm (M.mulVec (fun j => (z j : ℝ))) =
          ((y₁ ⬝ᵥ (G *ᵥ y₁) : ℤ) : ℝ) - ((y₂ ⬝ᵥ (G *ᵥ y₂) : ℤ) : ℝ) := by
        rw [hM_mul]
        dsimp [splitForm]
        rw [hsq_eq y₁, hsq_eq y₂]
      rw [hsf] at hsplit_zero
      have hreal : ((y₁ ⬝ᵥ (G *ᵥ y₁) : ℤ) : ℝ) = ((y₂ ⬝ᵥ (G *ᵥ y₂) : ℤ) : ℝ) :=
        sub_eq_zero.mp hsplit_zero
      exact_mod_cast hreal
    have hy1_ge : 3 ≤ y₁ ⬝ᵥ (G *ᵥ y₁) := by
      rcases hy_ne with h1 | h2
      · exact G_pos_def h1
      · by_cases h1 : y₁ = 0
        · exfalso
          have h0 : y₁ ⬝ᵥ (G *ᵥ y₁) = 0 := by simp [h1]
          have h3 : 3 ≤ y₂ ⬝ᵥ (G *ᵥ y₂) := G_pos_def h2
          linarith
        · exact G_pos_def h1
    have hy2_ge : 3 ≤ y₂ ⬝ᵥ (G *ᵥ y₂) := by linarith
    have hsum_eq : ∑ i : Fin 23 ⊕ Fin 23, (M.mulVec (fun j => (z j : ℝ)) i) ^ 2 =
        ((y₁ ⬝ᵥ (G *ᵥ y₁) : ℤ) : ℝ) + ((y₂ ⬝ᵥ (G *ᵥ y₂) : ℤ) : ℝ) := by
      rw [hM_mul, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hsq_eq y₁, hsq_eq y₂]
    rw [hsum_eq]
    have hy1_r : (3 : ℝ) ≤ ((y₁ ⬝ᵥ (G *ᵥ y₁) : ℤ) : ℝ) := by exact_mod_cast hy1_ge
    have hy2_r : (3 : ℝ) ≤ ((y₂ ⬝ᵥ (G *ᵥ y₂) : ℤ) : ℝ) := by exact_mod_cast hy2_ge
    linarith
