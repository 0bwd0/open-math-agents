import OMAStatements.S_mo_474166
import Mathlib

open Finset OMA.S_mo_474166

namespace Sol474166

def Bs (x : ℕ → ℕ) (j k : ℕ) : ℕ := ∑ t ∈ range k, k.choose t * x (j - k + 1 + t)

def Q (u : ℕ → ℕ) (k : ℕ) : ℕ := u 1 + k * u 2 + ∑ s ∈ Ico 3 (k+1), u s

lemma pascal (y : ℕ → ℕ) (k : ℕ) :
    ∑ t ∈ range (k+1), (k+1).choose t * y t =
      ∑ t ∈ range k, k.choose t * y (t+1) + y k + ∑ t ∈ range k, k.choose t * y t := by
  have h1 : ∑ t ∈ range (k+1), (k+1).choose t * y t
      = y 0 + ∑ t ∈ range k, (k.choose t + k.choose (t+1)) * y (t+1) := by
    rw [sum_range_succ']; simp [Nat.choose_succ_succ, add_comm]
  have h2 : ∑ t ∈ range (k+1), k.choose t * y t
      = y 0 + ∑ t ∈ range k, k.choose (t+1) * y (t+1) := by
    rw [sum_range_succ']; simp [add_comm]
  have h3 : ∑ t ∈ range (k+1), k.choose t * y t = ∑ t ∈ range k, k.choose t * y t + y k := by
    rw [sum_range_succ]; simp
  rw [h1]; simp only [add_mul, sum_add_distrib]; omega

lemma keyP (x u : ℕ → ℕ) (j : ℕ) (h1 : u 1 = x (j-1)) (h2 : u 2 = x j)
    (hk : ∀ k, 3 ≤ k → k ≤ j → u k = Bs x (j-1) (k-1)) :
    ∀ k, 2 ≤ k → k ≤ j → Q u k = Bs x j k := by
  intro k hk2 hkj
  induction k, hk2 using Nat.le_induction with
  | base =>
    simp only [Q, Bs, sum_range_succ, sum_range_zero, Ico_self, sum_empty, h1, h2]
    rw [show j - 2 + 1 + 0 = j - 1 by omega]
    rw [show j - 1 + 1 = j by omega]
    norm_num
  | succ k hk2 ih =>
    have ih' := ih (by omega)
    have hQ : Q u (k+1) = Q u k + u 2 + u (k+1) := by
      simp only [Q]; rw [sum_Ico_succ_top (by omega : 3 ≤ k+1)]; ring
    rw [hQ, ih', h2, hk (k+1) (by omega) hkj]
    have A1 : Bs x j (k+1) = ∑ t ∈ range (k+1), (k+1).choose t * x (j - k + t) := by
      apply sum_congr rfl; intro t _; rw [show j - (k+1) + 1 + t = j - k + t by omega]
    have A2 : Bs x j k = ∑ t ∈ range k, k.choose t * x (j - k + (t+1)) := by
      apply sum_congr rfl; intro t _; rw [show j - k + 1 + t = j - k + (t+1) by omega]
    have A3 : Bs x (j-1) (k+1-1) = ∑ t ∈ range k, k.choose t * x (j - k + t) := by
      simp only [Nat.add_sub_cancel, Bs]
      apply sum_congr rfl; intro t _; rw [show j - 1 - k + 1 + t = j - k + t by omega]
    rw [A1, A2, A3, pascal (fun t => x (j - k + t)) k]
    rw [show j - k + k = j by omega]

def jf (x v5 : ℕ → ℕ) (J : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) :=
  (List.range J).foldl (fun s t => jStep x s (t + 2)) ((fun _ => 0), x, v5)

lemma jf_succ (x v5 : ℕ → ℕ) (J : ℕ) : jf x v5 (J+1) = jStep x (jf x v5 J) (J+2) := by
  simp [jf, List.range_succ, List.foldl_append]

def Uinv (x u : ℕ → ℕ) (j : ℕ) : Prop :=
  u 1 = x (j-1) ∧ u 2 = x j ∧ ∀ k, 3 ≤ k → k ≤ j → u k = Bs x (j-1) (k-1)

lemma jStep_u (x : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j : ℕ) (hj : 2 ≤ j)
    (hst : 3 ≤ j → Uinv x st.2.2 (j-1)) :
    Uinv x (jStep x st j).2.2 j ∧ (jStep x st j).1 = (jStep x st j).2.2 := by
  refine ⟨⟨by simp [jStep], by simp [jStep], ?_⟩, rfl⟩
  intro k hk3 hkj
  have hU := hst (by omega)
  have e := keyP x st.2.2 (j-1) hU.1 hU.2.1 hU.2.2 (k-1) (by omega) (by omega)
  simp only [Q] at e
  rw [show k - 1 + 1 = k by omega] at e
  simp only [jStep]
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hk3, hkj⟩, e]

lemma jf_inv (x v5 : ℕ → ℕ) : ∀ J, (∀ i, 1 ≤ i → i ≤ J+1 → (jf x v5 J).2.1 i = Bs x i i) ∧
    (1 ≤ J → Uinv x (jf x v5 J).2.2 (J+1) ∧ (jf x v5 J).1 = (jf x v5 J).2.2) := by
  intro J
  induction J with
  | zero =>
    refine ⟨?_, by omega⟩
    intro i h1 h2
    obtain rfl : i = 1 := by omega
    simp [jf, Bs]
  | succ J ih =>
    rw [jf_succ]
    have hu := jStep_u x (jf x v5 J) (J+2) (by omega)
      (fun h => by have := (ih.2 (by omega)).1; simpa using this)
    refine ⟨?_, fun _ => by simpa using hu⟩
    intro i h1 h2
    by_cases hi : i = J + 2
    · subst hi
      have e := keyP x (jStep x (jf x v5 J) (J+2)).2.2 (J+2) hu.1.1 hu.1.2.1 hu.1.2.2 (J+2)
        (by omega) le_rfl
      rw [← e]
      simp only [Q, jStep, Function.update_self]
      rfl
    · simp only [jStep, Function.update_apply, if_neg hi]
      exact ih.1 i h1 (by omega)


lemma useRec (a : ℕ → ℕ)
    (ha : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
        ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (K A : ℕ) (x : ℕ → ℕ) (hx : ∀ j, 1 ≤ j → j ≤ A + 1 → x j = a (2 ^ (j-1) * K)) :
    ∀ i, 1 ≤ i → i ≤ A + 1 → Bs x i i = a (2 ^ (i-1) * (2 * K + 1)) := by
  intro i h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, ha m K, Bs]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [show m + 1 - (m + 1) + 1 + t = t + 1 by omega, hx (t+1) (by omega) (by omega)]
  simp

def Kf (v1 : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ (v1.getD i 0 - v1.getD (i+1) 0) * (2 * Kf v1 i + 1)

def O (v1 : List ℕ) (n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) :=
  (List.range n).foldl (iStep v1) ((fun _ => 0), (fun _ => 0), (fun _ => 0))

lemma O_succ (v1 : List ℕ) (n : ℕ) : O v1 (n+1) = iStep v1 (O v1 n) n := by
  simp [O, List.range_succ, List.foldl_append]

lemma iStep_eq (v1 : List ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (i : ℕ) :
    iStep v1 st i =
      ((jf (if i = 0 then fun _ => 1 else st.2.1) st.2.2 (v1.getD i 0)).1,
       (if i + 1 < v1.length then fun j =>
          (jf (if i = 0 then fun _ => 1 else st.2.1) st.2.2 (v1.getD i 0)).2.1
            (j + v1.getD i 0 - v1.getD (i + 1) 0)
        else (if i = 0 then fun _ => 1 else st.2.1)),
       (jf (if i = 0 then fun _ => 1 else st.2.1) st.2.2 (v1.getD i 0)).2.2) := rfl

lemma sumIcc (u : ℕ → ℕ) (A : ℕ) (hA : 1 ≤ A) :
    ∑ s ∈ Icc 1 (A+1), u s = u 1 + u 2 + ∑ s ∈ Ico 3 (A+2), u s := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [add_assoc]; rfl

lemma outerStep (a : ℕ → ℕ)
    (ha : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
        ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (v1 : List ℕ) (hanti : ∀ i, i + 1 < v1.length → v1.getD (i+1) 0 ≤ v1.getD i 0)
    (hlast : 1 ≤ v1.getD (v1.length - 1) 0) (i : ℕ) (_hi : i < v1.length)
    (hx : ∀ j, 1 ≤ j → j ≤ v1.getD i 0 + 1 →
      (if i = 0 then fun _ => 1 else (O v1 i).2.1) j = a (2 ^ (j-1) * Kf v1 i)) :
    (i + 1 < v1.length → ∀ j, 1 ≤ j → j ≤ v1.getD (i+1) 0 + 1 →
        (O v1 (i+1)).2.1 j = a (2 ^ (j-1) * Kf v1 (i+1))) ∧
    (i + 1 = v1.length →
      ∑ s ∈ Icc 1 (v1.getD i 0 + 1), (O v1 (i+1)).1 s + v1.getD i 0 * (O v1 (i+1)).1 2
        = a (2 ^ (v1.getD i 0) * (2 * Kf v1 i + 1))) := by
  set x := (if i = 0 then fun _ => 1 else (O v1 i).2.1) with hxdef
  set A := v1.getD i 0 with hAdef
  have hB := useRec a ha (Kf v1 i) A x hx
  have hJ := jf_inv x (O v1 i).2.2 A
  rw [O_succ, iStep_eq]
  refine ⟨fun h j h1 h2 => ?_, fun h => ?_⟩
  · simp only [if_pos h]
    have hle := hanti i h
    rw [← hxdef, ← hAdef, hJ.1 _ (by omega) (by omega), hB _ (by omega) (by omega)]
    simp only [Kf]
    rw [← hAdef, ← mul_assoc, ← pow_add]
    congr 3
    omega
  · have hA1 : 1 ≤ A := by rw [hAdef, show i = v1.length - 1 by omega]; exact hlast
    obtain ⟨hU, heq⟩ := hJ.2 hA1
    simp only
    rw [← hxdef, ← hAdef, heq, sumIcc _ A hA1]
    have e := keyP x _ (A+1) hU.1 hU.2.1 hU.2.2 (A+1) (by omega) le_rfl
    simp only [Q] at e
    rw [show A + 1 + 1 = A + 2 by omega] at e
    rw [show (jf x (O v1 i).2.2 A).2.2 1 + (jf x (O v1 i).2.2 A).2.2 2 +
        ∑ s ∈ Ico 3 (A + 2), (jf x (O v1 i).2.2 A).2.2 s + A * (jf x (O v1 i).2.2 A).2.2 2 =
        (jf x (O v1 i).2.2 A).2.2 1 + (A + 1) * (jf x (O v1 i).2.2 A).2.2 2 +
        ∑ s ∈ Ico 3 (A + 2), (jf x (O v1 i).2.2 A).2.2 s by ring, e,
      hB (A+1) (by omega) le_rfl]
    simp

lemma outer (a : ℕ → ℕ) (h0 : a 0 = 1)
    (ha : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
        ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (v1 : List ℕ) (hanti : ∀ i, i + 1 < v1.length → v1.getD (i+1) 0 ≤ v1.getD i 0)
    (hlast : 1 ≤ v1.getD (v1.length - 1) 0) :
    ∀ i, i < v1.length → (i = 0 ∨ ∀ j, 1 ≤ j → j ≤ v1.getD i 0 + 1 →
        (O v1 i).2.1 j = a (2 ^ (j-1) * Kf v1 i)) := by
  intro i
  induction i with
  | zero => intro _; left; rfl
  | succ i ih =>
    intro hi
    right
    have hx : ∀ j, 1 ≤ j → j ≤ v1.getD i 0 + 1 →
        (if i = 0 then fun _ => 1 else (O v1 i).2.1) j = a (2 ^ (j-1) * Kf v1 i) := by
      intro j h1 h2
      rcases ih (by omega) with h | h
      · subst h; simp [Kf, h0]
      · by_cases hi0 : i = 0
        · subst hi0; simp [Kf, h0]
        · rw [if_neg hi0]; exact h j h1 h2
    exact (outerStep a ha v1 hanti hlast i (by omega) hx).1 hi


lemma decomp (A : ℕ) (hA : A ≠ 0) :
    A = 2 ^ padicValNat 2 A * (2 * (A / 2 ^ (padicValNat 2 A + 1)) + 1) := by
  set β := padicValNat 2 A
  have hd : 2 ^ β ∣ A := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (β + 1) ∣ A := pow_succ_padicValNat_not_dvd hA
  obtain ⟨o, ho⟩ := hd
  have hpos : 0 < 2 ^ β := by positivity
  have hodd : ¬ 2 ∣ o := by
    rintro ⟨c, rfl⟩; exact hnd ⟨c, by rw [ho, pow_succ]; ring⟩
  have hq : A / 2 ^ (β + 1) = o / 2 := by
    rw [ho, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hpos]
  rw [hq]
  conv_lhs => rw [ho]
  congr 1
  omega

lemma vals_zero (f : ℕ) : vals f 0 = [] := by
  cases f <;> simp [vals]

lemma Kf_append (M L : List ℕ) : ∀ i, i < M.length → Kf (M ++ L) i = Kf M i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [Kf]
    rw [ih (by omega), List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]

lemma vals_facts : ∀ f A, A ≠ 0 → A ≤ f →
    (vals f A).reverse ≠ [] ∧
    (vals f A).reverse.getD ((vals f A).reverse.length - 1) 0 = padicValNat 2 A ∧
    (∀ i, i + 1 < (vals f A).reverse.length →
      (vals f A).reverse.getD (i+1) 0 ≤ (vals f A).reverse.getD i 0) ∧
    2 ^ ((vals f A).reverse.getD ((vals f A).reverse.length - 1) 0) *
      (2 * Kf (vals f A).reverse ((vals f A).reverse.length - 1) + 1) = A := by
  intro f
  induction f with
  | zero => intro A h1 h2; omega
  | succ f ih =>
    intro A hA hAf
    set β := padicValNat 2 A with hβ
    set q := A / 2 ^ (β + 1) with hq
    have hdec : A = 2 ^ β * (2 * q + 1) := decomp A hA
    have hpos : 0 < 2 ^ β := by positivity
    have hvals : vals (f+1) A = β :: vals f (q * 2 ^ β) := by
      simp [vals, hA, hβ, hq]
    rw [hvals, List.reverse_cons]
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, vals_zero]
      simp [Kf]
      rw [hdec, hq0]; simp
    · have hA' : q * 2 ^ β ≠ 0 := by positivity
      have hlt : q * 2 ^ β < A := by
        rw [hdec]; nlinarith
      obtain ⟨hne, hlast, hanti, hval⟩ := ih (q * 2 ^ β) hA' (by omega)
      set M := (vals f (q * 2 ^ β)).reverse with hM
      have hMl : 0 < M.length := List.length_pos_iff.mpr hne
      have hv' : padicValNat 2 (q * 2 ^ β) = padicValNat 2 q + β := by
        rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow]
      have gM : ∀ i, i < M.length → (M ++ [β]).getD i 0 = M.getD i 0 :=
        fun i h => List.getD_append _ _ _ _ h
      have gL : (M ++ [β]).getD M.length 0 = β := by
        simp
      have hlen : (M ++ [β]).length - 1 = M.length := by simp
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [hlen, gL]
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases h : i + 1 < M.length
        · rw [gM _ h, gM _ (by omega)]; exact hanti i h
        · have : i + 1 = M.length := by omega
          rw [this, gL, gM _ (by omega), show i = M.length - 1 by omega, hlast, hv']
          omega
      · rw [hlen, gL]
        obtain ⟨p, hp⟩ : ∃ p, M.length = p + 1 := ⟨M.length - 1, by omega⟩
        rw [hp]
        simp only [Kf]
        rw [Kf_append M [β] p (by omega), gM p (by omega), ← hp, gL]
        have hp' : p = M.length - 1 := by omega
        rw [hp', hlast, hv']
        rw [hlast, hv'] at hval
        have hK : 2 ^ (padicValNat 2 q + β - β) * (2 * Kf M (M.length - 1) + 1) = q := by
          apply Nat.eq_of_mul_eq_mul_left hpos
          rw [← mul_assoc, ← pow_add, show β + (padicValNat 2 q + β - β) = padicValNat 2 q + β by omega,
            hval, mul_comm]
        rw [hK, hdec]

end Sol474166

open Sol474166 in
theorem OMA.solution : type_of% @OMA.S_mo_474166.main := by
  intro a h0 ha n
  have hodd : ∀ k, a (2 * k + 1) = a k := by
    intro k; have := ha 0 k; simpa using this
  have hpow : ∀ e c, a (2 ^ e * (c + 1) - 1) = a c := by
    intro e c
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : 1 ≤ 2 ^ e * (c + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 2 ^ (e+1) * (c + 1) = 2 * (2 ^ e * (c + 1)) := by ring
      rw [show 2 ^ (e+1) * (c + 1) - 1 = 2 * (2 ^ e * (c + 1) - 1) + 1 by omega, hodd, ih]
  set v := padicValNat 2 (n + 1) with hv
  set o := (n + 1) / 2 ^ v with ho
  have hdv : 2 ^ v ∣ n + 1 := pow_padicValNat_dvd
  have hno : n + 1 = 2 ^ v * o := (Nat.mul_div_cancel' hdv).symm
  have hnd : ¬ 2 ^ (v + 1) ∣ n + 1 := pow_succ_padicValNat_not_dvd (by omega)
  have hoddo : ¬ 2 ∣ o := by
    rintro ⟨c, hc⟩; exact hnd ⟨c, by rw [hno, hc, pow_succ]; ring⟩
  have ho1 : 1 ≤ o := by
    rcases Nat.eq_zero_or_pos o with h | h
    · rw [h] at hno; omega
    · exact h
  have han : a n = a (o - 1) := by
    rw [← hpow v (o - 1), show o - 1 + 1 = o by omega, ← hno]; simp
  rw [han]
  simp only [a1]
  rw [← hv, ← ho]
  by_cases hA0 : o - 1 = 0
  · rw [if_pos hA0, hA0, h0]
  · rw [if_neg hA0]
    obtain ⟨hne, hlast, hanti, hval⟩ := vals_facts (o - 1) (o - 1) hA0 le_rfl
    set v1 := (vals (o - 1) (o - 1)).reverse
    have hev : 2 ∣ o - 1 := by omega
    have hl1 : 1 ≤ v1.getD (v1.length - 1) 0 := by
      rw [hlast]; exact one_le_padicValNat_of_dvd hA0 hev
    have hlen : 0 < v1.length := List.length_pos_iff.mpr hne
    have hx : ∀ j, 1 ≤ j → j ≤ v1.getD (v1.length - 1) 0 + 1 →
        (if v1.length - 1 = 0 then fun _ => 1 else (O v1 (v1.length - 1)).2.1) j =
          a (2 ^ (j-1) * Kf v1 (v1.length - 1)) := by
      intro j h1 h2
      rcases outer a h0 ha v1 hanti hl1 (v1.length - 1) (by omega) with h | h
      · rw [if_pos h, h]; simp [Kf, h0]
      · by_cases h' : v1.length - 1 = 0
        · rw [if_pos h', h']; simp [Kf, h0]
        · rw [if_neg h']; exact h j h1 h2
    have fin := (outerStep a ha v1 hanti hl1 (v1.length - 1) (by omega) hx).2 (by omega)
    rw [show v1.length - 1 + 1 = v1.length by omega] at fin
    have hO : O v1 v1.length = (List.range v1.length).foldl (iStep v1)
        ((fun _ => 0), (fun _ => 0), (fun _ => 0)) := rfl
    rw [← hO, fin, hval]
