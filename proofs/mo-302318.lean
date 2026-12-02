import OMAStatements.S_mo_302318
import Mathlib

namespace OMA.P302318
open Classical Finset Polynomial OMA.S_mo_302318

def sg (b : Bool) : ℤ := if b then -1 else 1

def chi {n : ℕ} (s : Slot n → Bool) (m : Row n) : ℤ := ∏ u ∈ S_mo_302318.support m, sg (s u)

lemma chi_pm {n : ℕ} (s : Slot n → Bool) (m : Row n) : chi s m = 1 ∨ chi s m = -1 := by
  unfold chi
  induction (S_mo_302318.support m) using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    have ha' : sg (s a) = 1 ∨ sg (s a) = -1 := by unfold sg; split_ifs <;> simp
    rcases ih with h | h <;> rcases ha' with h' | h' <;> rw [h, h'] <;> simp

noncomputable def negc {n : ℕ} (s : Slot n → Bool) : ℕ :=
  ((partitions n).filter fun m => chi s m = -1).card

lemma sum_chi {n : ℕ} (s : Slot n → Bool) :
    ∑ m ∈ partitions n, chi s m = ((partitions n).card : ℤ) - 2 * (negc s : ℤ) := by
  have h : ∀ m ∈ partitions n, chi s m = if chi s m = -1 then -1 else 1 := by
    intro m _
    rcases chi_pm s m with h | h <;> simp [h]
  rw [sum_congr rfl h, sum_ite, sum_const, sum_const, negc,
    ← card_filter_add_card_filter_not (fun m => chi s m = -1) (s := partitions n)]
  push_cast
  ring

noncomputable def Q (n : ℕ) : ℤ[X] := ∑ s : Slot n → Bool, X ^ negc s

lemma key_pt {n : ℕ} (s : Slot n → Bool) :
    (2 : ℤ[X]) ^ (partitions n).card * X ^ negc s =
      ∑ t ∈ (partitions n).powerset, C (∏ m ∈ t, chi s m) *
        ((1 + X) ^ ((partitions n).card - t.card) * (1 - X) ^ t.card) := by
  have h1 : ∀ m ∈ partitions n, (2 : ℤ[X]) * (if chi s m = -1 then X else 1) =
      C (chi s m) * (1 - X) + (1 + X) := by
    intro m _
    rcases chi_pm s m with h | h <;> simp [h] <;> ring
  have h2 : (2 : ℤ[X]) ^ (partitions n).card * X ^ negc s =
      ∏ m ∈ partitions n, (C (chi s m) * (1 - X) + (1 + X)) := by
    rw [← prod_congr rfl h1, prod_mul_distrib, prod_const, prod_ite, prod_const_one, mul_one,
      prod_const, negc]
  rw [h2, prod_add]
  apply sum_congr rfl
  intro t ht
  rw [mem_powerset] at ht
  rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset ht, ← map_prod]
  ring

lemma chi_prod {n : ℕ} (s : Slot n → Bool) (t : Finset (Row n)) :
    ∏ m ∈ t, chi s m = ∏ u : Slot n, sg (s u) ^ (t.filter fun m => u ∈ S_mo_302318.support m).card := by
  unfold chi
  have : ∀ m ∈ t, ∏ u ∈ S_mo_302318.support m, sg (s u) = ∏ u : Slot n, if u ∈ S_mo_302318.support m then sg (s u) else 1 := by
    intro m _
    rw [prod_ite_mem, univ_inter]
  rw [prod_congr rfl this, prod_comm]
  apply prod_congr rfl
  intro u _
  rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma sum_chi_prod {n : ℕ} (t : Finset (Row n)) :
    ∑ s : Slot n → Bool, ∏ m ∈ t, chi s m =
      if balanced t then 2 ^ Fintype.card (Slot n) else 0 := by
  simp_rw [chi_prod]
  rw [← Fintype.prod_sum (fun u b => sg b ^ (t.filter fun m => u ∈ S_mo_302318.support m).card)]
  have : ∀ u : Slot n, ∑ b : Bool, sg b ^ (t.filter fun m => u ∈ S_mo_302318.support m).card =
      if Even (t.filter fun m => u ∈ S_mo_302318.support m).card then 2 else 0 := by
    intro u
    simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false, one_pow]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [Nat.not_even_iff_odd] at h; rw [h.neg_one_pow]; norm_num
  rw [Fintype.prod_congr _ _ this, Fintype.prod_ite_zero]
  unfold balanced
  split_ifs <;> simp

lemma key {n : ℕ} : C ((2 : ℤ) ^ (partitions n).card) * Q n =
    C ((2 : ℤ) ^ Fintype.card (Slot n)) * enumerator n := by
  unfold Q enumerator
  rw [mul_sum]
  simp only [map_pow, map_ofNat]
  simp_rw [key_pt]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← sum_mul, ← map_sum, sum_chi_prod]
  split_ifs <;> simp

lemma natDeg_eq (n : ℕ) : (enumerator n).natDegree = (Q n).natDegree := by
  have h := congrArg natDegree (key (n := n))
  rw [natDegree_C_mul (by positivity), natDegree_C_mul (by positivity)] at h
  exact h.symm

lemma Q_natDeg (n : ℕ) : (Q n).natDegree = univ.sup (fun s : Slot n → Bool => negc s) := by
  apply le_antisymm
  · unfold Q
    apply natDegree_sum_le_of_forall_le
    intro s _
    rw [natDegree_X_pow]
    exact le_sup (f := fun s : Slot n → Bool => negc s) (mem_univ s)
  · obtain ⟨s0, -, hs0⟩ := exists_mem_eq_sup (univ : Finset (Slot n → Bool)) univ_nonempty
      (fun s => negc s)
    apply le_natDegree_of_ne_zero
    unfold Q
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [sum_boole]
    have : s0 ∈ univ.filter (fun s : Slot n → Bool => univ.sup (fun s : Slot n → Bool => negc s) = negc s) := by
      simp [hs0]
    have := card_pos.mpr ⟨s0, this⟩
    exact_mod_cast this.ne'


lemma chi_eq {n : ℕ} (s : Slot n → Bool) (m : Row n) :
    chi s m = ∏ i : Fin n, if m i = 0 then 1 else sg (s (i, m i)) := by
  unfold chi S_mo_302318.support
  rw [prod_image (by intro a _ b _ h; exact (Prod.mk.inj h).1), prod_filter]
  apply prod_congr rfl
  intro i _
  split_ifs <;> simp_all

def se {n : ℕ} (e : ℕ → ℕ → Bool) : Slot n → Bool := fun u => e (u.1.val + 1) u.2.val

def mm {n : ℕ} (m : Row n) : ℕ → ℕ := fun i => if h : i < n then (m ⟨i, h⟩).val else 0

noncomputable def L {n : ℕ} (N : ℕ) (m : Row n) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (i.val + 1) * mm m i)

lemma L_apply {n N : ℕ} (m : Row n) (i : Fin N) : L N m i = (i.val + 1) * mm m i := by
  simp [L]

lemma sum_fin_le {N n : ℕ} (h : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i, n ≤ i → f i = 0) :
    ∑ i : Fin N, f i = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f, ← sum_range_add_sum_Ico _ h,
    sum_eq_zero (fun i hi => hf i (mem_Ico.1 hi).1), add_zero]

lemma prod_fin_le {N n : ℕ} (h : n ≤ N) (f : ℕ → ℤ) (hf : ∀ i, n ≤ i → f i = 1) :
    ∏ i : Fin N, f i = ∏ i : Fin n, f i := by
  rw [Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f, ← prod_range_mul_prod_Ico _ h,
    prod_eq_one (fun i hi => hf i (mem_Ico.1 hi).1), mul_one]

lemma mm_fin {n : ℕ} (m : Row n) (i : Fin n) : mm m i = (m i).val := by
  simp [mm]

lemma mm_ge {n : ℕ} (m : Row n) (i : ℕ) (h : n ≤ i) : mm m i = 0 := by
  simp [mm, Nat.not_lt.2 h]

lemma sum_L {n N : ℕ} (h : n ≤ N) (m : Row n) :
    ∑ i : Fin N, L N m i = ∑ i : Fin n, (i.val + 1) * (m i).val := by
  simp_rw [L_apply]
  rw [sum_fin_le h (fun i => (i + 1) * mm m i) (fun i hi => by simp [mm_ge m i hi])]
  simp [mm_fin]

lemma coeff_sf (e : ℕ → ℕ → Bool) (k d : ℕ) :
    PowerSeries.coeff d (signedFactor e k) =
      if d = 0 then 1 else if k ∣ d then sg (e k (d / k)) else 0 := by
  simp [signedFactor, PowerSeries.coeff_mk, sg]

lemma coeffA {n N : ℕ} (h : n ≤ N) (e : ℕ → ℕ → Bool) :
    coefficient N n e = ∑ m ∈ partitions n, chi (se e) m := by
  unfold coefficient
  rw [PowerSeries.coeff_prod]
  symm
  apply sum_bij_ne_zero (fun m _ _ => L N m)
  · intro m hm _
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    rw [sum_L h]
    simpa [partitions] using hm
  · intro m _ _ m' _ _ hL
    funext i
    have := DFunLike.congr_fun hL ⟨i.val, lt_of_lt_of_le i.2 h⟩
    rw [L_apply, L_apply] at this
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) this
    simp only [mm_fin] at this
    exact Fin.ext this
  · intro l hl hF
    rw [mem_finsuppAntidiag] at hl
    have hdvd : ∀ i : Fin N, (i.val + 1) ∣ l i := by
      intro i
      have := (prod_ne_zero_iff.1 hF) i (mem_univ _)
      rw [coeff_sf] at this
      split_ifs at this with h1 h2
      · rw [h1]; exact dvd_zero _
      · exact h2
      · exact absurd rfl this
    have hle : ∀ i : Fin N, l i ≤ n := by
      intro i
      rw [← hl.1]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    let m : Row n := fun i => ⟨l ⟨i.val, lt_of_lt_of_le i.2 h⟩ / (i.val + 1),
      Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (hle _))⟩
    have hLm : L N m = l := by
      ext i
      rw [L_apply]
      by_cases hi : i.val < n
      · have : mm m i = l i / (i.val + 1) := by simp [mm, hi, m]
        rw [this, Nat.mul_div_cancel' (hdvd i)]
      · rw [mm_ge m _ (Nat.not_lt.1 hi), mul_zero]
        exact (Nat.eq_zero_of_dvd_of_lt (hdvd i)
          (Nat.lt_succ_of_le ((hle i).trans (Nat.not_lt.1 hi)))).symm
    refine ⟨m, ?_, ?_, hLm⟩
    · have := hl.1
      rw [← hLm, sum_L h] at this
      simpa [partitions] using this
    · rcases chi_pm (se e) m with h' | h' <;> rw [h'] <;> norm_num
  · intro m _ _
    rw [chi_eq]
    simp_rw [L_apply]
    rw [prod_fin_le h (fun i => PowerSeries.coeff ((i + 1) * mm m i) (signedFactor e (i + 1)))
      (fun i hi => by simp [mm_ge m i hi, coeff_sf])]
    apply prod_congr rfl
    intro i _
    rw [coeff_sf, mm_fin]
    by_cases hm : m i = 0
    · simp [hm]
    · have hv : (m i).val ≠ 0 := fun h0 => hm (Fin.ext h0)
      rw [if_neg hm, if_neg (Nat.mul_ne_zero (Nat.succ_ne_zero _) hv), if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rfl


lemma se_surj {n : ℕ} (s : Slot n → Bool) : ∃ e : ℕ → ℕ → Bool, se e = s := by
  refine ⟨fun k j => if hh : k - 1 < n ∧ j < n + 1 then s (⟨k - 1, hh.1⟩, ⟨j, hh.2⟩) else false, ?_⟩
  funext u
  have := u.2.2
  simp [se, u.1.2]
  intro; omega

lemma negc_le {n : ℕ} (s : Slot n → Bool) : negc s ≤ (partitions n).card := card_filter_le _ _

lemma odd_all {n : ℕ} (hn : Odd n) :
    negc (fun u : Slot n => decide (Odd ((u.1.val + 1) * u.2.val))) = (partitions n).card := by
  unfold negc
  congr 1
  apply filter_true_of_mem
  intro m hm
  rw [chi_eq]
  have : ∀ i : Fin n, (if m i = 0 then 1 else
      sg (decide (Odd ((((i, m i) : Slot n).1.val + 1) * ((i, m i) : Slot n).2.val)))) =
      (-1 : ℤ) ^ ((i.val + 1) * (m i).val) := by
    intro i
    by_cases h0 : m i = 0
    · simp [h0]
    · rw [if_neg h0]
      simp only [sg]
      by_cases ho : Odd ((i.val + 1) * (m i).val)
      · simp [ho, ho.neg_one_pow]
      · rw [Nat.not_odd_iff_even] at ho
        simp [ho.neg_one_pow, Nat.not_odd_iff_even.2 ho]
  rw [prod_congr rfl (fun i _ => this i), prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin n, (i.val + 1) * (m i).val = n := by simpa [partitions] using hm
  rw [hs, hn.neg_one_pow]

end OMA.P302318

open OMA.P302318 in
theorem OMA.solution : type_of% @OMA.S_mo_302318.main := by
  intro n
  have hD : (OMA.S_mo_302318.enumerator n).natDegree =
      Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) := by
    rw [natDeg_eq, Q_natDeg]
  have hmin : OMA.S_mo_302318.minimumFormula n = ((OMA.S_mo_302318.partitions n).card : ℤ) -
      2 * (Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) : ℕ) := by
    rw [OMA.S_mo_302318.minimumFormula, hD]
  refine ⟨fun N hN => ⟨?_, ?_⟩, fun hn => ?_⟩
  · obtain ⟨s0, -, hs0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (OMA.S_mo_302318.Slot n → Bool))
      Finset.univ_nonempty (fun s => negc s)
    obtain ⟨e, he⟩ := se_surj s0
    refine ⟨e, ?_⟩
    rw [coeffA hN, he, sum_chi, hmin, hs0]
  · rintro z ⟨e, rfl⟩
    rw [coeffA hN, sum_chi, hmin]
    have : negc (se e) ≤ Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) :=
      Finset.le_sup (f := fun s : OMA.S_mo_302318.Slot n → Bool => negc s) (Finset.mem_univ (se e))
    have : (negc (se (n := n) e) : ℤ) ≤ (Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) : ℕ) := by
      exact_mod_cast this
    linarith
  · rw [hmin]
    have h1 : negc (fun u : OMA.S_mo_302318.Slot n => decide (Odd ((u.1.val + 1) * u.2.val))) ≤
        Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) :=
      Finset.le_sup (f := fun s : OMA.S_mo_302318.Slot n → Bool => negc s) (Finset.mem_univ _)
    rw [odd_all hn] at h1
    have h2 : Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) ≤
        (OMA.S_mo_302318.partitions n).card := Finset.sup_le (fun s _ => negc_le s)
    have : Finset.univ.sup (fun s : OMA.S_mo_302318.Slot n → Bool => negc s) =
        (OMA.S_mo_302318.partitions n).card := le_antisymm h2 h1
    rw [this]
    ring

