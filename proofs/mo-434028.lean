import OMAStatements.S_mo_434028

open Finset

namespace OMA.X_mo_434028

def base : GaussianInt := ⟨-1, 1⟩
def value (s : Finset ℕ) : GaussianInt := ∑ i ∈ s, base ^ i
def shift : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
noncomputable def tail (s : Finset ℕ) : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn

lemma mem_tail (s : Finset ℕ) (i : ℕ) : i ∈ tail s ↔ i + 1 ∈ s :=
  Finset.mem_preimage

lemma value_shift (s : Finset ℕ) : value (s.map shift) = base * value s := by
  rw [value, sum_map, value, mul_sum]
  exact sum_congr rfl fun i _ => pow_succ' base i

lemma zero_not_mem_shift (s : Finset ℕ) : 0 ∉ s.map shift := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_map.1 h
  change i + 1 = 0 at hi
  omega

lemma erase_eq_map_tail (s : Finset ℕ) : s.erase 0 = (tail s).map shift := by
  ext i
  cases i with
  | zero => exact iff_of_false (by simp) (zero_not_mem_shift _)
  | succ i =>
    change _ ↔ i.succ ∈ (tail s).map shift
    rw [mem_erase]
    change i + 1 ≠ 0 ∧ i + 1 ∈ s ↔ shift i ∈ (tail s).map shift
    rw [mem_map' shift]
    simp [mem_tail]

lemma value_tail (s : Finset ℕ) :
    value s = (if 0 ∈ s then (1 : GaussianInt) else 0) + base * value (tail s) := by
  rw [← value_shift, ← erase_eq_map_tail]
  by_cases h : 0 ∈ s
  · rw [if_pos h]
    calc
      value s = value (insert 0 (s.erase 0)) := congrArg value (insert_erase h).symm
      _ = 1 + value (s.erase 0) := by rw [value, sum_insert (notMem_erase _ _), pow_zero]; rfl
  · simp [h]

def parity (z : GaussianInt) : ℤ := (z.re + z.im) % 2

lemma parity_add_base (q : GaussianInt) :
    parity (0 + base * q) = 0 ∧ parity (1 + base * q) = 1 := by
  simp only [parity, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
  change ((0 + (-1 * q.re + (-1) * 1 * q.im)) + (0 + (-1 * q.im + 1 * q.re))) % 2 = 0 ∧
    ((1 + (-1 * q.re + (-1) * 1 * q.im)) + (0 + (-1 * q.im + 1 * q.re))) % 2 = 1
  omega

lemma parity_value (s : Finset ℕ) : parity (value s) = if 0 ∈ s then 1 else 0 := by
  rw [value_tail]
  split
  · exact (parity_add_base _).2
  · exact (parity_add_base _).1

lemma value_injective : Function.Injective value := by
  have step (N : ℕ) : ∀ s t : Finset ℕ, (∀ i ∈ s, i < N) → (∀ i ∈ t, i < N) →
      value s = value t → s = t := by
    induction N with
    | zero =>
      intro s t hs ht _
      have hs' : s = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by have := hs i hi; omega
      have ht' : t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by have := ht i hi; omega
      exact hs'.trans ht'.symm
    | succ N ih =>
      intro s t hs ht h
      have hpar := congrArg parity h
      rw [parity_value, parity_value] at hpar
      have hbit : 0 ∈ s ↔ 0 ∈ t := by
        by_cases h₁ : 0 ∈ s <;> by_cases h₂ : 0 ∈ t <;> simp_all
      have hval : value (tail s) = value (tail t) := by
        rw [value_tail s, value_tail t, if_congr hbit rfl rfl] at h
        exact mul_left_cancel₀ (by decide : base ≠ 0) (add_left_cancel h)
      have ht' := ih (tail s) (tail t)
        (fun i hi => Nat.lt_of_succ_lt_succ (hs _ ((mem_tail _ _).1 hi)))
        (fun i hi => Nat.lt_of_succ_lt_succ (ht _ ((mem_tail _ _).1 hi))) hval
      ext i
      cases i with
      | zero => exact hbit
      | succ i => rw [← (mem_tail s i), ← (mem_tail t i), ht']
  intro s t h
  apply step (max (s.sup id) (t.sup id) + 1) s t _ _ h
  · exact fun i hi => Nat.lt_succ_of_le ((le_sup (f := id) hi).trans (le_max_left _ _))
  · exact fun i hi => Nat.lt_succ_of_le ((le_sup (f := id) hi).trans (le_max_right _ _))

def normSq (z : GaussianInt) : ℕ := (z.re ^ 2 + z.im ^ 2).toNat

lemma norm_coe (z : GaussianInt) : (normSq z : ℤ) = z.norm := by
  rw [normSq, Int.toNat_of_nonneg (by positivity), Zsqrtd.norm_def]
  ring

def quotient (z : GaussianInt) : GaussianInt :=
  ⟨(z.im - z.re + parity z) / 2, (parity z - z.re - z.im) / 2⟩

def bit (z : GaussianInt) : GaussianInt := ⟨parity z, 0⟩

lemma division (z : GaussianInt) : z = bit z + base * quotient z := by
  ext <;> simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
  · change z.re = parity z + ((-1) * ((z.im - z.re + parity z) / 2) +
      (-1) * 1 * ((parity z - z.re - z.im) / 2))
    unfold parity
    omega
  · change z.im = 0 + ((-1) * ((parity z - z.re - z.im) / 2) +
      1 * ((z.im - z.re + parity z) / 2))
    unfold parity
    omega

lemma quotient_small (z : GaussianInt) (hz : 8 < normSq z) : normSq (quotient z) < normSq z := by
  have hnorm : (8 : ℤ) < z.re ^ 2 + z.im ^ 2 := by
    have hh : (8 : ℤ) < (normSq z : ℤ) := by exact_mod_cast hz
    rw [norm_coe, Zsqrtd.norm_def] at hh
    nlinarith
  have hq : 2 * (normSq (quotient z) : ℤ) = (z.re - parity z) ^ 2 + z.im ^ 2 := by
    have hd : base * quotient z = z - bit z := by
      calc
        base * quotient z = (bit z + base * quotient z) - bit z := by abel
        _ = z - bit z := congrArg (fun q => q - bit z) (division z).symm
    have he := congrArg Zsqrtd.norm hd
    rw [Zsqrtd.norm_mul, show base.norm = 2 by decide, ← norm_coe (quotient z)] at he
    rw [he, Zsqrtd.norm_def]
    change (z.re - parity z) * (z.re - parity z) - (-1) * (z.im - 0) * (z.im - 0) = _
    ring
  have hbit : parity z = 0 ∨ parity z = 1 := by unfold parity; omega
  have hlt : (z.re - parity z) ^ 2 + z.im ^ 2 < 2 * (z.re ^ 2 + z.im ^ 2) := by
    rcases hbit with hb | hb
    · rw [hb, sub_zero]
      linarith
    · rw [hb]
      by_cases hr : -3 ≤ z.re
      · nlinarith
      · have hp : 0 ≤ (-3 - z.re) * (-1 - z.re) :=
          mul_nonneg (by omega) (by omega)
        nlinarith [sq_nonneg z.im]
  have hn : (normSq z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_coe, Zsqrtd.norm_def]
    ring
  exact_mod_cast (show (normSq (quotient z) : ℤ) < (normSq z : ℤ) by linarith)

lemma small_exists (z : GaussianInt) (hz : normSq z ≤ 8) : ∃ s : Finset ℕ, value s = z := by
  obtain ⟨a, b⟩ := z
  have h : a ^ 2 + b ^ 2 ≤ 8 := by
    have hh : (normSq (⟨a, b⟩ : GaussianInt) : ℤ) ≤ 8 := by exact_mod_cast hz
    rw [norm_coe, Zsqrtd.norm_def] at hh
    nlinarith
  have ha : -2 ≤ a ∧ a ≤ 2 := by
    constructor <;> by_contra! he
    · have := mul_nonneg (show 0 ≤ -3 - a by omega) (show 0 ≤ -3 - a by omega)
      nlinarith [sq_nonneg b]
    · have := mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a - 3 by omega)
      nlinarith [sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor <;> by_contra! he
    · have := mul_nonneg (show 0 ≤ -3 - b by omega) (show 0 ≤ -3 - b by omega)
      nlinarith [sq_nonneg a]
    · have := mul_nonneg (show 0 ≤ b - 3 by omega) (show 0 ≤ b - 3 by omega)
      nlinarith [sq_nonneg a]
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  interval_cases a <;> interval_cases b
  · exact ⟨{3, 5, 6, 7}, by decide +kernel⟩
  · exact ⟨{0, 1, 3, 5, 6, 7}, by decide +kernel⟩
  · exact ⟨{2, 3, 4}, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 3, 4}, by decide +kernel⟩
  · exact ⟨{3, 4}, by decide +kernel⟩
  · exact ⟨{0, 3, 5, 6, 7}, by decide +kernel⟩
  · exact ⟨{1, 2}, by decide +kernel⟩
  · exact ⟨{0, 2, 3, 4}, by decide +kernel⟩
  · exact ⟨{1}, by decide +kernel⟩
  · exact ⟨{0, 3, 4}, by decide +kernel⟩
  · exact ⟨{2}, by decide +kernel⟩
  · exact ⟨{0, 1, 2}, by decide +kernel⟩
  · exact ⟨∅, by decide +kernel⟩
  · exact ⟨{0, 1}, by decide +kernel⟩
  · exact ⟨{2, 4, 5, 6}, by decide +kernel⟩
  · exact ⟨{0, 2}, by decide +kernel⟩
  · exact ⟨{1, 3, 4, 5}, by decide +kernel⟩
  · exact ⟨{0}, by decide +kernel⟩
  · exact ⟨{1, 2, 3}, by decide +kernel⟩
  · exact ⟨{0, 2, 4, 5, 6}, by decide +kernel⟩
  · exact ⟨{3, 4, 5}, by decide +kernel⟩
  · exact ⟨{0, 1, 3, 4, 5}, by decide +kernel⟩
  · exact ⟨{2, 3}, by decide +kernel⟩
  · exact ⟨{0, 1, 2, 3}, by decide +kernel⟩
  · exact ⟨{3}, by decide +kernel⟩

lemma value_surjective : Function.Surjective value := by
  have step (N : ℕ) : ∀ z : GaussianInt, normSq z = N → ∃ s, value s = z := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro z hz
      by_cases hsmall : normSq z ≤ 8
      · exact small_exists z hsmall
      · have hlt : normSq (quotient z) < N :=
          hz ▸ quotient_small z (by omega)
        obtain ⟨s, hs⟩ := ih _ hlt (quotient z) rfl
        have he : z = bit z + base * value s := by rw [hs]; exact division z
        by_cases hb : parity z = 0
        · have hb' : bit z = 0 := by ext <;> simp [bit, hb]
          exact ⟨s.map shift, by rw [value_shift, he, hb', zero_add]⟩
        · have hb' : bit z = 1 := by
            have hp : parity z = 1 := by unfold parity at *; omega
            ext <;> simp [bit, hp]
          refine ⟨insert 0 (s.map shift), ?_⟩
          rw [value, sum_insert (zero_not_mem_shift _), pow_zero]
          change 1 + value (s.map shift) = z
          rw [value_shift, he, hb']
  exact fun z => step (normSq z) z rfl

end OMA.X_mo_434028

open OMA.X_mo_434028

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_434028.main := by
  intro z
  obtain ⟨s, hs⟩ := value_surjective z
  exact ⟨s, hs, fun t ht => value_injective (ht.trans hs.symm)⟩
