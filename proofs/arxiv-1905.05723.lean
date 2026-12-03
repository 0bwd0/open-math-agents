import OMAStatements.S_arxiv_1905_05723
import Mathlib

open OMA.S_arxiv_1905_05723

private def partSet (m : ℕ) (lam : ℕ → ℕ) : Finset ℕ :=
  (Finset.range m).image (fun i => lam i + (m - 1 - i))

private lemma seidelShift_isPartitionIn {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) : IsPartitionIn m k (seidelShift m k lam) := by
  rcases h with ⟨hanti, h0, hzero⟩
  unfold seidelShift
  split_ifs with hlt
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with hj hi
      · exact Nat.add_le_add_right (hanti hij) 1
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    · dsimp only
      split_ifs with hm
      · omega
      · exact Nat.zero_le _
    · intro i hi
      dsimp only
      split_ifs with hm
      · omega
      · rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact hanti (Nat.add_le_add_right hij 1)
    · exact le_trans (hanti (Nat.zero_le 1)) h0
    · intro i hi
      exact hzero (i + 1) (by omega)

private lemma seidelShift_iterate_isPartitionIn {m k : ℕ} {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) (p : ℕ) :
    IsPartitionIn m k ((seidelShift m k)^[p] lam) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact seidelShift_isPartitionIn ih

private lemma partSet_injOn {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    Set.InjOn (fun i => lam i + (m - 1 - i)) (Finset.range m : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : lam j ≤ lam i := h.1 (le_of_lt hlt)
    omega
  · have h1 : lam i ≤ lam j := h.1 (le_of_lt hgt)
    omega

private lemma partSet_subset {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    partSet m lam ⊆ Finset.range (m + k) := by
  intro y hy
  simp only [partSet, Finset.mem_image, Finset.mem_range] at hy ⊢
  rcases hy with ⟨i, hi, rfl⟩
  have hle : lam i ≤ k := le_trans (h.1 (Nat.zero_le i)) h.2.1
  omega

private lemma partSet_card {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    (partSet m lam).card = m := by
  rw [partSet, Finset.card_image_of_injOn (partSet_injOn h), Finset.card_range]

private lemma partSet_sum {m k : ℕ} {lam : ℕ → ℕ} (h : IsPartitionIn m k lam) :
    ∑ x ∈ partSet m lam, x = size m lam + ∑ i ∈ Finset.range m, (m - 1 - i) := by
  rw [partSet, Finset.sum_image (by
    intro i hi j hj heq
    exact partSet_injOn h hi hj heq)]
  rw [Finset.sum_add_distrib]
  rfl

private lemma partSet_seidelShift {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) :
    partSet m (seidelShift m k lam) = (partSet m lam).image (fun x => (x + 1) % (m + k)) := by
  rcases h with ⟨hanti, h0, hzero⟩
  unfold seidelShift
  split_ifs with hlt
  · ext y
    simp only [partSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨lam i + (m - 1 - i), ⟨i, hi, rfl⟩, ?_⟩
      have hle : lam i ≤ lam 0 := hanti (Nat.zero_le i)
      have hlt' : lam i + (m - 1 - i) + 1 < m + k := by omega
      rw [Nat.mod_eq_of_lt hlt']
      simp only [hi, ↓reduceIte]
      omega
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      have hle : lam i ≤ lam 0 := hanti (Nat.zero_le i)
      have hlt' : lam i + (m - 1 - i) + 1 < m + k := by omega
      rw [Nat.mod_eq_of_lt hlt']
      simp only [hi, ↓reduceIte]
      omega
  · have hlam0 : lam 0 = k := by omega
    ext y
    simp only [partSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j + 1 < m
      · refine ⟨lam (j + 1) + (m - 1 - (j + 1)), ⟨j + 1, hj', rfl⟩, ?_⟩
        have hle : lam (j + 1) ≤ k := le_trans (hanti (Nat.zero_le _)) h0
        have hlt' : lam (j + 1) + (m - 1 - (j + 1)) + 1 < m + k := by omega
        rw [Nat.mod_eq_of_lt hlt']
        omega
      · have hjm : j = m - 1 := by omega
        subst hjm
        refine ⟨lam 0 + (m - 1 - 0), ⟨0, hm, rfl⟩, ?_⟩
        have hlm : lam (m - 1 + 1) = 0 := hzero (m - 1 + 1) (by omega)
        rw [hlm, hlam0]
        have heq : k + (m - 1 - 0) + 1 = m + k := by omega
        rw [heq, Nat.mod_self]
        omega
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨m - 1, by omega, ?_⟩
        have hlm : lam (m - 1 + 1) = 0 := hzero (m - 1 + 1) (by omega)
        rw [hlm, hlam0]
        have heq : k + (m - 1 - 0) + 1 = m + k := by omega
        rw [heq, Nat.mod_self]
        omega
      · refine ⟨i - 1, by omega, ?_⟩
        have hi1 : i - 1 + 1 = i := by omega
        rw [hi1]
        have hle : lam i ≤ k := le_trans (hanti (Nat.zero_le _)) h0
        have hlt' : lam i + (m - 1 - i) + 1 < m + k := by omega
        rw [Nat.mod_eq_of_lt hlt']
        omega

private lemma partSet_iterate {m k : ℕ} (hm : 0 < m) {lam : ℕ → ℕ}
    (h : IsPartitionIn m k lam) (p : ℕ) :
    partSet m ((seidelShift m k)^[p] lam) =
      (partSet m lam).image (fun x => (x + p) % (m + k)) := by
  induction p with
  | zero =>
    ext y
    simp only [Function.iterate_zero, id_eq, add_zero, Finset.mem_image]
    constructor
    · intro hy
      have hlt : y < m + k := Finset.mem_range.mp (partSet_subset h hy)
      exact ⟨y, hy, Nat.mod_eq_of_lt hlt⟩
    · rintro ⟨x, hx, rfl⟩
      have hlt : x < m + k := Finset.mem_range.mp (partSet_subset h hx)
      rwa [Nat.mod_eq_of_lt hlt]
  | succ p ih =>
    rw [Function.iterate_succ_apply',
        partSet_seidelShift hm (seidelShift_iterate_isPartitionIn h p), ih, Finset.image_image]
    apply Finset.image_congr
    intro x _
    dsimp only [Function.comp_apply]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma two_mul_sum_range (N : ℕ) :
    2 * ∑ r ∈ Finset.range N, r = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      have : k + 1 + 1 - 1 = k + 1 := by omega
      have : k + 1 - 1 = k := by omega
      nlinarith

private lemma mod_add_cancel {n x a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : (x + a) % n = (x + b) % n) : a = b := by
  have hsub : ∀ u v : ℕ, u < n → v < n → (x + u) % n = (x + v) % n → u ≤ v → u = v := by
    intro u v hu hv huv hle
    have hdiv : n ∣ (x + v) - (x + u) :=
      (Nat.modEq_iff_dvd' (by omega : x + u ≤ x + v)).mp huv
    have hdiff : (x + v) - (x + u) = v - u := by omega
    rw [hdiff] at hdiv
    rcases hdiv with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      exfalso
      have hge : n ≤ v - u := by
        rw [hq]
        exact Nat.le_mul_of_pos_right n (Nat.succ_pos q')
      omega
  rcases le_total a b with hle | hle
  · exact hsub a b ha hb hab hle
  · exact (hsub b a hb ha hab.symm hle).symm

private lemma sum_shift_mod (n x : ℕ) (hn : 0 < n) :
    ∑ p ∈ Finset.range n, (x + p) % n = ∑ r ∈ Finset.range n, r := by
  refine Finset.sum_bij (fun p _ => (x + p) % n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_range] at hp₁ hp₂
    exact mod_add_cancel hp₁ hp₂ heq
  · intro r hr
    simp only [Finset.mem_range] at hr
    let p := (n - x % n + r) % n
    refine ⟨p, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    have hxlt : x % n < n := Nat.mod_lt _ hn
    dsimp only [p]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : x + (n - x % n + r) = n * (x / n + 1) + r := by
      have hdm := Nat.div_add_mod x n
      rw [mul_add, mul_one]
      omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma sum_sizes_eq (m k : ℕ) (lam : ℕ → ℕ) (h : IsPartitionIn m k lam) :
    2 * ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) = k * m * (m + k) := by
  by_cases hm : m = 0
  · subst hm
    simp [size]
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ p, size m ((seidelShift m 0)^[p] lam) = 0 := by
      intro p
      have hp := seidelShift_iterate_isPartitionIn h p
      unfold size
      apply Finset.sum_eq_zero
      intro i _
      have := le_trans (hp.1 (Nat.zero_le i)) hp.2.1
      omega
    simp [h0]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hn : 0 < m + k := by omega
  have hsum_all :
      ∑ p ∈ Finset.range (m + k), (size m ((seidelShift m k)^[p] lam) +
        ∑ i ∈ Finset.range m, (m - 1 - i)) =
      m * ∑ r ∈ Finset.range (m + k), r := by
    calc
      ∑ p ∈ Finset.range (m + k), (size m ((seidelShift m k)^[p] lam) +
          ∑ i ∈ Finset.range m, (m - 1 - i))
          = ∑ p ∈ Finset.range (m + k), ∑ x ∈ partSet m ((seidelShift m k)^[p] lam), x := by
            apply Finset.sum_congr rfl
            intro p _
            exact (partSet_sum (seidelShift_iterate_isPartitionIn h p)).symm
      _ = ∑ p ∈ Finset.range (m + k), ∑ x ∈ partSet m lam, (x + p) % (m + k) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [partSet_iterate hmpos h p, Finset.sum_image]
            intro x₁ hx₁ x₂ hx₂ heq
            have h1 : x₁ < m + k := Finset.mem_range.mp (partSet_subset h hx₁)
            have h2 : x₂ < m + k := Finset.mem_range.mp (partSet_subset h hx₂)
            have heq' : (p + x₁) % (m + k) = (p + x₂) % (m + k) := by
              simpa [add_comm] using heq
            exact mod_add_cancel h1 h2 heq'
      _ = ∑ x ∈ partSet m lam, ∑ p ∈ Finset.range (m + k), (x + p) % (m + k) :=
            Finset.sum_comm
      _ = ∑ _x ∈ partSet m lam, ∑ r ∈ Finset.range (m + k), r := by
            apply Finset.sum_congr rfl
            intro x _
            exact sum_shift_mod (m + k) x hn
      _ = m * ∑ r ∈ Finset.range (m + k), r := by
            rw [Finset.sum_const, partSet_card h, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_all
  have href : ∑ i ∈ Finset.range m, (m - 1 - i) = ∑ r ∈ Finset.range m, r := by
    simpa using Finset.sum_range_reflect (fun r => r) m
  rw [href] at hsum_all
  have hm1 := two_mul_sum_range m
  have hmk := two_mul_sum_range (m + k)
  have hsub1 : m + k - 1 = (m - 1) + k := by omega
  rw [hsub1] at hmk
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_05723.main := by
  intro m k
  constructor
  · intro lam hlam
    have hnat := sum_sizes_eq m k lam hlam
    have hq : (2 : ℚ) * ((∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) : ℕ) : ℚ) =
        (k : ℚ) * (m : ℚ) * ((m : ℚ) + (k : ℚ)) := by
      exact_mod_cast hnat
    linarith
  · intro lam mu hlam hmu hlt
    by_contra hall
    push Not at hall
    have hsum_lam := sum_sizes_eq m k lam hlam
    have hsum_mu := sum_sizes_eq m k mu hmu
    have heq : ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu) =
        ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) := by omega
    have hpos : 0 < m + k := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp [size] at hlt
    have hstrict : ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] mu) <
        ∑ p ∈ Finset.range (m + k), size m ((seidelShift m k)^[p] lam) := by
      apply Finset.sum_lt_sum
      · intro p _
        exact hall p
      · exact ⟨0, Finset.mem_range.mpr hpos, by simpa using hlt⟩
    omega
