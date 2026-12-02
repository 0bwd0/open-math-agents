import OMAStatements.S_mo_362791
import Mathlib

namespace W296C
open OMA.S_mo_362791

def cb (n s : ℕ) : ℕ := ((Finset.range s).filter (inBand n s)).card

lemma inBand_iff {n s a : ℕ} (h : a < s) :
    inBand n s a ↔ (n*s < (n+1)*a ∧ (n+2)*a ≤ (n+1)*s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : a + t + 1 - a = t + 1 := by omega
  unfold inBand
  rw [e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

lemma cb_eq (n s : ℕ) : cb n s = (n+1)*s/(n+2) - n*s/(n+1) := by
  unfold cb
  rw [← Nat.card_Ioc]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, hb⟩
    rw [inBand_iff h] at hb
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith), (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)⟩
  · rintro ⟨h1, h2⟩
    have h1' := (Nat.div_lt_iff_lt_mul (by omega)).1 h1
    have h2' := (Nat.le_div_iff_mul_le (by omega)).1 h2
    have has : a < s := by nlinarith
    exact ⟨has, (inBand_iff has).2 ⟨by nlinarith, by nlinarith⟩⟩

lemma ndiv_bounds (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y - 1 < ((x/y : ℕ):ℝ) ∧ ((x/y : ℕ):ℝ) ≤ (x:ℝ)/y := by
  have h1 : y * (x / y) ≤ x := Nat.mul_div_le x y
  have h2 : x < y * (x / y + 1) := by
    have := Nat.lt_mul_div_succ x hy
    linarith
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have h1' : (y:ℝ) * ((x/y : ℕ):ℝ) ≤ x := by exact_mod_cast h1
  have h2' : (x:ℝ) < y * (((x/y : ℕ):ℝ) + 1) := by exact_mod_cast h2
  constructor
  · rw [div_sub_one hy'.ne', div_lt_iff₀ hy']; nlinarith
  · rw [le_div_iff₀ hy']; nlinarith

lemma cb_approx (n s : ℕ) : |(cb n s : ℝ) - s / ((n+1)*(n+2))| ≤ 1 := by
  rw [cb_eq]
  have hle : n*s/(n+1) ≤ (n+1)*s/(n+2) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    have := Nat.div_mul_le_self (n*s) (n+1)
    have h3 : n*s/(n+1) ≤ s := by
      apply Nat.div_le_of_le_mul; nlinarith
    nlinarith
  rw [Nat.cast_sub hle]
  obtain ⟨a1, a2⟩ := ndiv_bounds ((n+1)*s) (n+2) (by omega)
  obtain ⟨b1, b2⟩ := ndiv_bounds (n*s) (n+1) (by omega)
  push_cast at a1 a2 b1 b2
  have key : ((n:ℝ)+1)*s/((n:ℝ)+2) - (n:ℝ)*s/((n:ℝ)+1) = s/(((n:ℝ)+1)*((n:ℝ)+2)) := by
    field_simp; ring
  rw [abs_le]; constructor <;> linarith

lemma inBand_mul {n g s a : ℕ} (hg : 0 < g) : inBand n (g*s) (g*a) ↔ inBand n s a := by
  unfold inBand
  rw [← Nat.mul_sub, show n*(g*(s-a)) = g*(n*(s-a)) by ring,
    show (n+1)*(g*(s-a)) = g*((n+1)*(s-a)) by ring,
    mul_lt_mul_iff_of_pos_left hg, mul_le_mul_iff_of_pos_left hg]

lemma fiber_card (n g t : ℕ) (hg : 0 < g) :
    (((Finset.range (g*t)).filter (inBand n (g*t))).filter (fun a => (g*t).gcd a = g)).card
      = rowCount n t := by
  unfold rowCount numerators
  symm
  apply Finset.card_nbij' (fun a => g*a) (fun a => a/g)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    refine ⟨⟨by nlinarith, (inBand_mul hg).2 h3⟩, ?_⟩
    rw [Nat.gcd_mul_left, h2.gcd_eq_one, mul_one]
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    have hd : g ∣ a := by rw [← h3]; exact Nat.gcd_dvd_right _ _
    obtain ⟨b, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hg]
    rw [Nat.gcd_mul_left] at h3
    refine ⟨⟨by nlinarith, ?_⟩, (inBand_mul hg).1 h2⟩
    have : t.gcd b = 1 := by
      have h4 : g * t.gcd b = g * 1 := by rw [mul_one]; exact h3
      exact Nat.eq_of_mul_eq_mul_left hg h4
    exact this
  · intro a ha
    exact Nat.mul_div_cancel_left _ hg
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    have hd : g ∣ a := by rw [← ha.2]; exact Nat.gcd_dvd_right _ _
    exact Nat.mul_div_cancel' hd

lemma cb_divisors (n s : ℕ) : cb n s = ∑ g ∈ s.divisors, rowCount n (s/g) := by
  unfold cb
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => s.gcd a) (t := s.divisors)]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Nat.mem_divisors] at hg
    obtain ⟨⟨t, rfl⟩, hs⟩ := hg
    have gpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
    rw [Nat.mul_div_cancel_left _ gpos, ← fiber_card n g t gpos]
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_left _ _, by omega⟩

lemma double_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, ∑ g ∈ s.divisors, f (s/g) =
      ∑ g ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 (N/g), f t := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨x.2, x.1/x.2⟩) (fun x => ⟨x.1*x.2, x.1⟩)
  · rintro ⟨s, g⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have gpos : 0 < g := Nat.pos_of_dvd_of_pos h3 (by omega)
    have gle : g ≤ s := Nat.le_of_dvd (by omega) h3
    refine ⟨⟨gpos, by omega⟩, Nat.div_pos gle gpos, Nat.div_le_div_right h2⟩
  · rintro ⟨g, t⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have : g * t ≤ N := le_trans (Nat.mul_le_mul_left g h4) (Nat.mul_div_le N g)
    refine ⟨⟨by nlinarith, this⟩, Dvd.intro t rfl, by positivity⟩
  · rintro ⟨s, g⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨g, t⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left _ (show 0 < g by omega)]
  · rintro ⟨s, g⟩ h
    rfl

noncomputable def A (n N : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 N, (rowCount n s : ℝ)

lemma A_ident (n N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, A n (N/g) = ∑ s ∈ Finset.Icc 1 N, (cb n s : ℝ) := by
  unfold A
  rw [← double_sum (fun t => (rowCount n t : ℝ)) N]
  apply Finset.sum_congr rfl
  intro s _
  rw [cb_divisors]
  push_cast
  rfl

lemma rowCount_le (n s : ℕ) : rowCount n s ≤ s := by
  unfold rowCount numerators
  calc _ ≤ ((Finset.range s).filter (fun a ↦ s.Coprime a)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range s).card := Finset.card_filter_le _ _
    _ = s := Finset.card_range s

lemma A_nonneg (n N : ℕ) : 0 ≤ A n N := by
  unfold A; positivity

lemma A_le (n N : ℕ) : A n N ≤ (N:ℝ)^2 := by
  unfold A
  calc ∑ s ∈ Finset.Icc 1 N, (rowCount n s : ℝ) ≤ ∑ s ∈ Finset.Icc 1 N, (N:ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_Icc] at hs
        have := rowCount_le n s
        exact_mod_cast le_trans this hs.2
    _ = (N:ℝ)^2 := by simp; ring

lemma inv_sq_sum (N : ℕ) (hN : 2 ≤ N) :
    ∑ g ∈ Finset.Icc 2 N, 1/((g:ℝ)^2) ≤ 3/4 - 1/(N:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have : 1/(((N:ℝ)+1)^2) ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sq_sum (N : ℕ) : ∑ g ∈ Finset.Icc 2 N, (((N/g : ℕ):ℝ))^2 ≤ 3/4 * (N:ℝ)^2 := by
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  calc ∑ g ∈ Finset.Icc 2 N, (((N/g : ℕ):ℝ))^2 ≤ ∑ g ∈ Finset.Icc 2 N, (N:ℝ)^2 * (1/((g:ℝ)^2)) := by
        apply Finset.sum_le_sum
        intro g hg
        rw [Finset.mem_Icc] at hg
        have hg0 : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
        have h1 : ((N/g : ℕ):ℝ) ≤ (N:ℝ)/g := Nat.cast_div_le
        have h2 : (0:ℝ) ≤ ((N/g : ℕ):ℝ) := by positivity
        calc (((N/g : ℕ):ℝ))^2 ≤ ((N:ℝ)/g)^2 := by gcongr
          _ = _ := by field_simp
    _ = (N:ℝ)^2 * ∑ g ∈ Finset.Icc 2 N, 1/((g:ℝ)^2) := by rw [Finset.mul_sum]
    _ ≤ (N:ℝ)^2 * (3/4) := by
        gcongr
        have := inv_sq_sum N h
        have : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
        linarith
    _ = _ := by ring

lemma split_one (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ g ∈ Finset.Icc 1 N, f g = f 1 + ∑ g ∈ Finset.Icc 2 N, f g := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hN, Finset.sum_insert (by simp)]; rfl

lemma boot_step (D : ℕ → ℝ) (B C : ℝ) (hB0 : 0 ≤ B) (hB : ∀ M, |D M| ≤ B * (M:ℝ)^2)
    (hC : ∀ N, |∑ g ∈ Finset.Icc 1 N, D (N/g)| ≤ C * N) (c : ℝ) (hc : 0 < c) (N0 : ℕ)
    (h0 : ∀ M ≥ N0, |D M| ≤ c * (M:ℝ)^2) :
    ∃ N1 : ℕ, ∀ N ≥ N1, |D N| ≤ (7/8 * c) * (N:ℝ)^2 := by
  obtain ⟨N1, hN1⟩ := exists_nat_ge (8 * (C + B * (N0:ℝ)^2) / c)
  refine ⟨N1 + 1, fun N hN => ?_⟩
  have hN1' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNN : (N1:ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hs := split_one (fun g => D (N/g)) N (by omega)
  simp only [Nat.div_one] at hs
  have hterm : ∀ g ∈ Finset.Icc 2 N, |D (N/g)| ≤ c * (((N/g : ℕ):ℝ))^2 + B * (N0:ℝ)^2 := by
    intro g _
    by_cases hg : N0 ≤ N/g
    · have := h0 _ hg
      have : 0 ≤ B * (N0:ℝ)^2 := by positivity
      linarith
    · have h1 := hB (N/g)
      have h2 : ((N/g : ℕ):ℝ) ≤ N0 := by exact_mod_cast (by omega : N/g ≤ N0)
      have h3 : (0:ℝ) ≤ ((N/g : ℕ):ℝ) := by positivity
      have : B * (((N/g : ℕ):ℝ))^2 ≤ B * (N0:ℝ)^2 := by gcongr
      have : 0 ≤ c * (((N/g : ℕ):ℝ))^2 := by positivity
      linarith
  have hsum : |∑ g ∈ Finset.Icc 2 N, D (N/g)| ≤ c * (3/4 * (N:ℝ)^2) + N * (B * (N0:ℝ)^2) := by
    calc |∑ g ∈ Finset.Icc 2 N, D (N/g)| ≤ ∑ g ∈ Finset.Icc 2 N, |D (N/g)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Finset.Icc 2 N, (c * (((N/g : ℕ):ℝ))^2 + B * (N0:ℝ)^2) := Finset.sum_le_sum hterm
      _ = c * ∑ g ∈ Finset.Icc 2 N, (((N/g : ℕ):ℝ))^2 + (N - 1 : ℕ) * (B * (N0:ℝ)^2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ c * (3/4 * (N:ℝ)^2) + N * (B * (N0:ℝ)^2) := by
          gcongr
          · exact sq_sum N
          · exact_mod_cast Nat.sub_le N 1
  have hD : |D N| ≤ C * N + (c * (3/4 * (N:ℝ)^2) + N * (B * (N0:ℝ)^2)) := by
    have := hC N
    rw [hs] at this
    have e : D N = (D N + ∑ g ∈ Finset.Icc 2 N, D (N/g)) - ∑ g ∈ Finset.Icc 2 N, D (N/g) := by ring
    rw [e]
    calc _ ≤ |D N + ∑ g ∈ Finset.Icc 2 N, D (N/g)| + |∑ g ∈ Finset.Icc 2 N, D (N/g)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hk : 8 * (C + B * (N0:ℝ)^2) ≤ c * N := by
    rw [div_le_iff₀ hc] at hN1; nlinarith
  have : (C + B * (N0:ℝ)^2) * N ≤ c / 8 * (N:ℝ)^2 := by nlinarith
  nlinarith

lemma boot (D : ℕ → ℝ) (B C : ℝ) (hB0 : 0 < B) (hB : ∀ M, |D M| ≤ B * (M:ℝ)^2)
    (hC : ∀ N, |∑ g ∈ Finset.Icc 1 N, D (N/g)| ≤ C * N) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N ≥ N0, |D N| ≤ ε * (N:ℝ)^2 := by
  have key : ∀ m : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0, |D N| ≤ ((7/8:ℝ)^m * B) * (N:ℝ)^2 := by
    intro m
    induction m with
    | zero => exact ⟨0, fun N _ => by simpa using hB N⟩
    | succ m ih =>
      obtain ⟨N0, h0⟩ := ih
      obtain ⟨N1, h1⟩ := boot_step D B C hB0.le hB hC _ (by positivity) N0 h0
      exact ⟨N1, fun N hN => by rw [pow_succ]; have := h1 N hN; linarith⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / B by positivity) (show (7/8:ℝ) < 1 by norm_num)
  obtain ⟨N0, h0⟩ := key m
  refine ⟨N0, fun N hN => ?_⟩
  have := h0 N hN
  have hm' : (7/8:ℝ)^m * B ≤ ε := by rw [lt_div_iff₀ hB0] at hm; linarith
  have : 0 ≤ (N:ℝ)^2 := by positivity
  nlinarith

noncomputable def lam (n : ℕ) : ℝ := 2 / (((n:ℝ)+1)*((n:ℝ)+2))

lemma lam_bounds (n : ℕ) : 0 ≤ lam n ∧ lam n ≤ 1 := by
  unfold lam
  have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; nlinarith

lemma D_C (n N : ℕ) : |∑ g ∈ Finset.Icc 1 N, (A n (N/g) - lam n * A 0 (N/g))| ≤ 2 * N := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, A_ident, A_ident, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ s ∈ Finset.Icc 1 N, |(cb n s : ℝ) - lam n * cb 0 s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.Icc 1 N, (2:ℝ) := by
        apply Finset.sum_le_sum
        intro s _
        have h1 := cb_approx n s
        have h2 := cb_approx 0 s
        obtain ⟨l0, l1⟩ := lam_bounds n
        have e : lam n * ((s:ℝ) / ((((0:ℕ):ℝ)+1)*(((0:ℕ):ℝ)+2))) = (s:ℝ) / (((n:ℝ)+1)*((n:ℝ)+2)) := by
          unfold lam; push_cast; field_simp; ring
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith
    _ = 2 * N := by simp; ring

lemma D_B (n M : ℕ) : |A n M - lam n * A 0 M| ≤ 2 * (M:ℝ)^2 := by
  have := A_nonneg n M; have := A_nonneg 0 M; have := A_le n M; have := A_le 0 M
  obtain ⟨l0, l1⟩ := lam_bounds n
  rw [abs_le]; constructor <;> nlinarith

lemma L_bounds (M : ℕ) : (M:ℝ)^2/4 - M ≤ ∑ s ∈ Finset.Icc 1 M, (cb 0 s : ℝ) ∧
    ∑ s ∈ Finset.Icc 1 M, (cb 0 s : ℝ) ≤ (M:ℝ)^2/4 + 2*M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := cb_approx 0 (M+1)
    push_cast at h ⊢
    rw [abs_le] at h
    constructor <;> nlinarith [ih.1, ih.2, h.1, h.2]

lemma A0_le_L (M : ℕ) : A 0 M ≤ ∑ s ∈ Finset.Icc 1 M, (cb 0 s : ℝ) := by
  unfold A
  apply Finset.sum_le_sum
  intro s _
  unfold rowCount cb numerators
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

lemma A0_lower (N : ℕ) : 5/128 * (N:ℝ)^2 - 2001 * N ≤ A 0 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [A]
  have hid := A_ident 0 N
  rw [split_one (fun g => A 0 (N/g)) N hN] at hid
  simp only [Nat.div_one] at hid
  have hL := L_bounds N
  have hM : ∀ M : ℕ, A 0 M ≤ 9/32 * (M:ℝ)^2 + 2000 := by
    intro M
    have := A0_le_L M
    have h2 := (L_bounds M).2
    rcases Nat.lt_or_ge M 64 with h | h
    · have : (M:ℝ) ≤ 64 := by exact_mod_cast h.le
      have : (0:ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    · have : (64:ℝ) ≤ M := by exact_mod_cast h
      nlinarith
  have hs : ∑ g ∈ Finset.Icc 2 N, A 0 (N/g) ≤ 9/32 * (3/4 * (N:ℝ)^2) + N * 2000 := by
    calc ∑ g ∈ Finset.Icc 2 N, A 0 (N/g) ≤ ∑ g ∈ Finset.Icc 2 N, (9/32 * (((N/g:ℕ):ℝ))^2 + 2000) :=
          Finset.sum_le_sum (fun g _ => hM _)
      _ = 9/32 * ∑ g ∈ Finset.Icc 2 N, (((N/g:ℕ):ℝ))^2 + (N - 1 : ℕ) * 2000 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ 9/32 * (3/4 * (N:ℝ)^2) + N * 2000 := by
          gcongr
          · exact sq_sum N
          · exact_mod_cast Nat.sub_le N 1
  linarith [hL.1]

lemma rowCount_one (n : ℕ) : rowCount n 1 = 0 := by
  unfold rowCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha
  simp only [numerators, Finset.mem_filter, Finset.mem_range] at ha
  have : a = 0 := by omega
  subst this
  unfold inBand; simp

lemma prefix_sum (n J : ℕ) :
    (∑ i ∈ Finset.range J, rowCount n (i+2) : ℕ) = ∑ s ∈ Finset.Icc 1 (J+1), rowCount n s := by
  induction J with
  | zero => simp [rowCount_one]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (show 1 ≤ J + 1 + 1 by omega)]

lemma cum_ge (j : ℕ) : j ≤ cumulative j := by
  unfold cumulative
  calc j = ∑ i ∈ Finset.range j, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.totient_pos.2 (by omega))

lemma cum_le (j : ℕ) : cumulative j ≤ (j+1)^2 := by
  unfold cumulative
  calc _ ≤ ∑ i ∈ Finset.range j, (j+1) := Finset.sum_le_sum (fun i hi => by
          rw [Finset.mem_range] at hi
          exact le_trans (Nat.totient_le _) (by omega))
    _ = j * (j+1) := by simp
    _ ≤ (j+1)^2 := by nlinarith

lemma completed_spec (k : ℕ) : cumulative (completed k) ≤ k ∧ k < cumulative (completed k + 1) := by
  unfold completed
  refine ⟨Nat.findGreatest_spec (P := fun j ↦ cumulative j ≤ k) (Nat.zero_le k) (by simp [cumulative]), ?_⟩
  by_contra h
  push Not at h
  have hle : Nat.findGreatest (fun j ↦ cumulative j ≤ k) k + 1 ≤ k :=
    le_trans (cum_ge _) h
  have := Nat.le_findGreatest (P := fun j ↦ cumulative j ≤ k) hle h
  omega

lemma prefix_eq (n k : ℕ) : ∃ e : ℝ, 0 ≤ e ∧ e ≤ (completed k : ℝ) + 2 ∧
    (prefixCount n k : ℝ) = A n (completed k + 1) + e := by
  unfold prefixCount
  simp only
  set L := (List.filter (fun a ↦ decide (inBand n (completed k + 2) a))
    (List.take (k - cumulative (completed k)) ((numerators (completed k + 2)).sort (· ≤ ·)))).length
    with hL
  refine ⟨(L:ℝ), Nat.cast_nonneg _, ?_, ?_⟩
  · have h1 := List.length_filter_le (fun a ↦ decide (inBand n (completed k + 2) a))
      (((numerators (completed k + 2)).sort (· ≤ ·)).take (k - cumulative (completed k)))
    have h2 := List.length_take_le' (k - cumulative (completed k))
      ((numerators (completed k + 2)).sort (· ≤ ·))
    have h3 := Finset.length_sort (s := numerators (completed k + 2)) (r := (· ≤ ·))
    have h4 : (numerators (completed k + 2)).card ≤ completed k + 2 := by
      unfold numerators
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have : L ≤ completed k + 2 := by rw [hL]; omega
    exact_mod_cast this
  · unfold A
    rw [Nat.cast_add, prefix_sum]
    push_cast
    rfl

lemma final_alg (a b e1 e0 N δ ε L : ℝ) (hε : ε = 200 * δ) (hδ0 : 0 < δ)
    (hD : |a - L * b| ≤ δ * N^2) (hA0 : 5/128 * N^2 - 2001 * N ≤ b) (hNb' : 85376 ≤ N)
    (h4 : 4 ≤ δ * N) (e1a : 0 ≤ e1) (e1b : e1 ≤ N + 1) (e0a : 0 ≤ e0) (e0b : e0 ≤ N + 1)
    (l0 : 0 ≤ L) (l1 : L ≤ 1) : |(a + e1) / (b + e0) - L| < ε := by
  have hbN : N^2/64 ≤ b := by nlinarith
  have hb' : 0 < b + e0 := by nlinarith
  rw [div_sub' hb'.ne', abs_div, abs_of_pos hb', div_lt_iff₀ hb']
  have hle0 : L * e0 ≤ N + 1 := by nlinarith
  have hLe0 : 0 ≤ L * e0 := by positivity
  have habs : |a + e1 - (b + e0) * L| ≤ |a - L * b| + (N + 1) := by
    have := abs_le.1 (le_refl |a - L * b|)
    rw [abs_le]
    constructor <;> nlinarith
  have hsmall : N + 1 ≤ δ * N^2 / 2 := by nlinarith
  have hbig : 3 * (δ * N^2) < ε * (b + e0) := by
    rw [hε]
    nlinarith
  have : 0 < δ * N^2 := by positivity
  linarith

theorem final (n : ℕ) : Filter.Tendsto (fun k : ℕ ↦ (prefixCount n k : ℝ) / (prefixCount 0 k : ℝ))
      Filter.atTop (nhds (2 / (((n:ℝ)+1)*((n:ℝ)+2)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 200 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N0, h0⟩ := boot (fun M => A n M - lam n * A 0 M) 2 2 (by norm_num) (D_B n)
    (fun N => D_C n N) δ hδ0
  obtain ⟨N3, hN3⟩ := exists_nat_ge (4/δ)
  set Nst := max N0 (max N3 85376) with hNst
  refine ⟨(Nst+1)^2, fun k hk => ?_⟩
  have hJ : Nst ≤ completed k := by
    by_contra hc
    push Not at hc
    obtain ⟨_, h2⟩ := completed_spec k
    have h3 := cum_le (completed k + 1)
    have h4 : (completed k + 1 + 1)^2 ≤ (Nst+1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨e1, e1a, e1b, he1⟩ := prefix_eq n k
  obtain ⟨e0, e0a, e0b, he0⟩ := prefix_eq 0 k
  set J := completed k
  have hN0 : N0 ≤ J + 1 := by omega
  have hN3' : N3 ≤ J + 1 := by omega
  have hNb : 85376 ≤ J + 1 := by omega
  have hD := h0 (J+1) hN0
  have hA0 := A0_lower (J+1)
  obtain ⟨l0, l1⟩ := lam_bounds n
  have hL : (2 / (((n:ℝ)+1)*((n:ℝ)+2))) = lam n := rfl
  rw [Real.dist_eq, he1, he0, hL]
  have hNb' : (85376:ℝ) ≤ ((J+1:ℕ):ℝ) := by exact_mod_cast hNb
  have hN3r : 4/δ ≤ ((J+1:ℕ):ℝ) := le_trans hN3 (by exact_mod_cast hN3')
  have h4 : 4 ≤ δ * ((J+1:ℕ):ℝ) := by rw [div_le_iff₀ hδ0] at hN3r; linarith
  have e1b' : e1 ≤ ((J+1:ℕ):ℝ) + 1 := by push_cast; linarith
  have e0b' : e0 ≤ ((J+1:ℕ):ℝ) + 1 := by push_cast; linarith
  exact final_alg _ _ _ _ _ δ ε _ (by rw [hδ]; ring) hδ0 hD hA0 hNb' h4 e1a e1b' e0a e0b' l0 l1

end W296C

theorem OMA.solution : type_of% @OMA.S_mo_362791.main := W296C.final
