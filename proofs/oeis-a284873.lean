import OMAStatements.S_oeis_a284873
import Mathlib

open OMA.S_oeis_a284873

private lemma reflectedIndex_eq_sub {n : ℕ} [NeZero n] (c i : Fin n) :
    reflectedIndex c i = c - i := by
  ext
  simp only [reflectedIndex, Fin.val_sub]
  by_cases hi : i.val = 0
  · simp [hi, Nat.mod_eq_of_lt c.isLt]
  · have hi_lt : i.val < n := i.isLt
    have h1 : (c.val + n - i.val) % n = (c.val + (n - i.val)) % n := by
      congr 1; omega
    rw [h1]
    congr 1
    omega

private lemma reflectedIndex_invol {n : ℕ} (c i : Fin n) :
    reflectedIndex c (reflectedIndex c i) = i := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  simp [reflectedIndex_eq_sub]

private lemma fin_val_nsmul {n : ℕ} [NeZero n] (t : ℕ) (d : Fin n) :
    (t • d).val = (t * d.val) % n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, add_mul, one_mul]

private lemma fixedBy_card {n k : ℕ} (hn : 0 < n) (σ : Fin n → Fin n)
    (hσ : ∀ i, σ (σ i) = i) :
    let S := Finset.univ.filter (fun i : Fin n => i ≤ σ i)
    let F := Finset.univ.filter (fun i : Fin n => σ i = i)
    2 * S.card = n + F.card ∧
    (Finset.univ.filter (fun w : Fin n → Fin k => ∀ i : Fin n, w i = w (σ i))).card =
      k ^ S.card := by
  intro S F
  constructor
  · have h_union : S ∪ S.image σ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S]
      rcases le_total i (σ i) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨σ i, by rwa [hσ], hσ i⟩
    have h_inter : S ∩ S.image σ = F := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, S, F]
      constructor
      · rintro ⟨hi, j, hj, rfl⟩
        have h1 : σ j ≤ j := by simpa [hσ] using hi
        rw [hσ]
        exact le_antisymm hj h1
      · intro hi
        exact ⟨le_of_eq hi.symm, i, le_of_eq hi.symm, hi⟩
    have h_inj : Function.Injective σ := Function.Involutive.injective hσ
    have h1 := Finset.card_union_add_card_inter S (S.image σ)
    rw [h_union, h_inter, Finset.card_image_of_injective S h_inj, Finset.card_univ,
      Fintype.card_fin] at h1
    omega
  · have hbij : (Finset.univ.filter (fun w : Fin n → Fin k => ∀ i : Fin n, w i = w (σ i))).card =
        Fintype.card (S → Fin k) := by
      refine Finset.card_bij
        (fun w _ i => w i.1)
        (fun _ _ => Finset.mem_univ _)
        (fun w₁ hw₁ w₂ hw₂ heq => ?_)
        (fun f _ => ?_)
      · have hw₁' := (Finset.mem_filter.mp hw₁).2
        have hw₂' := (Finset.mem_filter.mp hw₂).2
        funext i
        rcases le_total i (σ i) with h | h
        · exact congr_fun heq ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        · rw [hw₁' i, hw₂' i]
          exact congr_fun heq ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hσ]⟩⟩
      · refine ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else
            f ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hni : ¬ i ≤ σ i := fun hi => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              rw [hσ]; exact le_of_lt (lt_of_not_ge hni)⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
        · by_cases hi : i ∈ S
          · by_cases hσi : σ i ∈ S
            · have hi' := (Finset.mem_filter.mp hi).2
              have hσi' := (Finset.mem_filter.mp hσi).2
              rw [hσ] at hσi'
              have heq : i = σ i := le_antisymm hi' hσi'
              simp only [hi, hσi, ↓reduceDIte]
              congr 1; exact Subtype.ext heq
            · simp [hi, hσi, hσ]
          · have hσi : σ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hni : ¬ i ≤ σ i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [hσ]; exact le_of_lt (lt_of_not_ge hni)⟩
            simp [hi, hσi]
        · ext ⟨i, hi⟩
          simp [hi]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma fixedPoints_odd {p : ℕ} (hp_pos : 0 < p) (hp_odd : Odd p) (c : Fin p) :
    (Finset.univ.filter (fun i : Fin p => reflectedIndex c i = i)).card = 1 := by
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have h_uniq : ∃ i₀ : Fin p, ∀ i : Fin p, reflectedIndex c i = i ↔ i = i₀ := by
    rcases hp_odd with ⟨q, rfl⟩
    let i₀ : Fin (2 * q + 1) :=
      if Even c.val then ⟨c.val / 2, by omega⟩ else ⟨(c.val + (2 * q + 1)) / 2, by omega⟩
    refine ⟨i₀, fun i => ?_⟩
    rw [reflectedIndex_eq_sub, sub_eq_iff_eq_add, Fin.ext_iff, Fin.ext_iff, Fin.val_add]
    by_cases hc : Even c.val
    · simp only [i₀, if_pos hc]
      rcases hc with ⟨r, hr⟩
      rcases lt_or_ge (i.val + i.val) (2 * q + 1) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hlt2 : i.val + i.val - (2 * q + 1) < 2 * q + 1 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
    · simp only [i₀, if_neg hc]
      rcases Nat.even_or_odd c.val with he | ⟨r, hr⟩
      · exact absurd he hc
      · rcases lt_or_ge (i.val + i.val) (2 * q + 1) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hlt2 : i.val + i.val - (2 * q + 1) < 2 * q + 1 := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
  obtain ⟨i₀, hi₀⟩ := h_uniq
  rw [Finset.card_eq_one]
  exact ⟨i₀, by ext i; simp [hi₀]⟩

private lemma fixedPoints_even {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n) (c : Fin n) :
    (Finset.univ.filter (fun i : Fin n => reflectedIndex c i = i)).card =
      if Even c.val then 2 else 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  rcases hn_even with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  by_cases hc : Even c.val
  · rw [if_pos hc]
    rcases hc with ⟨r, hr⟩
    have hr_lt : r < m := by omega
    let i₁ : Fin (m + m) := ⟨r, by omega⟩
    let i₂ : Fin (m + m) := ⟨r + m, by omega⟩
    have hne : i₁ ≠ i₂ := by
      intro h; have := congr_arg Fin.val h; simp [i₁, i₂] at this; omega
    have hset : Finset.univ.filter (fun i : Fin (m + m) => reflectedIndex c i = i) = {i₁, i₂} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, reflectedIndex_eq_sub, sub_eq_iff_eq_add]
      rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_add]
      simp only [i₁, i₂]
      rcases lt_or_ge (i.val + i.val) (m + m) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hlt' : i.val + i.val - (m + m) < m + m := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']; omega
    rw [hset, Finset.card_pair hne]
  · rw [if_neg hc]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rw [reflectedIndex_eq_sub, sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add] at h
    apply hc
    have : c.val = (i.val + i.val) % (m + m) := h
    have hmod : Even ((i.val + i.val) % (m + m)) := by
      rw [← two_mul]
      rcases lt_or_ge (2 * i.val) (m + m) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; exact ⟨i.val, by ring⟩
      · have hlt2 : 2 * i.val - (m + m) < m + m := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        exact ⟨i.val - m, by omega⟩
    rwa [← h] at hmod

theorem OMA.solution : type_of% @OMA.S_oeis_a284873.main := by
  constructor
  · -- Odd prime p
    intro p k hp hp_odd hk
    have hp_pos : 0 < p := hp.pos
    have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
    let FixedBy : Fin p → Finset (Fin p → Fin k) := fun c =>
      Finset.univ.filter (fun w => ∀ i : Fin p, w i = w (reflectedIndex c i))
    have hFixed_card : ∀ c : Fin p, (FixedBy c).card = k ^ ((p + 1) / 2) := by
      intro c
      have h := @fixedBy_card p k hp_pos (reflectedIndex c) (reflectedIndex_invol c)
      dsimp only at h
      rw [fixedPoints_odd hp_pos hp_odd c] at h
      have hSc : (Finset.univ.filter (fun i : Fin p => i ≤ reflectedIndex c i)).card = (p + 1) / 2 := by
        omega
      rw [h.2, hSc]
    let Const : Finset (Fin p → Fin k) :=
      Finset.univ.filter (fun w => ∀ i : Fin p, w i = w ⟨0, hp_pos⟩)
    have hConst_card : Const.card = k := by
      have hbij : Const.card = Fintype.card (Fin k) := by
        refine Finset.card_bij (fun w _ => w ⟨0, hp_pos⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ heq => by
            ext i
            rw [(Finset.mem_filter.mp hw₁).2 i, (Finset.mem_filter.mp hw₂).2 i, heq])
          (fun a _ => ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
      rw [hbij, Fintype.card_fin]
    have hConst_sub : ∀ c : Fin p, Const ⊆ FixedBy c := by
      intro c w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, fun i => by rw [hw.2 i, hw.2 (reflectedIndex c i)]⟩
    have hdisj : ∀ c₁ c₂ : Fin p, c₁ ≠ c₂ → Disjoint (FixedBy c₁ \ Const) (FixedBy c₂ \ Const) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [Finset.mem_sdiff, Finset.mem_filter] at hw₁ hw₂
      apply hw₁.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      let d : Fin p := c₂ - c₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
      have hstep : ∀ j : Fin p, w (j + d) = w j := by
        intro j
        have h1 := hw₁.1.2 j
        have h2 := hw₂.1.2 (reflectedIndex c₁ j)
        simp only [reflectedIndex_eq_sub] at h1 h2
        have harg : c₂ - (c₁ - j) = j + d := by
          simp only [d]; abel
        rw [← harg, ← h2, ← h1]
      have hstep_nat : ∀ (t : ℕ) (j : Fin p), w (j + t • d) = w j := by
        intro t
        induction t with
        | zero => intro j; simp
        | succ t ih =>
          intro j
          rw [succ_nsmul, ← add_assoc, hstep, ih]
      have : Fact (Nat.Prime p) := ⟨hp⟩
      let e := ZMod.finEquiv p
      have hd'_ne : e d ≠ 0 := by
        intro h0
        exact hd_ne (e.injective (by simpa using h0))
      let q : ZMod p := (e d)⁻¹ * (e i - e ⟨0, hp_pos⟩)
      have hq_eq : (q.val : ℕ) • d = i - ⟨0, hp_pos⟩ := by
        apply e.injective
        rw [map_nsmul, map_sub, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
        simp only [q]
        rw [← map_sub e c₂ c₁, mul_inv_cancel_left₀ hd'_ne, map_sub]
      have := hstep_nat q.val ⟨0, hp_pos⟩
      rw [hq_eq, add_sub_cancel] at this
      exact this
    have hT_eq : Finset.univ.filter (fun w : Fin p → Fin k =>
        ∃ c : Fin p, ∀ i : Fin p, w i = w (reflectedIndex c i)) =
        Const ∪ Finset.univ.biUnion (fun c => FixedBy c \ Const) := by
      ext w
      constructor
      · intro hw
        rw [Finset.mem_filter] at hw
        obtain ⟨c, hc⟩ := hw.2
        by_cases hwc : w ∈ Const
        · exact Finset.mem_union_left _ hwc
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_univ _, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hwc⟩⟩)
      · intro hw
        rw [Finset.mem_union] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hw with hwc | hwbi
        · exact ⟨⟨0, hp_pos⟩, (Finset.mem_filter.mp (hConst_sub ⟨0, hp_pos⟩ hwc)).2⟩
        · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hwbi
          exact ⟨c, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2⟩
    have hdisj_union : Disjoint Const (Finset.univ.biUnion (fun c => FixedBy c \ Const)) := by
      rw [Finset.disjoint_biUnion_right]
      intro c _
      exact disjoint_sdiff_self_right
    have hT_nat : T p k = k + p * (k ^ ((p + 1) / 2) - k) := by
      change (Finset.univ.filter (fun w : Fin p → Fin k =>
        ∃ c : Fin p, ∀ i : Fin p, w i = w (reflectedIndex c i))).card = _
      rw [hT_eq, Finset.card_union_of_disjoint hdisj_union, hConst_card,
        Finset.card_biUnion (fun c₁ _ c₂ _ h => hdisj c₁ c₂ h)]
      congr 1
      trans ∑ _c : Fin p, (k ^ ((p + 1) / 2) - k)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_sdiff_of_subset (hConst_sub c), hFixed_card c, hConst_card]
      · simp [Finset.sum_const, Fintype.card_fin]
    have hpow_ge : k ≤ k ^ ((p + 1) / 2) :=
      Nat.le_self_pow (by have := hp.two_le; omega) k
    rw [hT_nat]
    push_cast [hpow_ge]
    ring
  · -- Power of two 2^m
    intro m k hm hk
    induction m, hm using Nat.le_induction with
    | base =>
      have hT2 : T (2 ^ 1) k = k ^ 2 := by
        have h_all : ∀ w : Fin (2 ^ 1) → Fin k,
            ∃ c : Fin (2 ^ 1), ∀ i : Fin (2 ^ 1), w i = w (reflectedIndex c i) := by
          intro w
          refine ⟨0, fun i => ?_⟩
          fin_cases i <;> rfl
        have hfilt : (Finset.univ.filter (fun w : Fin (2 ^ 1) → Fin k =>
            ∃ c : Fin (2 ^ 1), ∀ i : Fin (2 ^ 1), w i = w (reflectedIndex c i))) = Finset.univ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact h_all w
        change (Finset.univ.filter _).card = k ^ 2
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        norm_num
      rw [hT2]
      norm_num
      ring
    | succ m hm ih =>
      let n₁ : ℕ := 2 ^ m
      let n₂ : ℕ := 2 ^ (m + 1)
      have hn₁_pos : 0 < n₁ := pow_pos (by norm_num) m
      have hn₂_pos : 0 < n₂ := pow_pos (by norm_num) (m + 1)
      have hn₂_eq : n₂ = n₁ + n₁ := by simp [n₂, n₁, pow_succ, mul_two]
      have hn₁_even : Even n₁ := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      have hn₂_even : Even n₂ := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁_pos⟩
      have : NeZero n₂ := ⟨Nat.ne_of_gt hn₂_pos⟩
      let Fixed₁ : Fin n₁ → Finset (Fin n₁ → Fin k) := fun c =>
        Finset.univ.filter (fun w => ∀ i : Fin n₁, w i = w (reflectedIndex c i))
      let Fixed₂ : Fin n₂ → Finset (Fin n₂ → Fin k) := fun c =>
        Finset.univ.filter (fun w => ∀ i : Fin n₂, w i = w (reflectedIndex c i))
      let All₁ : Finset (Fin n₁ → Fin k) := Finset.univ.biUnion Fixed₁
      let All₂ : Finset (Fin n₂ → Fin k) := Finset.univ.biUnion Fixed₂
      have hT₁_eq : T n₁ k = All₁.card := by
        change (Finset.univ.filter _).card = _
        congr 1; ext w; simp [All₁, Fixed₁]
      have hT₂_eq : T n₂ k = All₂.card := by
        change (Finset.univ.filter _).card = _
        congr 1; ext w; simp [All₂, Fixed₂]
      let half : Fin n₂ := ⟨n₁, by omega⟩
      let HalfPer : Finset (Fin n₂ → Fin k) :=
        Finset.univ.filter (fun w => ∀ i : Fin n₂, w (i + half) = w i)
      let modFn : Fin n₂ → Fin n₁ := fun i => ⟨i.val % n₁, Nat.mod_lt _ hn₁_pos⟩
      have hmodFn_add : ∀ i j : Fin n₂, modFn (i + j) = modFn i + modFn j := by
        intro i j
        ext
        simp [modFn, Fin.val_add, hn₂_eq, Nat.add_mod]
      have hmodFn_sub : ∀ i j : Fin n₂, modFn (i - j) = modFn i - modFn j := by
        intro i j
        apply eq_sub_of_add_eq
        rw [← hmodFn_add, sub_add_cancel]
      have hmodFn_ref : ∀ c i : Fin n₂, modFn (reflectedIndex c i) = reflectedIndex (modFn c) (modFn i) := by
        intro c i
        rw [reflectedIndex_eq_sub, reflectedIndex_eq_sub, hmodFn_sub]
      -- Count Fixed₂ c
      have hFixed₂_card : ∀ c : Fin n₂, (Fixed₂ c).card =
          if Even c.val then k ^ (n₁ + 1) else k ^ n₁ := by
        intro c
        have h := @fixedBy_card n₂ k hn₂_pos (reflectedIndex c) (reflectedIndex_invol c)
        dsimp only at h
        rw [fixedPoints_even hn₂_pos hn₂_even c] at h
        split_ifs with hc
        · rw [if_pos hc] at h
          have hS : (Finset.univ.filter (fun i : Fin n₂ => i ≤ reflectedIndex c i)).card = n₁ + 1 := by
            omega
          rw [h.2, hS]
        · rw [if_neg hc] at h
          have hS : (Finset.univ.filter (fun i : Fin n₂ => i ≤ reflectedIndex c i)).card = n₁ := by
            omega
          rw [h.2, hS]
      -- Count Fixed₁ c₀
      have hFixed₁_card : ∀ c₀ : Fin n₁, (Fixed₁ c₀).card =
          if Even c₀.val then k ^ (2 ^ (m - 1) + 1) else k ^ (2 ^ (m - 1)) := by
        intro c₀
        have hn₁_eq2 : n₁ = 2 ^ (m - 1) + 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => simp only [n₁]; rw [this, pow_succ, mul_two]
        have h := @fixedBy_card n₁ k hn₁_pos (reflectedIndex c₀) (reflectedIndex_invol c₀)
        dsimp only at h
        rw [fixedPoints_even hn₁_pos hn₁_even c₀] at h
        split_ifs with hc
        · rw [if_pos hc] at h
          have hS : (Finset.univ.filter (fun i : Fin n₁ => i ≤ reflectedIndex c₀ i)).card =
              2 ^ (m - 1) + 1 := by omega
          rw [h.2, hS]
        · rw [if_neg hc] at h
          have hS : (Finset.univ.filter (fun i : Fin n₁ => i ≤ reflectedIndex c₀ i)).card =
              2 ^ (m - 1) := by omega
          rw [h.2, hS]
      -- Map w₀ : Fin n₁ → Fin k to w₀ ∘ modFn in HalfPer
      let lift : (Fin n₁ → Fin k) → (Fin n₂ → Fin k) := fun w₀ i => w₀ (modFn i)
      have hlift_inj : Function.Injective lift := by
        intro w₁ w₂ h
        funext ⟨i, hi⟩
        have h1 := congr_fun h ⟨i, by omega⟩
        simpa [lift, modFn, Nat.mod_eq_of_lt hi] using h1
      have hlift_half : ∀ w₀, lift w₀ ∈ HalfPer := by
        intro w₀
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        simp only [lift]
        congr 1
        ext
        simp only [modFn, half, Fin.val_add]
        rw [Nat.mod_mod_of_dvd _ (by rw [hn₂_eq]; exact ⟨2, by ring⟩), Nat.add_mod_right]
      have hlift_mem_HalfPer : ∀ w ∈ HalfPer, ∃ w₀, lift w₀ = w := by
        intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨fun i => w ⟨i.val, by omega⟩, ?_⟩
        funext i
        simp only [lift, modFn]
        have hmod_lt : i.val % n₁ < n₁ := Nat.mod_lt _ hn₁_pos
        rcases lt_or_ge i.val n₁ with hlt | hge
        · have hfin : (⟨i.val % n₁, by omega⟩ : Fin n₂) = i :=
            Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
          rw [hfin]
        · have hlt2 : i.val - n₁ < n₁ := by omega
          have hfin_val : i.val % n₁ = i.val - n₁ := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
          have hfin : (⟨i.val % n₁, by omega⟩ : Fin n₂) = ⟨i.val - n₁, by omega⟩ :=
            Fin.ext hfin_val
          have hadd : (⟨i.val - n₁, by omega⟩ : Fin n₂) + half = i := by
            ext
            rw [Fin.val_add]
            simp only [half]
            rw [Nat.mod_eq_of_lt (by omega : i.val - n₁ + n₁ < n₂)]
            omega
          rw [hfin, ← hw' ⟨i.val - n₁, by omega⟩, hadd]
      have hlift_fixed : ∀ w₀ c, lift w₀ ∈ Fixed₂ c ↔ w₀ ∈ Fixed₁ (modFn c) := by
        intro w₀ c
        simp only [Fixed₂, Fixed₁, Finset.mem_filter, Finset.mem_univ, true_and, lift]
        constructor
        · intro h i
          have hi := h ⟨i.val, by omega⟩
          rw [hmodFn_ref] at hi
          simpa [modFn, Nat.mod_eq_of_lt i.isLt] using hi
        · intro h i
          rw [hmodFn_ref]
          exact h (modFn i)
      -- Cardinality of All₂ ∩ HalfPer = All₁.card
      have hAll₂_half : (All₂ ∩ HalfPer).card = All₁.card := by
        refine Finset.card_bij (fun w _ => fun i => w ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_inter] at hw
          obtain ⟨w₀, rfl⟩ := hlift_mem_HalfPer w hw.2
          have hw₀_eq : (fun i : Fin n₁ => lift w₀ ⟨i.val, by omega⟩) = w₀ := by
            ext i; simp [lift, modFn, Nat.mod_eq_of_lt i.isLt]
          rw [hw₀_eq]
          rw [Finset.mem_biUnion] at hw ⊢
          obtain ⟨c, _, hc⟩ := hw.1
          exact ⟨modFn c, Finset.mem_univ _, (hlift_fixed w₀ c).mp hc⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨w₁₀, rfl⟩ := hlift_mem_HalfPer w₁ (Finset.mem_inter.mp hw₁).2
          obtain ⟨w₂₀, rfl⟩ := hlift_mem_HalfPer w₂ (Finset.mem_inter.mp hw₂).2
          congr 1
          funext i
          simpa [lift, modFn, Nat.mod_eq_of_lt i.isLt] using congr_fun heq i
        · intro w₀ hw₀
          refine ⟨lift w₀, Finset.mem_inter.mpr ⟨?_, hlift_half w₀⟩, ?_⟩
          · rw [Finset.mem_biUnion] at hw₀ ⊢
            obtain ⟨c₀, _, hc₀⟩ := hw₀
            refine ⟨⟨c₀.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [hlift_fixed]
            simpa [modFn, Nat.mod_eq_of_lt c₀.isLt] using hc₀
          · ext i; simp [lift, modFn, Nat.mod_eq_of_lt i.isLt]
      -- Cardinality of Fixed₂ c ∩ HalfPer = (Fixed₁ (modFn c)).card
      have hFixed₂_half : ∀ c : Fin n₂, (Fixed₂ c ∩ HalfPer).card = (Fixed₁ (modFn c)).card := by
        intro c
        refine Finset.card_bij (fun w _ => fun i => w ⟨i.val, by omega⟩) ?_ ?_ ?_
        · intro w hw
          obtain ⟨w₀, rfl⟩ := hlift_mem_HalfPer w (Finset.mem_inter.mp hw).2
          have hw₀_eq : (fun i : Fin n₁ => lift w₀ ⟨i.val, by omega⟩) = w₀ := by
            ext i; simp [lift, modFn, Nat.mod_eq_of_lt i.isLt]
          rw [hw₀_eq]
          exact (hlift_fixed w₀ c).mp (Finset.mem_inter.mp hw).1
        · intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨w₁₀, rfl⟩ := hlift_mem_HalfPer w₁ (Finset.mem_inter.mp hw₁).2
          obtain ⟨w₂₀, rfl⟩ := hlift_mem_HalfPer w₂ (Finset.mem_inter.mp hw₂).2
          congr 1
          funext i
          simpa [lift, modFn, Nat.mod_eq_of_lt i.isLt] using congr_fun heq i
        · intro w₀ hw₀
          refine ⟨lift w₀, Finset.mem_inter.mpr ⟨(hlift_fixed w₀ c).mpr hw₀, hlift_half w₀⟩, ?_⟩
          ext i; simp [lift, modFn, Nat.mod_eq_of_lt i.isLt]
      -- Disjointness of Fixed₂ c \ HalfPer
      have hdisj₂ : ∀ c₁ c₂ : Fin n₂, c₁ ≠ c₂ →
          Disjoint (Fixed₂ c₁ \ HalfPer) (Fixed₂ c₂ \ HalfPer) := by
        intro c₁ c₂ hne
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rw [Finset.mem_sdiff] at hw₁ hw₂
        apply hw₁.2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        let d : Fin n₂ := c₂ - c₁
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
        have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd_ne (Fin.ext h0))
        have hstep : ∀ j : Fin n₂, w (j + d) = w j := by
          intro j
          have h1 := (Finset.mem_filter.mp hw₁.1).2 j
          have h2 := (Finset.mem_filter.mp hw₂.1).2 (reflectedIndex c₁ j)
          simp only [reflectedIndex_eq_sub] at h1 h2
          have harg : c₂ - (c₁ - j) = j + d := by simp only [d]; abel
          rw [← harg, ← h2, ← h1]
        have hstep_nat : ∀ (t : ℕ) (j : Fin n₂), w (j + t • d) = w j := by
          intro t; induction t with
          | zero => intro j; simp
          | succ t ih => intro j; rw [succ_nsmul, ← add_assoc, hstep, ih]
        -- Write d.val = 2^a * b with Odd b
        let a := d.val.factorization 2
        have h2a_dvd : 2 ^ a ∣ d.val := Nat.ordProj_dvd d.val 2
        have ⟨b, hb_eq⟩ := h2a_dvd
        have hb_odd : Odd b := by
          rw [Nat.odd_iff]
          by_contra hb_even
          have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
          have h2a1 : 2 ^ (a + 1) ∣ d.val := by
            rw [pow_succ, hb_eq]
            exact mul_dvd_mul_left (2 ^ a) h2b
          have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne' |>.mp h2a1
          omega
        have ha_le : a ≤ m := by
          by_contra hgt
          have hm1 : m + 1 ≤ a := by omega
          have hdiv : n₂ ∣ d.val := dvd_trans (Nat.pow_dvd_pow 2 hm1) h2a_dvd
          have := Nat.le_of_dvd hd_pos hdiv
          omega
        have h_half_eq : (2 ^ (m - a)) • d = half := by
          ext
          rw [fin_val_nsmul]
          simp only [half]
          rw [hb_eq, ← mul_assoc, ← pow_add, show (m - a) + a = m by omega]
          rcases hb_odd with ⟨r, rfl⟩
          rw [mul_add, mul_one, hn₂_eq, ← mul_assoc]
          have hmod : (n₁ * (2 * r) + n₁) % (n₁ + n₁) = n₁ := by
            rw [show n₁ * (2 * r) + n₁ = n₁ + (n₁ + n₁) * r by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n₁ < n₁ + n₁)]
          simpa [n₁, mul_assoc] using hmod
        have := hstep_nat (2 ^ (m - a)) i
        rwa [h_half_eq] at this
      -- Partition All₂ = (All₂ ∩ HalfPer) ∪ biUnion (Fixed₂ c \ HalfPer)
      have hAll₂_part : All₂ = (All₂ ∩ HalfPer) ∪ Finset.univ.biUnion (fun c => Fixed₂ c \ HalfPer) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_sdiff]
        constructor
        · intro hw
          by_cases hwh : w ∈ HalfPer
          · exact Or.inl ⟨hw, hwh⟩
          · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hw
            exact Or.inr ⟨c, Finset.mem_univ _, hc, hwh⟩
        · rintro (⟨hw, _⟩ | ⟨c, _, hc, _⟩)
          · exact hw
          · exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hc⟩
      have hAll₂_disj : Disjoint (All₂ ∩ HalfPer) (Finset.univ.biUnion (fun c => Fixed₂ c \ HalfPer)) := by
        rw [Finset.disjoint_biUnion_right]
        intro c _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (Finset.mem_sdiff.mp hw2).2 (Finset.mem_inter.mp hw1).2
      have hAll₂_nat : T n₂ k = T n₁ k +
          ∑ c : Fin n₂, ((Fixed₂ c).card - (Fixed₁ (modFn c)).card) := by
        rw [hT₂_eq, hAll₂_part, Finset.card_union_of_disjoint hAll₂_disj, hAll₂_half, ← hT₁_eq,
          Finset.card_biUnion (fun c₁ _ c₂ _ h => hdisj₂ c₁ c₂ h)]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_sdiff, Finset.inter_comm, hFixed₂_half c]
      -- Compute the sum over c : Fin n₂ split by Even c.val
      have hEven_mod : ∀ c : Fin n₂, Even (modFn c).val ↔ Even c.val := by
        intro c
        simp only [modFn]
        rcases Nat.even_or_odd c.val with ⟨r, hr⟩ | ⟨r, hr⟩
        · constructor
          · intro _; exact ⟨r, hr⟩
          · intro _
            have h2n : 2 ∣ n₁ := dvd_pow_self 2 (by omega)
            rw [Nat.even_iff]
            have : (c.val % n₁) % 2 = c.val % 2 := Nat.mod_mod_of_dvd _ h2n
            omega
        · constructor
          · intro h
            exfalso
            have h2n : 2 ∣ n₁ := dvd_pow_self 2 (by omega)
            have : (c.val % n₁) % 2 = c.val % 2 := Nat.mod_mod_of_dvd _ h2n
            rcases h with ⟨s, hs⟩
            omega
          · intro h
            exfalso
            rcases h with ⟨s, hs⟩
            omega
      have h_even_cnt : (Finset.univ.filter (fun c : Fin n₂ => Even c.val)).card = n₁ := by
        rw [← Fintype.card_fin n₁, ← Finset.card_univ]
        refine Finset.card_bij (fun c _ => (⟨c.val / 2, by
          have := c.isLt; omega⟩ : Fin n₁)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          have heq' : c₁.val / 2 = c₂.val / 2 := congr_arg Fin.val heq
          rcases h1 with ⟨r₁, hr₁⟩; rcases h2 with ⟨r₂, hr₂⟩
          ext; omega
        · intro j _
          refine ⟨⟨2 * j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.val, by ring⟩⟩,
            Fin.ext (by simp)⟩
      have h_odd_cnt : (Finset.univ.filter (fun c : Fin n₂ => ¬ Even c.val)).card = n₁ := by
        have h_eq : Finset.univ.filter (fun c : Fin n₂ => ¬ Even c.val) =
            Finset.univ \ Finset.univ.filter (fun c : Fin n₂ => Even c.val) := by
          ext c; simp
        rw [h_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          h_even_cnt, hn₂_eq]
        omega
      have hsum_val : ((∑ c : Fin n₂, ((Fixed₂ c).card - (Fixed₁ (modFn c)).card) : ℕ) : ℤ) =
          ((k : ℤ) + 1) * ((n₁ : ℤ) * (k : ℤ) ^ n₁ - (n₁ : ℤ) * (k : ℤ) ^ (2 ^ (m - 1))) := by
        have hterm : ∀ c : Fin n₂, (((Fixed₂ c).card - (Fixed₁ (modFn c)).card : ℕ) : ℤ) =
            if Even c.val then (k : ℤ) ^ (n₁ + 1) - (k : ℤ) ^ (2 ^ (m - 1) + 1)
            else (k : ℤ) ^ n₁ - (k : ℤ) ^ (2 ^ (m - 1)) := by
          intro c
          have hpow1 : 2 ^ (m - 1) ≤ n₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
          by_cases hc : Even c.val
          · have hc' : Even (modFn c).val := (hEven_mod c).mpr hc
            have hle : k ^ (2 ^ (m - 1) + 1) ≤ k ^ (n₁ + 1) :=
              Nat.pow_le_pow_right hk (by omega)
            rw [hFixed₂_card c, hFixed₁_card (modFn c), if_pos hc, if_pos hc', if_pos hc]
            push_cast [hle]; rfl
          · have hc' : ¬ Even (modFn c).val := fun h => hc ((hEven_mod c).mp h)
            have hle : k ^ (2 ^ (m - 1)) ≤ k ^ n₁ :=
              Nat.pow_le_pow_right hk hpow1
            rw [hFixed₂_card c, hFixed₁_card (modFn c), if_neg hc, if_neg hc', if_neg hc]
            push_cast [hle]; rfl
        rw [Nat.cast_sum]
        trans ∑ c : Fin n₂, if Even c.val then ((k : ℤ) ^ (n₁ + 1) - (k : ℤ) ^ (2 ^ (m - 1) + 1))
            else ((k : ℤ) ^ n₁ - (k : ℤ) ^ (2 ^ (m - 1)))
        · exact Finset.sum_congr rfl fun c _ => hterm c
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h_even_cnt, h_odd_cnt]
          simp only [nsmul_eq_mul, pow_succ]
          ring
      have hm1_cast : (T n₂ k : ℤ) = (T n₁ k : ℤ) +
          ((k : ℤ) + 1) * ((n₁ : ℤ) * (k : ℤ) ^ n₁ - (n₁ : ℤ) * (k : ℤ) ^ (2 ^ (m - 1))) := by
        rw [hAll₂_nat, Nat.cast_add, hsum_val]
      rw [hm1_cast, ih]
      have hrange : Finset.range (m + 1 - 1) = Finset.range ((m - 1) + 1) := by
        congr 1; omega
      have hpow_m : (2 : ℤ) ^ m = (n₁ : ℤ) := by simp [n₁]
      have hpow_m1 : (2 : ℤ) ^ (m - 1) = 2 ^ (m - 1) := rfl
      rw [hrange, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      have hn₁_eq_2 : (n₁ : ℤ) = 2 * (2 : ℤ) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        simp only [n₁]
        conv_lhs => rw [this, pow_succ']
        push_cast; ring
      rw [hpow_m, show (2 ^ m : ℕ) = n₁ from rfl, hn₁_eq_2]
      ring
