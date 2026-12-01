import OMAStatements.S_mo_207274
import Mathlib

open OMA.S_mo_207274

section Helpers

open Classical

private lemma inFD_of_isDBasic {D : ℝ} {g : ℝ → ℝ} (hg : IsDBasic D g) : InFD D g :=
  ⟨1, fun _ => g, fun _ => hg, fun x => by simp⟩

private lemma inFD_cons {D : ℝ} {g f : ℝ → ℝ} (hg : IsDBasic D g) (hf : InFD D f) :
    InFD D (fun x => g x + f x) := by
  rcases hf with ⟨n, fs, hfs, hsum⟩
  refine ⟨n + 1, Fin.cons g fs, ?_, ?_⟩
  · intro i
    refine Fin.cases hg (fun j => hfs j) i
  · intro x
    rw [Fin.sum_univ_succ]
    simp [hsum x]

private lemma isDBasic_criterion {D : ℝ} {g : ℝ → ℝ} (hg : IsDBasic D g) :
    ∃ S : Finset ℝ,
      (∀ x, x ∉ S → g x = 0) ∧
      (∀ x, 0 ≤ g x) ∧
      (∑ x ∈ S, x * g x = 0) ∧
      (∀ t : ℝ,
        ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * g x ≤
        ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * g y) := by
  rcases hg with ⟨x₁, x₂, p₁, p₂, hp₁, hp₂, hdist, hmom, hgx₁, hgx₂, hzero⟩
  refine ⟨{x₁, x₂}, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hzero x hx.1 hx.2
  · intro x
    by_cases h1 : x = x₁
    · subst h1; linarith
    · by_cases h2 : x = x₂
      · subst h2; linarith
      · rw [hzero x h1 h2]
  · by_cases h12 : x₁ = x₂
    · subst h12
      have hp : p₁ = p₂ := by rw [← hgx₁, hgx₂]
      subst hp
      simp only [Finset.pair_eq_singleton, Finset.sum_singleton, hgx₁]
      linarith
    · rw [Finset.sum_pair h12, hgx₁, hgx₂]
      linarith
  · intro t
    by_cases h12 : x₁ = x₂
    · subst h12
      have hp : p₁ = p₂ := by rw [← hgx₁, hgx₂]
      subst hp
      have hpx : p₁ * x₁ = 0 := by linarith
      simp only [Finset.pair_eq_singleton, Finset.sum_filter, Finset.sum_singleton, hgx₁]
      split_ifs <;> linarith
    · simp only [Finset.sum_filter, Finset.sum_pair h12, hgx₁, hgx₂]
      rcases lt_trichotomy x₁ 0 with hx₁ | hx₁ | hx₁ <;>
      rcases lt_trichotomy x₂ 0 with hx₂ | hx₂ | hx₂
      · have hp1z : p₁ = 0 := by nlinarith
        have hp2z : p₂ = 0 := by nlinarith
        subst hp1z; subst hp2z; simp
      · subst hx₂
        have hp1z : p₁ = 0 := by nlinarith
        subst hp1z; simp
      · have hle : x₂ ≤ x₁ + D := by
          have := (abs_le.mp hdist).1
          linarith
        have h2 : ¬ (x₂ < 0 ∧ x₂ ≤ t - D) := fun h => by linarith [h.1]
        have h3 : ¬ (0 < x₁ ∧ x₁ ≤ t) := fun h => by linarith [h.1]
        simp only [if_neg h2, if_neg h3, add_zero, zero_add]
        split_ifs with h1 h4
        · nlinarith
        · exact absurd ⟨hx₂, by linarith [h1.2]⟩ h4
        · nlinarith
        · exact le_rfl
      · subst hx₁
        have hp2z : p₂ = 0 := by nlinarith
        subst hp2z; simp
      · exact absurd (hx₁.trans hx₂.symm) h12
      · subst hx₁
        have hp2z : p₂ = 0 := by nlinarith
        subst hp2z; simp
      · have hle : x₁ ≤ x₂ + D := by
          have := (abs_le.mp hdist).2
          linarith
        have h1 : ¬ (x₁ < 0 ∧ x₁ ≤ t - D) := fun h => by linarith [h.1]
        have h4 : ¬ (0 < x₂ ∧ x₂ ≤ t) := fun h => by linarith [h.1]
        simp only [if_neg h1, if_neg h4, add_zero, zero_add]
        split_ifs with h2 h3
        · nlinarith
        · exact absurd ⟨hx₁, by linarith [h2.2]⟩ h3
        · nlinarith
        · exact le_rfl
      · subst hx₂
        have hp1z : p₁ = 0 := by nlinarith
        subst hp1z; simp
      · have hp1z : p₁ = 0 := by nlinarith
        have hp2z : p₂ = 0 := by nlinarith
        subst hp1z; subst hp2z; simp

private lemma sum_subset_of_support {S T : Finset ℝ} (hST : S ⊆ T) {f h : ℝ → ℝ}
    (hsupp : ∀ x, x ∉ S → f x = 0) (hh : ∀ x, f x = 0 → h x = 0) :
    ∑ x ∈ T, h x = ∑ x ∈ S, h x := by
  symm
  apply Finset.sum_subset hST
  intro x _ hxS
  exact hh x (hsupp x hxS)

private lemma criterion_add {D : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∃ S : Finset ℝ,
      (∀ x, x ∉ S → f₁ x = 0) ∧ (∀ x, 0 ≤ f₁ x) ∧ (∑ x ∈ S, x * f₁ x = 0) ∧
      (∀ t : ℝ, ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f₁ x ≤
                ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f₁ y))
    (h₂ : ∃ S : Finset ℝ,
      (∀ x, x ∉ S → f₂ x = 0) ∧ (∀ x, 0 ≤ f₂ x) ∧ (∑ x ∈ S, x * f₂ x = 0) ∧
      (∀ t : ℝ, ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f₂ x ≤
                ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f₂ y)) :
    ∃ S : Finset ℝ,
      (∀ x, x ∉ S → f₁ x + f₂ x = 0) ∧ (∀ x, 0 ≤ f₁ x + f₂ x) ∧
      (∑ x ∈ S, x * (f₁ x + f₂ x) = 0) ∧
      (∀ t : ℝ, ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * (f₁ x + f₂ x) ≤
                ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * (f₁ y + f₂ y)) := by
  rcases h₁ with ⟨S₁, hsupp₁, hnn₁, hmom₁, hineq₁⟩
  rcases h₂ with ⟨S₂, hsupp₂, hnn₂, hmom₂, hineq₂⟩
  refine ⟨S₁ ∪ S₂, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, not_or] at hx
    rw [hsupp₁ x hx.1, hsupp₂ x hx.2, add_zero]
  · intro x
    exact add_nonneg (hnn₁ x) (hnn₂ x)
  · have hm₁ : ∑ x ∈ S₁ ∪ S₂, x * f₁ x = ∑ x ∈ S₁, x * f₁ x :=
      sum_subset_of_support Finset.subset_union_left hsupp₁ (fun x hx => by simp [hx])
    have hm₂ : ∑ x ∈ S₁ ∪ S₂, x * f₂ x = ∑ x ∈ S₂, x * f₂ x :=
      sum_subset_of_support Finset.subset_union_right hsupp₂ (fun x hx => by simp [hx])
    calc ∑ x ∈ S₁ ∪ S₂, x * (f₁ x + f₂ x)
        = (∑ x ∈ S₁ ∪ S₂, x * f₁ x) + (∑ x ∈ S₁ ∪ S₂, x * f₂ x) := by
          simp_rw [mul_add]; exact Finset.sum_add_distrib
      _ = 0 := by rw [hm₁, hm₂, hmom₁, hmom₂, add_zero]
  · intro t
    simp only [Finset.sum_filter] at hineq₁ hineq₂ ⊢
    have hl₁ : ∑ x ∈ S₁ ∪ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * f₁ x else 0) =
        ∑ x ∈ S₁, (if x < 0 ∧ x ≤ t - D then (-x) * f₁ x else 0) :=
      sum_subset_of_support Finset.subset_union_left hsupp₁ (fun x hx => by simp [hx])
    have hl₂ : ∑ x ∈ S₁ ∪ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * f₂ x else 0) =
        ∑ x ∈ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * f₂ x else 0) :=
      sum_subset_of_support Finset.subset_union_right hsupp₂ (fun x hx => by simp [hx])
    have hr₁ : ∑ y ∈ S₁ ∪ S₂, (if 0 < y ∧ y ≤ t then y * f₁ y else 0) =
        ∑ y ∈ S₁, (if 0 < y ∧ y ≤ t then y * f₁ y else 0) :=
      sum_subset_of_support Finset.subset_union_left hsupp₁ (fun y hy => by simp [hy])
    have hr₂ : ∑ y ∈ S₁ ∪ S₂, (if 0 < y ∧ y ≤ t then y * f₂ y else 0) =
        ∑ y ∈ S₂, (if 0 < y ∧ y ≤ t then y * f₂ y else 0) :=
      sum_subset_of_support Finset.subset_union_right hsupp₂ (fun y hy => by simp [hy])
    have hL : ∑ x ∈ S₁ ∪ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * (f₁ x + f₂ x) else 0) =
        (∑ x ∈ S₁ ∪ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * f₁ x else 0)) +
        (∑ x ∈ S₁ ∪ S₂, (if x < 0 ∧ x ≤ t - D then (-x) * f₂ x else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hR : ∑ y ∈ S₁ ∪ S₂, (if 0 < y ∧ y ≤ t then y * (f₁ y + f₂ y) else 0) =
        (∑ y ∈ S₁ ∪ S₂, (if 0 < y ∧ y ≤ t then y * f₁ y else 0)) +
        (∑ y ∈ S₁ ∪ S₂, (if 0 < y ∧ y ≤ t then y * f₂ y else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hL, hR, hl₁, hl₂, hr₁, hr₂]
    exact add_le_add (hineq₁ t) (hineq₂ t)

private lemma inFD_imp_criterion {D : ℝ} (hD : 0 < D) :
    ∀ (n : ℕ) (fs : Fin n → ℝ → ℝ), (∀ i, IsDBasic D (fs i)) →
      ∃ S : Finset ℝ,
        (∀ x, x ∉ S → (∑ i, fs i x) = 0) ∧
        (∀ x, 0 ≤ ∑ i, fs i x) ∧
        (∑ x ∈ S, x * (∑ i, fs i x) = 0) ∧
        (∀ t : ℝ,
          ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * (∑ i, fs i x) ≤
          ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * (∑ i, fs i y)) := by
  intro n
  induction n with
  | zero =>
    intro fs _
    refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ n ih =>
    intro fs hfs
    have h0 := isDBasic_criterion (hfs 0)
    have hrest := ih (fun i => fs i.succ) (fun i => hfs i.succ)
    have hsum := criterion_add h0 hrest
    convert hsum using 2 with S
    simp only [Fin.sum_univ_succ]

private lemma criterion_imp_inFD_aux {D : ℝ} (hD : 0 < D) :
    ∀ k : ℕ, ∀ (f : ℝ → ℝ) (S : Finset ℝ),
      (∀ x, x ∉ S → f x = 0) →
      (∀ x, 0 ≤ f x) →
      (∑ x ∈ S, x * f x = 0) →
      (∀ t : ℝ,
        ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f x ≤
        ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f y) →
      (S.filter (fun x => x ≠ 0 ∧ 0 < f x)).card ≤ k →
      InFD D f := by
  intro k
  induction k with
  | zero =>
    intro f S hsupp hnn _ _ hcard
    have hempty : S.filter (fun x => x ≠ 0 ∧ 0 < f x) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    apply inFD_of_isDBasic
    refine ⟨0, 0, f 0, f 0, hnn 0, hnn 0, by simpa using hD.le, by ring, rfl, rfl, ?_⟩
    intro x hx _
    by_cases hxS : x ∈ S
    · by_contra hfx
      have hpos : 0 < f x := lt_of_le_of_ne (hnn x) (Ne.symm hfx)
      have hmem : x ∈ S.filter (fun x => x ≠ 0 ∧ 0 < f x) :=
        Finset.mem_filter.mpr ⟨hxS, hx, hpos⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · exact hsupp x hxS
  | succ k ih =>
    intro f S hsupp hnn hmom hineq hcard
    let A := S.filter (fun x => x < 0 ∧ 0 < f x)
    let B := S.filter (fun y => 0 < y ∧ 0 < f y)
    by_cases hA : A.Nonempty
    · have hB : B.Nonempty := by
        by_contra hBne
        rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hnonneg : ∀ x ∈ S, 0 ≤ (-x) * f x := by
          intro x hxS
          rcases lt_trichotomy x 0 with hx | hx | hx
          · exact mul_nonneg (by linarith) (hnn x)
          · subst hx; simp
          · have hfx : f x = 0 := by
              by_contra hne
              have hmem : x ∈ B :=
                Finset.mem_filter.mpr ⟨hxS, hx, lt_of_le_of_ne (hnn x) (Ne.symm hne)⟩
              rw [hBne] at hmem
              exact Finset.notMem_empty x hmem
            simp [hfx]
        have hsum0 : ∑ x ∈ S, (-x) * f x = 0 := by
          have : ∑ x ∈ S, (-x) * f x = -(∑ x ∈ S, x * f x) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hmom, neg_zero]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
        rcases hA with ⟨a, ha⟩
        simp only [A, Finset.mem_filter] at ha
        have ha0 := hall a ha.1
        nlinarith [ha.2.1, ha.2.2]
      let x₀ := A.min' hA
      let y₀ := B.min' hB
      have hx₀_mem : x₀ ∈ A := Finset.min'_mem A hA
      have hy₀_mem : y₀ ∈ B := Finset.min'_mem B hB
      have hx₀_S : x₀ ∈ S := (Finset.mem_filter.mp hx₀_mem).1
      have hx₀_neg : x₀ < 0 := (Finset.mem_filter.mp hx₀_mem).2.1
      have hfx₀_pos : 0 < f x₀ := (Finset.mem_filter.mp hx₀_mem).2.2
      have hy₀_S : y₀ ∈ S := (Finset.mem_filter.mp hy₀_mem).1
      have hy₀_pos : 0 < y₀ := (Finset.mem_filter.mp hy₀_mem).2.1
      have hfy₀_pos : 0 < f y₀ := (Finset.mem_filter.mp hy₀_mem).2.2
      have hxy_ne : x₀ ≠ y₀ := ne_of_lt (hx₀_neg.trans hy₀_pos)
      have hy₀_le : y₀ ≤ x₀ + D := by
        have ht := hineq (x₀ + D)
        have hlhs_pos : 0 < ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ (x₀ + D) - D), (-x) * f x := by
          have hx₀_in : x₀ ∈ S.filter (fun x => x < 0 ∧ x ≤ (x₀ + D) - D) :=
            Finset.mem_filter.mpr ⟨hx₀_S, hx₀_neg, by linarith⟩
          calc 0 < (-x₀) * f x₀ := mul_pos (by linarith) hfx₀_pos
            _ ≤ ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ (x₀ + D) - D), (-x) * f x :=
              Finset.single_le_sum (f := fun x => (-x) * f x) (fun x hx => by
                have := (Finset.mem_filter.mp hx).2.1
                exact mul_nonneg (by linarith) (hnn x)) hx₀_in
        have hrhs_pos : 0 < ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ x₀ + D), y * f y :=
          lt_of_lt_of_le hlhs_pos ht
        have hex : ∃ y ∈ S.filter (fun y => 0 < y ∧ y ≤ x₀ + D), 0 < y * f y := by
          by_contra hall
          push Not at hall
          have hle0 : ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ x₀ + D), y * f y ≤ 0 :=
            Finset.sum_nonpos hall
          linarith
        rcases hex with ⟨y, hyF, hypos⟩
        have hyF' := Finset.mem_filter.mp hyF
        have hfy : 0 < f y := by nlinarith [hyF'.2.1]
        have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hyF'.1, hyF'.2.1, hfy⟩
        exact le_trans (Finset.min'_le B y hyB) hyF'.2.2
      let w : ℝ := min ((-x₀) * f x₀) (y₀ * f y₀)
      have hw_pos : 0 < w := lt_min (mul_pos (by linarith) hfx₀_pos) (mul_pos hy₀_pos hfy₀_pos)
      have hw_le1 : w ≤ (-x₀) * f x₀ := min_le_left _ _
      have hw_le2 : w ≤ y₀ * f y₀ := min_le_right _ _
      let p₁ : ℝ := w / (-x₀)
      let p₂ : ℝ := w / y₀
      let g : ℝ → ℝ := fun x => if x = x₀ then p₁ else if x = y₀ then p₂ else 0
      have hg_nonneg : ∀ x, 0 ≤ g x := by
        intro x
        simp only [g]
        split_ifs
        · exact div_nonneg hw_pos.le (by linarith)
        · exact div_nonneg hw_pos.le hy₀_pos.le
        · exact le_rfl
      have hg_basic : IsDBasic D g := by
        refine ⟨x₀, y₀, p₁, p₂, div_nonneg hw_pos.le (by linarith), div_nonneg hw_pos.le hy₀_pos.le,
          ?_, ?_, ?_, ?_, ?_⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hx0ne : x₀ ≠ 0 := ne_of_lt hx₀_neg
          have hy0ne : y₀ ≠ 0 := ne_of_gt hy₀_pos
          dsimp only [p₁, p₂]
          field_simp
          ring
        · simp [g]
        · simp [g, hxy_ne.symm]
        · intro x hx1 hx2
          simp [g, hx1, hx2]
      let f' : ℝ → ℝ := fun x => f x - g x
      have hf'_supp : ∀ x, x ∉ S → f' x = 0 := by
        intro x hxS
        have hx1 : x ≠ x₀ := fun h => hxS (h ▸ hx₀_S)
        have hx2 : x ≠ y₀ := fun h => hxS (h ▸ hy₀_S)
        simp [f', g, hx1, hx2, hsupp x hxS]
      have hf'_nn : ∀ x, 0 ≤ f' x := by
        intro x
        simp only [f', g]
        split_ifs with h1 h2
        · subst h1
          have : w / (-x₀) ≤ f x₀ := (div_le_iff₀ (by linarith : 0 < -x₀)).mpr (by nlinarith)
          dsimp only [p₁]
          linarith
        · subst h2
          have : w / y₀ ≤ f y₀ := (div_le_iff₀ hy₀_pos).mpr (by nlinarith)
          dsimp only [p₂]
          linarith
        · linarith [hnn x]
      have hg_mom : ∑ x ∈ S, x * g x = 0 := by
        have hpair : ∑ x ∈ S, x * g x = ∑ x ∈ ({x₀, y₀} : Finset ℝ), x * g x := by
          refine sum_subset_of_support (f := g) (h := fun x => x * g x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [g, hx.1, hx.2]
          · intro x hx; rw [hx, mul_zero]
        rw [hpair, Finset.sum_pair hxy_ne]
        simp only [g, ite_true, if_neg hxy_ne.symm, p₁, p₂]
        have hx0ne : x₀ ≠ 0 := ne_of_lt hx₀_neg
        have hy0ne : y₀ ≠ 0 := ne_of_gt hy₀_pos
        field_simp
        ring
      have hf'_mom : ∑ x ∈ S, x * f' x = 0 := by
        calc ∑ x ∈ S, x * f' x
            = (∑ x ∈ S, x * f x) - (∑ x ∈ S, x * g x) := by
              simp only [f', mul_sub]
              rw [Finset.sum_sub_distrib]
          _ = 0 := by rw [hmom, hg_mom, sub_zero]
      have hf'_ineq : ∀ t : ℝ,
          ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f' x ≤
          ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f' y := by
        intro t
        by_cases ht : t < x₀ + D
        · have hlhs0 : ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f' x = 0 := by
            apply Finset.sum_eq_zero
            intro x hxF
            have hxF' := Finset.mem_filter.mp hxF
            have hxlt : x < x₀ := by linarith [hxF'.2.2]
            have hfx0 : f x = 0 := by
              by_contra hne
              have hxA : x ∈ A := Finset.mem_filter.mpr
                ⟨hxF'.1, hxF'.2.1, lt_of_le_of_ne (hnn x) (Ne.symm hne)⟩
              have := Finset.min'_le A x hxA
              linarith
            have hfx'0 : f' x = 0 := by
              have hle : f' x ≤ f x := sub_le_self (f x) (hg_nonneg x)
              linarith [hf'_nn x]
            simp [hfx'0]
          rw [hlhs0]
          exact Finset.sum_nonneg fun y hyF =>
            mul_nonneg (Finset.mem_filter.mp hyF).2.1.le (hf'_nn y)
        · push Not at ht
          have hx₀_in : x₀ ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D) :=
            Finset.mem_filter.mpr ⟨hx₀_S, hx₀_neg, by linarith⟩
          have hy₀_in : y₀ ∈ S.filter (fun y => 0 < y ∧ y ≤ t) :=
            Finset.mem_filter.mpr ⟨hy₀_S, hy₀_pos, by linarith⟩
          have hgL : ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * g x = w := by
            rw [Finset.sum_eq_single x₀]
            · simp only [g, ite_true, p₁]
              exact mul_div_cancel₀ w (by linarith : -x₀ ≠ 0)
            · intro x hxF hxne
              have hxneg := (Finset.mem_filter.mp hxF).2.1
              have hxyne : x ≠ y₀ := ne_of_lt (hxneg.trans hy₀_pos)
              simp [g, hxne, hxyne]
            · intro hnot; exact absurd hx₀_in hnot
          have hgR : ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * g y = w := by
            rw [Finset.sum_eq_single y₀]
            · simp only [g, if_neg hxy_ne.symm, ite_true, p₂]
              exact mul_div_cancel₀ w (by linarith : y₀ ≠ 0)
            · intro y hyF hyne
              have hypos := (Finset.mem_filter.mp hyF).2.1
              have hyxne : y ≠ x₀ := ne_of_gt (hx₀_neg.trans hypos)
              simp [g, hyxne, hyne]
            · intro hnot; exact absurd hy₀_in hnot
          have hL : ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f' x =
              (∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f x) - w := by
            rw [← hgL, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by simp [f', mul_sub]
          have hR : ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f' y =
              (∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f y) - w := by
            rw [← hgR, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => by simp [f', mul_sub]
          rw [hL, hR]
          linarith [hineq t]
      have hcard' : (S.filter (fun x => x ≠ 0 ∧ 0 < f' x)).card ≤ k := by
        have hsub : S.filter (fun x => x ≠ 0 ∧ 0 < f' x) ⊂ S.filter (fun x => x ≠ 0 ∧ 0 < f x) := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases min_choice ((-x₀) * f x₀) (y₀ * f y₀) with hmin | hmin
            · refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀_S, ne_of_lt hx₀_neg, hfx₀_pos⟩, ?_⟩
              simp only [Finset.mem_filter, not_and, not_lt]
              intro _ _
              have hx0ne : x₀ ≠ 0 := ne_of_lt hx₀_neg
              have : f' x₀ = 0 := by
                simp only [f', g, ite_true, p₁, w, hmin]
                field_simp
                ring
              linarith
            · refine ⟨y₀, Finset.mem_filter.mpr ⟨hy₀_S, ne_of_gt hy₀_pos, hfy₀_pos⟩, ?_⟩
              simp only [Finset.mem_filter, not_and, not_lt]
              intro _ _
              have hy0ne : y₀ ≠ 0 := by linarith
              have : f' y₀ = 0 := by
                simp only [f', g, if_neg hxy_ne.symm, ite_true, p₂, w, hmin]
                field_simp
                ring
              linarith
          · intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 (sub_le_self (f x) (hg_nonneg x))⟩
        have hlt := Finset.card_lt_card hsub
        omega
      have hrec : InFD D f' := ih f' S hf'_supp hf'_nn hf'_mom hf'_ineq hcard'
      have hcons := inFD_cons hg_basic hrec
      have heq : (fun x => g x + f' x) = f := by
        funext x; simp [f']
      rwa [heq] at hcons
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hnonneg : ∀ x ∈ S, 0 ≤ x * f x := by
        intro x hxS
        rcases lt_trichotomy x 0 with hx | hx | hx
        · have hfx : f x = 0 := by
            by_contra hne
            have hmem : x ∈ A :=
              Finset.mem_filter.mpr ⟨hxS, hx, lt_of_le_of_ne (hnn x) (Ne.symm hne)⟩
            rw [hA] at hmem
            exact Finset.notMem_empty x hmem
          simp [hfx]
        · subst hx; simp
        · exact mul_nonneg hx.le (hnn x)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmom
      apply inFD_of_isDBasic
      refine ⟨0, 0, f 0, f 0, hnn 0, hnn 0, by simpa using hD.le, by ring, rfl, rfl, ?_⟩
      intro x hx _
      by_cases hxS : x ∈ S
      · have hx0 := hall x hxS
        exact (mul_eq_zero.mp hx0).resolve_left hx
      · exact hsupp x hxS

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_207274.main := by
  intro D hD f
  constructor
  · rintro ⟨n, fs, hfs, hsum⟩
    have hcrit := inFD_imp_criterion hD n fs hfs
    have hfeq : f = fun x => ∑ i, fs i x := funext hsum
    rw [hfeq]
    exact hcrit
  · rintro ⟨S, hsupp, hnn, hmom, hineq⟩
    exact criterion_imp_inFD_aux hD (S.filter (fun x => x ≠ 0 ∧ 0 < f x)).card
      f S hsupp hnn hmom hineq le_rfl
