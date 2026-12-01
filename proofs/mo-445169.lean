import OMAStatements.S_mo_445169

open OMA.S_mo_445169

namespace OMA.P_mo_445169

private lemma pd_comm (p q : Plane) : pd p q = pd q p := by
  simp only [pd]
  have : (p.1 - q.1) * (p.2 - q.2) = (q.1 - p.1) * (q.2 - p.2) := by ring
  rw [this]

private lemma pd_swap (p q : Plane) : pd p.swap q.swap = pd p q := by
  simp only [pd, Prod.fst_swap, Prod.snd_swap, mul_comm]

private lemma pd_eq_zero_iff (p q : Plane) :
    pd p q = 0 ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  simp [pd, sub_eq_zero]

private lemma pcont_comp_swap {f : Plane → Plane} (hf : PCont f) :
    PCont (Prod.swap ∘ f) := by
  intro p ε hε
  obtain ⟨δ, hδ, h⟩ := hf p ε hε
  exact ⟨δ, hδ, fun q hq => by simpa [pd_swap] using h q hq⟩

private lemma pcont_swap_comp {f : Plane → Plane} (hf : PCont f) :
    PCont (f ∘ Prod.swap) := by
  intro p ε hε
  obtain ⟨δ, hδ, h⟩ := hf p.swap ε hε
  refine ⟨δ, hδ, fun q hq => h q.swap ?_⟩
  simpa [pd_swap] using hq

private lemma radial_symm {g : ℝ ≃ ℝ} (hg : Radial g) : Radial g.symm := by
  intro u
  obtain ⟨c, C, hc, hC, h⟩ := hg (g.symm u)
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun v => ?_⟩
  have hgv := h (g.symm v)
  simp only [Equiv.apply_symm_apply] at hgv
  constructor
  · rw [inv_mul_le_iff₀ hC]
    exact hgv.2
  · rw [le_inv_mul_iff₀ hc]
    exact hgv.1

private lemma pcont_of_prod {g h : ℝ → ℝ} (hg : Radial g) (hh : Radial h) :
    PCont (fun p : Plane => (g p.1, h p.2)) := by
  intro p ε hε
  obtain ⟨c₁, C₁, _, hC₁, hg'⟩ := hg p.1
  obtain ⟨c₂, C₂, _, hC₂, hh'⟩ := hh p.2
  have hC : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  refine ⟨ε / (C₁ * C₂), div_pos hε hC, fun q hq => ?_⟩
  simp only [pd, abs_mul] at hq ⊢
  have h1 : |g p.1 - g q.1| ≤ C₁ * |p.1 - q.1| := (hg' q.1).2
  have h2 : |h p.2 - h q.2| ≤ C₂ * |p.2 - q.2| := (hh' q.2).2
  have hmul : |g p.1 - g q.1| * |h p.2 - h q.2| ≤ (C₁ * C₂) * (|p.1 - q.1| * |p.2 - q.2|) := by
    calc |g p.1 - g q.1| * |h p.2 - h q.2|
        ≤ (C₁ * |p.1 - q.1|) * (C₂ * |p.2 - q.2|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁.le (abs_nonneg _))
      _ = (C₁ * C₂) * (|p.1 - q.1| * |p.2 - q.2|) := by ring
  have hlt : (C₁ * C₂) * (|p.1 - q.1| * |p.2 - q.2|) < ε := by
    rwa [lt_div_iff₀' hC] at hq
  exact hmul.trans_lt hlt

private lemma pd_zero_of_pcont {f : Plane → Plane} (hf : PCont f) {p q : Plane}
    (hpq : pd p q = 0) : pd (f p) (f q) = 0 := by
  have hnonneg : 0 ≤ pd (f p) (f q) := abs_nonneg _
  by_contra hne
  have hpos : 0 < pd (f p) (f q) := lt_of_le_of_ne hnonneg (Ne.symm hne)
  obtain ⟨δ, hδ, h⟩ := hf p (pd (f p) (f q)) hpos
  have := h q (by rw [hpq]; exact hδ)
  exact lt_irrefl _ this

private lemma null_iff_of_pcont {f : Plane ≃ Plane} (hf : PCont f) (hfs : PCont f.symm)
    (p q : Plane) :
    (p.1 = q.1 ∨ p.2 = q.2) ↔ ((f p).1 = (f q).1 ∨ (f p).2 = (f q).2) := by
  rw [← pd_eq_zero_iff, ← pd_eq_zero_iff]
  constructor
  · exact pd_zero_of_pcont hf
  · intro h
    have := pd_zero_of_pcont hfs h
    simpa using this

private lemma line_image_of_pcont {f : Plane ≃ Plane} (hf : PCont f) (hfs : PCont f.symm)
    {p q : Plane} (hne : p ≠ q) (hrel : p.1 = q.1 ∨ p.2 = q.2) :
    (∀ r : Plane, (r.1 = p.1 ∨ r.2 = p.2) ∧ (r.1 = q.1 ∨ r.2 = q.2) →
      (f r).1 = (f p).1) ∨
    (∀ r : Plane, (r.1 = p.1 ∨ r.2 = p.2) ∧ (r.1 = q.1 ∨ r.2 = q.2) →
      (f r).2 = (f p).2) := by
  have hfne : f p ≠ f q := f.injective.ne hne
  have hfrel : (f p).1 = (f q).1 ∨ (f p).2 = (f q).2 := (null_iff_of_pcont hf hfs p q).mp hrel
  rcases hfrel with h1 | h2
  · left
    have h2ne : (f p).2 ≠ (f q).2 := fun h2 => hfne (Prod.ext h1 h2)
    intro r ⟨hrp, hrq⟩
    have hfrp : (f r).1 = (f p).1 ∨ (f r).2 = (f p).2 := (null_iff_of_pcont hf hfs r p).mp hrp
    have hfrq : (f r).1 = (f q).1 ∨ (f r).2 = (f q).2 := (null_iff_of_pcont hf hfs r q).mp hrq
    rcases hfrp with h | h
    · exact h
    · rcases hfrq with h' | h'
      · exact h'.trans h1.symm
      · exfalso; exact h2ne (h.symm.trans h')
  · right
    have h1ne : (f p).1 ≠ (f q).1 := fun h1 => hfne (Prod.ext h1 h2)
    intro r ⟨hrp, hrq⟩
    have hfrp : (f r).1 = (f p).1 ∨ (f r).2 = (f p).2 := (null_iff_of_pcont hf hfs r p).mp hrp
    have hfrq : (f r).1 = (f q).1 ∨ (f r).2 = (f q).2 := (null_iff_of_pcont hf hfs r q).mp hrq
    rcases hfrp with h | h
    · rcases hfrq with h' | h'
      · exfalso; exact h1ne (h.symm.trans h')
      · exact h'.trans h2.symm
    · exact h

private lemma split_coords_of_horiz_horiz {f : Plane ≃ Plane} (hf : PCont f) (hfs : PCont f.symm)
    (hH0 : ∀ x : ℝ, (f (x, 0)).2 = (f (0, 0)).2) :
    ∃ g h : ℝ ≃ ℝ, ∀ p : Plane, f p = (g p.1, h p.2) := by
  have hvert : ∀ x y : ℝ, (f (x, y)).1 = (f (x, 0)).1 := by
    intro x y
    have hline := line_image_of_pcont hf hfs (p := (x, 0)) (q := (x, 1))
      (by intro heq; norm_num at heq) (Or.inl rfl)
    rcases hline with h1 | h2
    · exact h1 (x, y) ⟨Or.inl rfl, Or.inl rfl⟩
    · exfalso
      have h1_2 : (f (x, 1)).2 = (f (x, 0)).2 := h2 (x, 1) ⟨Or.inl rfl, Or.inl rfl⟩
      have h0_2 : (f (x, 0)).2 = (f (0, 0)).2 := hH0 x
      -- Every point on V_x has snd = (f (0, 0)).2, and every point on H_0 has snd = (f (0, 0)).2.
      -- Pick a point r = (x', 0) with f r = f (x, 1)? Wait: f (x, 1) is ~ to both (0, 0) and (1, 0)!
      have hrel0 : (f (x, 1)).1 = (f (0, 0)).1 ∨ (f (x, 1)).2 = (f (0, 0)).2 :=
        Or.inr (h1_2.trans h0_2)
      have hrel1 : (f (x, 1)).1 = (f (1, 0)).1 ∨ (f (x, 1)).2 = (f (1, 0)).2 :=
        Or.inr (h1_2.trans (h0_2.trans (hH0 1).symm))
      have hrel2 : (f (x, 1)).1 = (f (2, 0)).1 ∨ (f (x, 1)).2 = (f (2, 0)).2 :=
        Or.inr (h1_2.trans (h0_2.trans (hH0 2).symm))
      have h0 := (null_iff_of_pcont hf hfs (x, 1) (0, 0)).mpr hrel0
      have h1 := (null_iff_of_pcont hf hfs (x, 1) (1, 0)).mpr hrel1
      have h2' := (null_iff_of_pcont hf hfs (x, 1) (2, 0)).mpr hrel2
      simp only at h0 h1 h2'
      rcases h0 with hx0 | h10
      · rcases h1 with hx1 | h10'
        · linarith
        · norm_num at h10'
      · norm_num at h10
  have hhoriz : ∀ x y : ℝ, (f (x, y)).2 = (f (0, y)).2 := by
    intro x y
    have hline := line_image_of_pcont hf hfs (p := (0, y)) (q := (1, y))
      (by intro heq; norm_num at heq) (Or.inr rfl)
    rcases hline with h1 | h2
    · exfalso
      have h1_1 : (f (1, y)).1 = (f (0, y)).1 := h1 (1, y) ⟨Or.inr rfl, Or.inr rfl⟩
      have h0_1 : (f (0, y)).1 = (f (0, 0)).1 := hvert 0 y
      have hrel0 : (f (1, y)).1 = (f (0, 0)).1 ∨ (f (1, y)).2 = (f (0, 0)).2 :=
        Or.inl (h1_1.trans h0_1)
      have hrel1 : (f (1, y)).1 = (f (0, 1)).1 ∨ (f (1, y)).2 = (f (0, 1)).2 :=
        Or.inl (h1_1.trans (h0_1.trans (hvert 0 1).symm))
      have h0 := (null_iff_of_pcont hf hfs (1, y) (0, 0)).mpr hrel0
      have h1' := (null_iff_of_pcont hf hfs (1, y) (0, 1)).mpr hrel1
      simp only at h0 h1'
      rcases h0 with h10 | hy0
      · norm_num at h10
      · rcases h1' with h10' | hy1
        · norm_num at h10'
        · linarith
    · exact h2 (x, y) ⟨Or.inr rfl, Or.inr rfl⟩
  let g0 : ℝ → ℝ := fun x => (f (x, 0)).1
  let h0 : ℝ → ℝ := fun y => (f (0, y)).2
  have hf_eq : ∀ p : Plane, f p = (g0 p.1, h0 p.2) := fun p =>
    Prod.ext (hvert p.1 p.2) (hhoriz p.1 p.2)
  have hg_bij : Function.Bijective g0 := by
    constructor
    · intro x₁ x₂ hgx
      have : f (x₁, 0) = f (x₂, 0) := by rw [hf_eq, hf_eq, hgx]
      exact congrArg Prod.fst (f.injective this)
    · intro u
      refine ⟨(f.symm (u, 0)).1, ?_⟩
      have := hf_eq (f.symm (u, 0))
      rw [Equiv.apply_symm_apply] at this
      exact (congrArg Prod.fst this).symm
  have hh_bij : Function.Bijective h0 := by
    constructor
    · intro y₁ y₂ hhy
      have : f (0, y₁) = f (0, y₂) := by rw [hf_eq, hf_eq, hhy]
      exact congrArg Prod.snd (f.injective this)
    · intro v
      refine ⟨(f.symm (0, v)).2, ?_⟩
      have := hf_eq (f.symm (0, v))
      rw [Equiv.apply_symm_apply] at this
      exact (congrArg Prod.snd this).symm
  exact ⟨Equiv.ofBijective g0 hg_bij, Equiv.ofBijective h0 hh_bij, hf_eq⟩

private lemma split_coords {f : Plane ≃ Plane} (hf : PCont f) (hfs : PCont f.symm) :
    ∃ g h : ℝ ≃ ℝ,
      (∀ p : Plane, f p = (g p.1, h p.2)) ∨ (∀ p : Plane, f p = (h p.2, g p.1)) := by
  have hline := line_image_of_pcont hf hfs (p := (0, 0)) (q := (1, 0))
    (by intro heq; norm_num at heq) (Or.inr rfl)
  rcases hline with h1 | h2
  · let f' : Plane ≃ Plane := f.trans (Equiv.prodComm ℝ ℝ)
    have hf' : PCont f' := pcont_comp_swap hf
    have hfs' : PCont f'.symm := pcont_swap_comp hfs
    have hH0 : ∀ x : ℝ, (f' (x, 0)).2 = (f' (0, 0)).2 := fun x =>
      h1 (x, 0) ⟨Or.inr rfl, Or.inr rfl⟩
    obtain ⟨g, h, hEq⟩ := split_coords_of_horiz_horiz hf' hfs' hH0
    refine ⟨g, h, Or.inr fun p => ?_⟩
    have hp := hEq p
    have hp' : (f p).swap = (g p.1, h p.2) := hp
    have := congrArg Prod.swap hp'
    simpa using this
  · have hH0 : ∀ x : ℝ, (f (x, 0)).2 = (f (0, 0)).2 := fun x =>
      h2 (x, 0) ⟨Or.inr rfl, Or.inr rfl⟩
    obtain ⟨g, h, hEq⟩ := split_coords_of_horiz_horiz hf hfs hH0
    exact ⟨g, h, Or.inl hEq⟩

private lemma continuous_snd_of_pcont {g h : ℝ → ℝ} (hg_inj : Function.Injective g)
    (hf : PCont (fun p : Plane => (g p.1, h p.2))) : Continuous h := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  have hne : g 0 ≠ g 1 := hg_inj.ne (by norm_num)
  have hM : 0 < |g 0 - g 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hP⟩ := hf (0, y₀) (ε * |g 0 - g 1|) (mul_pos hε hM)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hpd : pd (0, y₀) (1, y) < δ := by
    simpa [pd, abs_mul, abs_sub_comm] using hy
  have hout := hP (1, y) hpd
  simp only [pd, abs_mul] at hout
  rw [abs_sub_comm (h y) (h y₀)]
  nlinarith

private lemma strictMono_le_zero_of_liminf_zero {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hmono : StrictMono φ)
    (hsmall : ∀ η > 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ r₀ > 0,
      ∃ r, 0 < r ∧ r ≤ r₀ ∧ φ (y + r) - φ y ≤ η * r) : False := by
  have hpos : 0 < φ 1 - φ 0 := sub_pos.mpr (hmono zero_lt_one)
  let η : ℝ := (φ 1 - φ 0) / 2
  have hη : 0 < η := half_pos hpos
  let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ φ t - φ 0 ≤ η * t}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp
  have hSclosed : IsClosed S := by
    refine isClosed_Icc.inter ?_
    exact isClosed_le (hcont.sub continuous_const) (continuous_const.mul continuous_id)
  have hSbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let b : ℝ := sSup S
  have hbS : b ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hSbdd
  have hb1 : b = 1 := by
    by_contra hne
    have hlt : b < 1 := lt_of_le_of_ne hbS.1.2 hne
    obtain ⟨r, hrpos, hrle, hstep⟩ := hsmall η hη b hbS.1 (1 - b) (sub_pos.mpr hlt)
    have hbrS : b + r ∈ S := by
      refine ⟨⟨by linarith [hbS.1.1], by linarith⟩, ?_⟩
      linarith [hbS.2, hstep]
    have hle : b + r ≤ b := le_csSup hSbdd hbrS
    linarith
  have h1S : (1 : ℝ) ∈ S := hb1 ▸ hbS
  have h1le : φ 1 - φ 0 ≤ η * 1 := h1S.2
  dsimp [η] at h1le
  linarith

private lemma upper_bound_large {g h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_inj : Function.Injective h)
    (hf : PCont (fun p : Plane => (g p.1, h p.2))) (x₀ : ℝ) :
    ∃ C > 0, ∃ R > 0, ∀ x : ℝ, R ≤ |x - x₀| → |g x - g x₀| ≤ C * |x - x₀| := by
  by_contra hno
  push Not at hno
  have hsmall_h : ∀ η > 0, ∀ y₀ : ℝ, ∀ r₀ > 0,
      ∃ r, 0 < r ∧ r ≤ r₀ ∧ |h (y₀ + r) - h y₀| ≤ η * r := by
    intro η hη y₀ r₀ hr₀
    obtain ⟨δ, hδ, hP⟩ := hf (x₀, y₀) 1 zero_lt_one
    let C : ℝ := 2 / (δ * η)
    let R : ℝ := max 1 (δ / (2 * r₀))
    have hC : 0 < C := div_pos (by norm_num) (mul_pos hδ hη)
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨x, hxR, hgx⟩ := hno C hC R hR
    have hx1 : 1 ≤ |x - x₀| := (le_max_left _ _).trans hxR
    have hxpos : 0 < |x - x₀| := lt_of_lt_of_le zero_lt_one hx1
    let r : ℝ := δ / (2 * |x - x₀|)
    have hrpos : 0 < r := div_pos hδ (by positivity)
    have hrle : r ≤ r₀ := by
      have hx2 : δ / (2 * r₀) ≤ |x - x₀| := (le_max_right _ _).trans hxR
      have h1 : δ ≤ |x - x₀| * (2 * r₀) := (div_le_iff₀ (by positivity)).mp hx2
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpd : pd (x₀, y₀) (x, y₀ + r) < δ := by
      simp only [pd, abs_mul]
      have h1 : |x₀ - x| = |x - x₀| := abs_sub_comm x₀ x
      have h2 : |y₀ - (y₀ + r)| = r := by
        rw [show y₀ - (y₀ + r) = -r by ring, abs_neg, abs_of_pos hrpos]
      rw [h1, h2]
      dsimp [r]
      have hmul : |x - x₀| * (δ / (2 * |x - x₀|)) = δ / 2 := by
        field_simp [hxpos.ne']
      linarith
    have hout := hP (x, y₀ + r) hpd
    simp only [pd, abs_mul] at hout
    rw [abs_sub_comm (g x₀) (g x), abs_sub_comm (h y₀) (h (y₀ + r))] at hout
    have hprod_eq : C * |x - x₀| * (η * r) = 1 := by
      dsimp [C, r]
      field_simp [hδ.ne', hη.ne', hxpos.ne']
    have hle : |h (y₀ + r) - h y₀| ≤ η * r := by
      by_contra hgt
      push Not at hgt
      have h1 : C * |x - x₀| * (η * r) < |g x - g x₀| * |h (y₀ + r) - h y₀| :=
        mul_lt_mul'' hgx hgt (mul_nonneg hC.le (abs_nonneg _)) (mul_nonneg hη.le hrpos.le)
      linarith
    exact ⟨r, hrpos, hrle, hle⟩
  rcases hh_cont.strictMono_of_inj hh_inj with hmono | hanti
  · refine strictMono_le_zero_of_liminf_zero hh_cont hmono ?_
    intro η hη y _ r₀ hr₀
    obtain ⟨r, hrpos, hrle, hstep⟩ := hsmall_h η hη y r₀ hr₀
    refine ⟨r, hrpos, hrle, ?_⟩
    have hnonneg : 0 ≤ h (y + r) - h y := sub_nonneg.mpr (hmono (by linarith)).le
    rwa [abs_of_nonneg hnonneg] at hstep
  · refine strictMono_le_zero_of_liminf_zero hh_cont.neg hanti.neg ?_
    intro η hη y _ r₀ hr₀
    obtain ⟨r, hrpos, hrle, hstep⟩ := hsmall_h η hη y r₀ hr₀
    refine ⟨r, hrpos, hrle, ?_⟩
    have hnonneg : 0 ≤ (-h (y + r)) - (-h y) := by
      have := hanti (show y < y + r by linarith)
      linarith
    have habs : |h (y + r) - h y| = (-h (y + r)) - (-h y) := by
      rw [← abs_neg]
      have : -(h (y + r) - h y) = (-h (y + r)) - (-h y) := by ring
      rw [this, abs_of_nonneg hnonneg]
    change (-h (y + r)) - (-h y) ≤ η * r
    linarith

private lemma upper_bound_global {g h : ℝ ≃ ℝ}
    (hf : PCont (fun p : Plane => (g p.1, h p.2)))
    (hfs : PCont (fun p : Plane => (g.symm p.1, h.symm p.2)))
    (x₀ : ℝ) :
    ∃ C > 0, ∀ x : ℝ, |g x - g x₀| ≤ C * |x - x₀| := by
  have hg_cont : Continuous g := by
    have hf' : PCont (fun p : Plane => (h p.1, g p.2)) :=
      pcont_comp_swap (pcont_swap_comp hf)
    exact continuous_snd_of_pcont h.injective hf'
  have hh_cont : Continuous h := continuous_snd_of_pcont g.injective hf
  have hgs_cont : Continuous g.symm := by
    have hfs' : PCont (fun p : Plane => (h.symm p.1, g.symm p.2)) :=
      pcont_comp_swap (pcont_swap_comp hfs)
    exact continuous_snd_of_pcont h.symm.injective hfs'
  have hhs_cont : Continuous h.symm := continuous_snd_of_pcont g.symm.injective hfs
  -- Large |x - x₀|
  obtain ⟨C₁, hC₁, R₁, hR₁, hlarge⟩ := upper_bound_large hh_cont h.injective hf x₀
  -- Large |u - h 0| for h.symm
  have hfs_sw : PCont (fun p : Plane => (h.symm p.1, g.symm p.2)) :=
    pcont_comp_swap (pcont_swap_comp hfs)
  obtain ⟨Ch, hCh, Rh, hRh, hlarge_hs⟩ := upper_bound_large hgs_cont g.symm.injective hfs_sw (h 0)
  -- Find Y₀ > 0 such that |y| ≥ Y₀ → |h y - h 0| ≥ Rh
  have hY₀_ex : ∃ Y₀ > 0, ∀ y : ℝ, Y₀ ≤ |y| → Rh ≤ |h y - h 0| := by
    let y₁ := h.symm (h 0 + Rh)
    let y₂ := h.symm (h 0 - Rh)
    let Y₀ := max (max |y₁| |y₂|) 1
    have hY₀ : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨Y₀, hY₀, fun y hy => ?_⟩
    have hy1 : |y₁| ≤ |y| := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
    have hy2 : |y₂| ≤ |y| := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
    rcases hh_cont.strictMono_of_inj h.injective with hmono | hanti
    · rcases le_total 0 y with hynonneg | hyneg
      · have hyge : y₁ ≤ y := (le_abs_self y₁).trans (hy1.trans (by rw [abs_of_nonneg hynonneg]))
        have hle : h 0 + Rh ≤ h y := by
          simpa [y₁] using hmono.monotone hyge
        have : Rh ≤ h y - h 0 := by linarith
        exact this.trans (le_abs_self _)
      · have hyle : y ≤ y₂ := by
          have : -y₂ ≤ -y := (neg_le_abs y₂).trans (hy2.trans (by rw [abs_of_nonpos hyneg]))
          linarith
        have hle : h y ≤ h 0 - Rh := by
          simpa [y₂] using hmono.monotone hyle
        have : Rh ≤ -(h y - h 0) := by linarith
        exact this.trans (neg_le_abs _)
    · rcases le_total 0 y with hynonneg | hyneg
      · have hyge : y₂ ≤ y := (le_abs_self y₂).trans (hy2.trans (by rw [abs_of_nonneg hynonneg]))
        have hle : h y ≤ h 0 - Rh := by
          simpa [y₂] using hanti.antitone hyge
        have : Rh ≤ -(h y - h 0) := by linarith
        exact this.trans (neg_le_abs _)
      · have hyle : y ≤ y₁ := by
          have : -y₁ ≤ -y := (neg_le_abs y₁).trans (hy1.trans (by rw [abs_of_nonpos hyneg]))
          linarith
        have hle : h 0 + Rh ≤ h y := by
          simpa [y₁] using hanti.antitone hyle
        have : Rh ≤ h y - h 0 := by linarith
        exact this.trans (le_abs_self _)
  obtain ⟨Y₀, hY₀, hY₀_bound⟩ := hY₀_ex
  -- Small |x - x₀|
  obtain ⟨δ, hδ, hP⟩ := hf (x₀, 0) 1 zero_lt_one
  let R₂ : ℝ := δ / (2 * Y₀)
  have hR₂ : 0 < R₂ := div_pos hδ (by positivity)
  let C₂ : ℝ := 2 * Ch / δ
  have hC₂ : 0 < C₂ := div_pos (by positivity) hδ
  have hsmall : ∀ x : ℝ, |x - x₀| ≤ R₂ → |g x - g x₀| ≤ C₂ * |x - x₀| := by
    intro x hx
    by_cases hxeq : x = x₀
    · simp [hxeq]
    · have hxpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
      let y : ℝ := δ / (2 * |x - x₀|)
      have hypos : 0 < y := div_pos hδ (by positivity)
      have hyge : Y₀ ≤ |y| := by
        rw [abs_of_pos hypos]
        have h1 : |x - x₀| * (2 * Y₀) ≤ δ := (le_div_iff₀ (by positivity)).mp hx
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hhy : Rh ≤ |h y - h 0| := hY₀_bound y hyge
      have hy_le : |y| ≤ Ch * |h y - h 0| := by
        simpa using hlarge_hs (h y) hhy
      have hpd : pd (x₀, 0) (x, y) < δ := by
        simp only [pd, abs_mul, zero_sub, abs_neg, abs_sub_comm x₀ x, abs_of_pos hypos]
        dsimp [y]
        have : |x - x₀| * (δ / (2 * |x - x₀|)) = δ / 2 := by field_simp [hxpos.ne']
        linarith
      have hout := hP (x, y) hpd
      simp only [pd, abs_mul] at hout
      rw [abs_sub_comm (g x₀) (g x), abs_sub_comm (h 0) (h y)] at hout
      rw [abs_of_pos hypos] at hy_le
      have hstep : |g x - g x₀| * y ≤ Ch * (|g x - g x₀| * |h y - h 0|) := by
        calc |g x - g x₀| * y ≤ |g x - g x₀| * (Ch * |h y - h 0|) :=
              mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
          _ = Ch * (|g x - g x₀| * |h y - h 0|) := by ring
      have hstep2 : |g x - g x₀| * y ≤ Ch := by
        have : Ch * (|g x - g x₀| * |h y - h 0|) ≤ Ch * 1 :=
          mul_le_mul_of_nonneg_left hout.le hCh.le
        linarith
      have hmul : |g x - g x₀| * δ ≤ 2 * Ch * |x - x₀| := by
        dsimp [y] at hstep2
        have hdiv : |g x - g x₀| * δ / (2 * |x - x₀|) ≤ Ch := by
          simpa [mul_div_assoc] using hstep2
        have := (div_le_iff₀ (show 0 < 2 * |x - x₀| by positivity)).mp hdiv
        linarith
      have : |g x - g x₀| ≤ (2 * Ch / δ) * |x - x₀| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact hmul
      exact this
  -- Middle range R₂ < |x - x₀| < R₁ via compactness of [x₀ - R₁, x₀ + R₁]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x₀ - R₁) (b := x₀ + R₁)).exists_bound_of_continuousOn
    (f := fun x => g x - g x₀) (hg_cont.sub continuous_const).continuousOn
  let M' : ℝ := max M 0
  let C₃ : ℝ := M' / R₂
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁ (le_max_left _ _), fun x => ?_⟩
  by_cases h1 : R₁ ≤ |x - x₀|
  · exact (hlarge x h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · by_cases h2 : |x - x₀| ≤ R₂
    · exact (hsmall x h2).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
    · push Not at h1 h2
      have hxIcc : x ∈ Set.Icc (x₀ - R₁) (x₀ + R₁) := by
        have habs := abs_le.mp h1.le
        exact ⟨by linarith, by linarith⟩
      have hbound : |g x - g x₀| ≤ M' := by
        have := hM x hxIcc
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hM'nonneg : 0 ≤ M' := le_max_right _ _
      have h3 : |g x - g x₀| ≤ C₃ * |x - x₀| := by
        have hstep : M' = C₃ * R₂ := by dsimp [C₃]; field_simp [hR₂.ne']
        have hstep2 : C₃ * R₂ ≤ C₃ * |x - x₀| :=
          mul_le_mul_of_nonneg_left h2.le (div_nonneg hM'nonneg hR₂.le)
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

private lemma radial_of_pcont_prod {g h : ℝ ≃ ℝ}
    (hf : PCont (fun p : Plane => (g p.1, h p.2)))
    (hfs : PCont (fun p : Plane => (g.symm p.1, h.symm p.2))) :
    Radial g ∧ Radial h := by
  have hup_g : ∀ x, ∃ C > 0, ∀ y, |g x - g y| ≤ C * |x - y| := by
    intro x
    obtain ⟨C, hC, h⟩ := upper_bound_global hf hfs x
    exact ⟨C, hC, fun y => by simpa [abs_sub_comm] using h y⟩
  have hup_gs : ∀ u, ∃ C > 0, ∀ v, |g.symm u - g.symm v| ≤ C * |u - v| := by
    intro u
    obtain ⟨C, hC, h⟩ := upper_bound_global hfs hf u
    exact ⟨C, hC, fun v => by simpa [abs_sub_comm] using h v⟩
  have hf_sw : PCont (fun p : Plane => (h p.1, g p.2)) := pcont_comp_swap (pcont_swap_comp hf)
  have hfs_sw : PCont (fun p : Plane => (h.symm p.1, g.symm p.2)) :=
    pcont_comp_swap (pcont_swap_comp hfs)
  have hup_h : ∀ x, ∃ C > 0, ∀ y, |h x - h y| ≤ C * |x - y| := by
    intro x
    obtain ⟨C, hC, h⟩ := upper_bound_global hf_sw hfs_sw x
    exact ⟨C, hC, fun y => by simpa [abs_sub_comm] using h y⟩
  have hup_hs : ∀ u, ∃ C > 0, ∀ v, |h.symm u - h.symm v| ≤ C * |u - v| := by
    intro u
    obtain ⟨C, hC, h⟩ := upper_bound_global hfs_sw hf_sw u
    exact ⟨C, hC, fun v => by simpa [abs_sub_comm] using h v⟩
  constructor
  · intro x
    obtain ⟨C, hC, hCg⟩ := hup_g x
    obtain ⟨C', hC', hC'g⟩ := hup_gs (g x)
    refine ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun y => ⟨?_, hCg y⟩⟩
    have := hC'g (g y)
    simp only [Equiv.symm_apply_apply] at this
    rwa [inv_mul_le_iff₀ hC']
  · intro x
    obtain ⟨C, hC, hCh⟩ := hup_h x
    obtain ⟨C', hC', hC'h⟩ := hup_hs (h x)
    refine ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun y => ⟨?_, hCh y⟩⟩
    have := hC'h (h y)
    simp only [Equiv.symm_apply_apply] at this
    rwa [inv_mul_le_iff₀ hC']

end OMA.P_mo_445169

theorem OMA.solution : type_of% @OMA.S_mo_445169.main := by
  intro f
  constructor
  · rintro ⟨hf, hfs⟩
    obtain ⟨g, h, hEq | hEq⟩ := OMA.P_mo_445169.split_coords hf hfs
    · have hf_prod : PCont (fun p : Plane => (g p.1, h p.2)) := by
        have : (fun p : Plane => (g p.1, h p.2)) = f := funext fun p => (hEq p).symm
        rwa [this]
      have hfs_prod : PCont (fun p : Plane => (g.symm p.1, h.symm p.2)) := by
        have hsymm : ∀ p : Plane, f.symm p = (g.symm p.1, h.symm p.2) := fun p => by
          apply f.injective
          rw [Equiv.apply_symm_apply, hEq]
          simp
        have : (fun p : Plane => (g.symm p.1, h.symm p.2)) = f.symm :=
          funext fun p => (hsymm p).symm
        rwa [this]
      obtain ⟨hg, hh⟩ := OMA.P_mo_445169.radial_of_pcont_prod hf_prod hfs_prod
      exact ⟨g, h, hg, hh, Or.inl hEq⟩
    · have hf_prod : PCont (fun p : Plane => (g p.1, h p.2)) := by
        have : (fun p : Plane => (g p.1, h p.2)) = Prod.swap ∘ f := funext fun p => by
          simp [hEq p]
        rw [this]
        exact OMA.P_mo_445169.pcont_comp_swap hf
      have hfs_prod : PCont (fun p : Plane => (g.symm p.1, h.symm p.2)) := by
        have hsymm : ∀ p : Plane, f.symm p.swap = (g.symm p.1, h.symm p.2) := fun p => by
          apply f.injective
          rw [Equiv.apply_symm_apply, hEq]
          simp [Prod.swap]
        have : (fun p : Plane => (g.symm p.1, h.symm p.2)) = f.symm ∘ Prod.swap :=
          funext fun p => (hsymm p).symm
        rw [this]
        exact OMA.P_mo_445169.pcont_swap_comp hfs
      obtain ⟨hg, hh⟩ := OMA.P_mo_445169.radial_of_pcont_prod hf_prod hfs_prod
      exact ⟨g, h, hg, hh, Or.inr hEq⟩
  · rintro ⟨g, h, hg, hh, hEq | hEq⟩
    · have hfeq : (f : Plane → Plane) = fun p => (g p.1, h p.2) := funext hEq
      have hfsymmeq : (f.symm : Plane → Plane) = fun p => (g.symm p.1, h.symm p.2) := by
        funext p
        apply f.injective
        rw [Equiv.apply_symm_apply, hEq]
        simp
      refine ⟨?_, ?_⟩
      · rw [hfeq]
        exact OMA.P_mo_445169.pcont_of_prod hg hh
      · rw [hfsymmeq]
        exact OMA.P_mo_445169.pcont_of_prod
          (OMA.P_mo_445169.radial_symm hg) (OMA.P_mo_445169.radial_symm hh)
    · have hfeq : (f : Plane → Plane) = Prod.swap ∘ (fun p : Plane => (g p.1, h p.2)) := by
        funext p
        simp [hEq p]
      have hfsymmeq : (f.symm : Plane → Plane) =
          (fun p : Plane => (g.symm p.1, h.symm p.2)) ∘ Prod.swap := by
        funext p
        apply f.injective
        rw [Equiv.apply_symm_apply, Function.comp_apply, hEq]
        simp [Prod.swap]
      refine ⟨?_, ?_⟩
      · rw [hfeq]
        exact OMA.P_mo_445169.pcont_comp_swap (OMA.P_mo_445169.pcont_of_prod hg hh)
      · rw [hfsymmeq]
        exact OMA.P_mo_445169.pcont_swap_comp (OMA.P_mo_445169.pcont_of_prod
          (OMA.P_mo_445169.radial_symm hg) (OMA.P_mo_445169.radial_symm hh))
