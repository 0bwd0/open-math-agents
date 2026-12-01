import OMAStatements.S_mo_294627
import Mathlib

open OMA.S_mo_294627

private noncomputable def r (p : ℤ × ℤ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)

private abbrev CoprimePair := {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}

private noncomputable def g (x : ℝ) : ℝ :=
  ∑' p : CoprimePair, (1 + Real.exp (x * r p.1))⁻¹

private lemma r_nonneg (p : ℤ × ℤ) : 0 ≤ r p :=
  Real.sqrt_nonneg _

private lemma r_zero : r (0, 0) = 0 := by
  simp [r]

private lemma r_ge_half_abs (p : ℤ × ℤ) : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2 ≤ r p := by
  apply Real.le_sqrt_of_sq_le
  have h1 : 0 ≤ (|(p.1 : ℝ)| - |(p.2 : ℝ)|) ^ 2 := sq_nonneg _
  have h2 : |(p.1 : ℝ)| ^ 2 = (p.1 : ℝ) ^ 2 := sq_abs _
  have h3 : |(p.2 : ℝ)| ^ 2 = (p.2 : ℝ) ^ 2 := sq_abs _
  nlinarith

private lemma r_ge_one_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ r p := by
  apply Real.le_sqrt_of_sq_le
  have h : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hp (Prod.ext h'.1 h'.2)
  rcases h with h1 | h2
  · have h1' : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
    have h1'' : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith [sq_abs (p.1 : ℝ)]
    nlinarith [sq_nonneg (p.2 : ℝ)]
  · have h2' : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    have h2'' : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith [sq_abs (p.2 : ℝ)]
    nlinarith [sq_nonneg (p.1 : ℝ)]

private lemma coprime_ne_zero (p : CoprimePair) : p.1 ≠ 0 := by
  intro h
  have hg := p.2
  rw [h] at hg
  simp at hg

private lemma r_ge_one_coprime (p : CoprimePair) : 1 ≤ r p.1 :=
  r_ge_one_of_ne_zero (coprime_ne_zero p)

private lemma summable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  rw [← Equiv.intEquivNatSumNat.symm.summable_iff]
  apply Summable.sum
  · have hq : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one hq hq1).congr fun n => ?_
    simp [Equiv.intEquivNatSumNat, ← Real.exp_nat_mul]
    ring_nf
  · have hq : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ((summable_geometric_of_lt_one hq hq1).mul_left (Real.exp (-c))).congr fun n => ?_
    have hcast : (|(Int.negSucc n : ℝ)|) = (n : ℝ) + 1 := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      push_cast
      ring
    simp only [Function.comp_apply, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      Sum.elim_inr, hcast]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring

private lemma summable_S {x : ℝ} (hx : 0 < x) :
    Summable (fun p : ℤ × ℤ => Real.exp (-x * r p)) := by
  have h1 := summable_exp_neg_abs (half_pos hx)
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(x / 2) * |(p.1 : ℝ)|) * Real.exp (-(x / 2) * |(p.2 : ℝ)|)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr := r_ge_half_abs p
  nlinarith

private lemma int_gcd_mul_left_nat (k : ℕ) (a b : ℤ) :
    Int.gcd ((k : ℤ) * a) ((k : ℤ) * b) = k * Int.gcd a b := by
  simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]

private lemma int_gcd_div_gcd {a b : ℤ} (h : (a, b) ≠ 0) :
    Int.gcd (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) = 1 := by
  set d := Int.gcd a b
  have hd : d ≠ 0 := by
    intro hd0
    have ha : a = 0 := by
      have := Int.gcd_eq_zero_iff.mp hd0
      exact this.1
    have hb : b = 0 := by
      have := Int.gcd_eq_zero_iff.mp hd0
      exact this.2
    exact h (Prod.ext ha hb)
  have hda : (d : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hdb : (d : ℤ) ∣ b := Int.gcd_dvd_right a b
  have hm : d * Int.gcd (a / (d : ℤ)) (b / (d : ℤ)) = d := by
    rw [← int_gcd_mul_left_nat, Int.mul_ediv_cancel' hda, Int.mul_ediv_cancel' hdb]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (by simpa using hm)

private def nonzeroEquiv : {p : ℤ × ℤ // p ≠ 0} ≃ CoprimePair × ℕ where
  toFun p :=
    let d := Int.gcd p.1.1 p.1.2
    (⟨(p.1.1 / (d : ℤ), p.1.2 / (d : ℤ)), int_gcd_div_gcd p.2⟩, d - 1)
  invFun q :=
    ⟨(((q.2 + 1 : ℕ) : ℤ) * q.1.1.1, ((q.2 + 1 : ℕ) : ℤ) * q.1.1.2), by
      intro h
      have h1 : (((q.2 + 1 : ℕ) : ℤ) * q.1.1.1) = 0 := congrArg Prod.fst h
      have h2 : (((q.2 + 1 : ℕ) : ℤ) * q.1.1.2) = 0 := congrArg Prod.snd h
      have hk : ((q.2 + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      exact coprime_ne_zero q.1 (Prod.ext (mul_eq_zero.mp h1 |>.resolve_left hk)
        (mul_eq_zero.mp h2 |>.resolve_left hk))⟩
  left_inv p := by
    ext1
    dsimp only
    set d := Int.gcd p.1.1 p.1.2
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd0
      have := Int.gcd_eq_zero_iff.mp hd0
      exact p.2 (Prod.ext this.1 this.2)
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    rw [hsub]
    exact Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left p.1.1 p.1.2))
      (Int.mul_ediv_cancel' (Int.gcd_dvd_right p.1.1 p.1.2))
  right_inv q := by
    rcases q with ⟨⟨⟨a, b⟩, hab⟩, k⟩
    dsimp only
    have hgcd : Int.gcd (((k + 1 : ℕ) : ℤ) * a) (((k + 1 : ℕ) : ℤ) * b) = k + 1 := by
      rw [int_gcd_mul_left_nat, hab, mul_one]
    have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
    · dsimp only; rw [hgcd, Int.mul_ediv_cancel_left _ hk]
    · dsimp only; rw [hgcd, Int.mul_ediv_cancel_left _ hk]
    · dsimp only; rw [hgcd]; omega

private lemma r_scale (k : ℕ) (p : ℤ × ℤ) :
    r ((((k + 1 : ℕ) : ℤ) * p.1), (((k + 1 : ℕ) : ℤ) * p.2)) = ((k + 1 : ℕ) : ℝ) * r p := by
  unfold r
  have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq hk, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  push_cast
  ring

private lemma S_eq_one_add_tsum {x : ℝ} (hx : 0 < x) :
    S x = 1 + ∑' q : CoprimePair, (Real.exp (x * r q.1) - 1)⁻¹ ∧
    Summable (fun q : CoprimePair => (Real.exp (x * r q.1) - 1)⁻¹) := by
  have hS := summable_S hx
  have hsplit : S x = 1 + ∑' p : {p : ℤ × ℤ // p ≠ 0}, Real.exp (-x * r p.1) := by
    have h := hS.sum_add_tsum_subtype_compl ({(0, 0)} : Finset (ℤ × ℤ))
    simp only [Finset.sum_singleton, r_zero, mul_zero, Real.exp_zero] at h
    have hcompl : (∑' p : {p : ℤ × ℤ // p ∉ ({(0, 0)} : Finset (ℤ × ℤ))}, Real.exp (-x * r p.1)) =
        ∑' p : {p : ℤ × ℤ // p ≠ 0}, Real.exp (-x * r p.1) := by
      let e : {p : ℤ × ℤ // p ∉ ({(0, 0)} : Finset (ℤ × ℤ))} ≃ {p : ℤ × ℤ // p ≠ 0} :=
        Equiv.subtypeEquivRight fun p => by simp [Prod.ext_iff]
      exact e.tsum_eq (fun p : {p : ℤ × ℤ // p ≠ 0} => Real.exp (-x * r p.1))
    rw [hcompl] at h
    exact h.symm
  have hsub : Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => Real.exp (-x * r p.1)) :=
    hS.comp_injective Subtype.val_injective
  have hprod_sum : Summable (fun q : CoprimePair × ℕ =>
      Real.exp (-x * r (nonzeroEquiv.symm q).1)) :=
    nonzeroEquiv.symm.summable_iff.mpr hsub
  have hinner : ∀ q : CoprimePair,
      HasSum (fun k : ℕ => Real.exp (-x * r (nonzeroEquiv.symm (q, k)).1))
        ((Real.exp (x * r q.1) - 1)⁻¹) := by
    intro q
    have hr : 1 ≤ r q.1 := r_ge_one_coprime q
    have hxr : 0 < x * r q.1 := mul_pos hx (by linarith)
    have hq0 : 0 ≤ Real.exp (-x * r q.1) := (Real.exp_pos _).le
    have hq1 : Real.exp (-x * r q.1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : HasSum (fun k : ℕ => Real.exp (-x * r q.1) * (Real.exp (-x * r q.1)) ^ k)
        (Real.exp (-x * r q.1) * (1 - Real.exp (-x * r q.1))⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    have hval : Real.exp (-x * r q.1) * (1 - Real.exp (-x * r q.1))⁻¹ =
        (Real.exp (x * r q.1) - 1)⁻¹ := by
      have hexp : Real.exp (-x * r q.1) = (Real.exp (x * r q.1))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      have hu : 1 < Real.exp (x * r q.1) := Real.one_lt_exp_iff.mpr hxr
      rw [hexp]
      field_simp
    rw [hval] at hgeom
    refine hgeom.congr_fun fun k => ?_
    have hsc : r (nonzeroEquiv.symm (q, k)).1 = ((k + 1 : ℕ) : ℝ) * r q.1 := r_scale k q.1
    rw [hsc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have houter_sum : Summable (fun q : CoprimePair => (Real.exp (x * r q.1) - 1)⁻¹) := by
    have h := hprod_sum.prod
    refine h.congr fun q => (hinner q).tsum_eq
  refine ⟨?_, houter_sum⟩
  rw [hsplit]
  congr 1
  rw [← nonzeroEquiv.symm.tsum_eq]
  rw [hprod_sum.tsum_prod' (fun q => (hinner q).summable)]
  congr 1
  ext q
  exact (hinner q).tsum_eq

private lemma S_sub_two_S_two {x : ℝ} (hx : 0 < x) :
    S x - 2 * S (2 * x) = g x - 1 := by
  obtain ⟨hS1, hsum1⟩ := S_eq_one_add_tsum hx
  obtain ⟨hS2, hsum2⟩ := S_eq_one_add_tsum (by linarith : 0 < 2 * x)
  rw [hS1, hS2]
  have hmul : 2 * ∑' q : CoprimePair, (Real.exp (2 * x * r q.1) - 1)⁻¹ =
      ∑' q : CoprimePair, 2 * (Real.exp (2 * x * r q.1) - 1)⁻¹ :=
    (hsum2.tsum_mul_left 2).symm
  have hsub : (∑' q : CoprimePair, (Real.exp (x * r q.1) - 1)⁻¹) -
      (∑' q : CoprimePair, 2 * (Real.exp (2 * x * r q.1) - 1)⁻¹) =
      ∑' q : CoprimePair, ((Real.exp (x * r q.1) - 1)⁻¹ -
        2 * (Real.exp (2 * x * r q.1) - 1)⁻¹) :=
    (hsum1.tsum_sub (hsum2.mul_left 2)).symm
  have hterm : ∀ q : CoprimePair,
      (Real.exp (x * r q.1) - 1)⁻¹ - 2 * (Real.exp (2 * x * r q.1) - 1)⁻¹ =
      (1 + Real.exp (x * r q.1))⁻¹ := by
    intro q
    have hr : 1 ≤ r q.1 := r_ge_one_coprime q
    have hu : 1 < Real.exp (x * r q.1) := Real.one_lt_exp_iff.mpr (mul_pos hx (by linarith))
    have h2 : Real.exp (2 * x * r q.1) = (Real.exp (x * r q.1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2]
    have hne1 : Real.exp (x * r q.1) - 1 ≠ 0 := by linarith
    have hne2 : (Real.exp (x * r q.1)) ^ 2 - 1 ≠ 0 := by nlinarith
    have hne3 : 1 + Real.exp (x * r q.1) ≠ 0 := by linarith
    field_simp
    ring
  have hEq : (∑' q : CoprimePair, (Real.exp (x * r q.1) - 1)⁻¹) -
      2 * (∑' q : CoprimePair, (Real.exp (2 * x * r q.1) - 1)⁻¹) = g x := by
    rw [hmul, hsub]
    unfold g
    congr 1
    ext q
    exact hterm q
  linarith

private lemma summable_g {x : ℝ} (hx : 0 < x) :
    Summable (fun q : CoprimePair => (1 + Real.exp (x * r q.1))⁻¹) := by
  have hS : Summable (fun q : CoprimePair => Real.exp (-x * r q.1)) :=
    (summable_S hx).comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_) hS
  rw [neg_mul, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

private lemma strictAntiOn_g : StrictAntiOn g (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hle : ∀ q : CoprimePair, (1 + Real.exp (y * r q.1))⁻¹ ≤ (1 + Real.exp (x * r q.1))⁻¹ := by
    intro q
    apply inv_anti₀ (by positivity)
    have hr : 0 ≤ r q.1 := r_nonneg q.1
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy.le hr)]
  have q0 : CoprimePair := ⟨(1, 0), by decide⟩
  have hlt : (1 + Real.exp (y * r q0.1))⁻¹ < (1 + Real.exp (x * r q0.1))⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    have hr : 0 < r q0.1 := by linarith [r_ge_one_coprime q0]
    linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hxy hr)]
  exact (summable_g hy).tsum_lt_tsum hle hlt (summable_g hx)

private lemma continuousOn_g : ContinuousOn g (Set.Icc 1 4) := by
  have hu : Summable (fun q : CoprimePair => Real.exp (-1 * r q.1)) :=
    (summable_S one_pos).comp_injective Subtype.val_injective
  refine continuousOn_tsum (fun q => ?_) hu (fun q x hx => ?_)
  · refine ContinuousOn.inv₀ ?_ (fun x _ => by positivity)
    fun_prop
  · rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + Real.exp (x * r q.1))⁻¹ ≤ Real.exp (-x * r q.1) := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    have h2 : Real.exp (-x * r q.1) ≤ Real.exp (-1 * r q.1) := by
      apply Real.exp_le_exp.mpr
      have hr : 0 ≤ r q.1 := r_nonneg q.1
      nlinarith [hx.1]
    exact h1.trans h2

private lemma one_lt_g_one : 1 < g 1 := by
  let q1 : CoprimePair := ⟨(1, 0), by decide⟩
  let q2 : CoprimePair := ⟨(-1, 0), by decide⟩
  let q3 : CoprimePair := ⟨(0, 1), by decide⟩
  let q4 : CoprimePair := ⟨(0, -1), by decide⟩
  let s : Finset CoprimePair := {q1, q2, q3, q4}
  have hle : ∑ q ∈ s, (1 + Real.exp (1 * r q.1))⁻¹ ≤ g 1 :=
    (summable_g one_pos).sum_le_tsum s (fun q _ => by positivity)
  have hr1 : r q1.1 = 1 := by simp [q1, r]
  have hr2 : r q2.1 = 1 := by simp [q2, r]
  have hr3 : r q3.1 = 1 := by simp [q3, r]
  have hr4 : r q4.1 = 1 := by simp [q4, r]
  have hsum : ∑ q ∈ s, (1 + Real.exp (1 * r q.1))⁻¹ = 4 * (1 + Real.exp 1)⁻¹ := by
    have h12 : q1 ≠ q2 := by decide
    have h13 : q1 ≠ q3 := by decide
    have h14 : q1 ≠ q4 := by decide
    have h23 : q2 ≠ q3 := by decide
    have h24 : q2 ≠ q4 := by decide
    have h34 : q3 ≠ q4 := by decide
    simp [s, Finset.sum_insert, h12, h13, h14, h23, h24, h34, hr1, hr2, hr3, hr4]
    ring
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hgt : 1 < 4 * (1 + Real.exp 1)⁻¹ := by
    rw [lt_mul_inv_iff₀ (by positivity)]
    linarith
  linarith

private lemma tsum_exp_neg_abs_eq {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-c * |(n : ℝ)|) = (1 + Real.exp (-c)) / (1 - Real.exp (-c)) := by
  have hsum := summable_exp_neg_abs hc
  have heven : Function.Even (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
    intro n
    simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero]
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpnat : ∑' n : ℕ+, Real.exp (-c * |((n : ℤ) : ℝ)|) =
      Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
    have hrew : (∑' n : ℕ+, Real.exp (-c * |((n : ℤ) : ℝ)|)) =
        ∑' n : ℕ+, Real.exp (-c * ((n : ℕ) : ℝ)) := by
      congr 1; ext n; simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℕ))]
    rw [hrew, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => Real.exp (-c * (n : ℝ)))]
    have hgeom := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (-c))).tsum_eq
    rw [← hgeom]
    congr 1
    ext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hpnat, two_smul]
  have hne : 1 - Real.exp (-c) ≠ 0 := by linarith
  rw [eq_div_iff hne]
  have hmul_inv : (1 - Real.exp (-c))⁻¹ * (1 - Real.exp (-c)) = 1 := inv_mul_cancel₀ hne
  nlinarith

private lemma g_four_lt_one : g 4 < 1 := by
  have h1 := summable_exp_neg_abs (by norm_num : (0 : ℝ) < 2)
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-2 * |(p.1 : ℝ)|) * Real.exp (-2 * |(p.2 : ℝ)|)) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let f : ℤ × ℤ → ℝ := fun p => Real.exp (-2 * |(p.1 : ℝ)|) * Real.exp (-2 * |(p.2 : ℝ)|)
  have hg_le : g 4 ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0}, f p.1 := by
    have hsub1 : Summable (fun q : CoprimePair => f q.1) :=
      hprod.comp_injective Subtype.val_injective
    have hle1 : g 4 ≤ ∑' q : CoprimePair, f q.1 := by
      refine (summable_g (by norm_num)).tsum_le_tsum (fun q => ?_) hsub1
      have hA : (1 + Real.exp (4 * r q.1))⁻¹ ≤ Real.exp (-4 * r q.1) := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
      have hB : Real.exp (-4 * r q.1) ≤ f q.1 := by
        dsimp only [f]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [r_ge_half_abs q.1]
      exact hA.trans hB
    have hle2 : ∑' q : CoprimePair, f q.1 ≤ ∑' p : {p : ℤ × ℤ // p ≠ 0}, f p.1 := by
      let incl : CoprimePair → {p : ℤ × ℤ // p ≠ 0} := fun q => ⟨q.1, coprime_ne_zero q⟩
      have hinj : Function.Injective incl := fun a b h => by
        apply Subtype.ext
        exact congrArg (Subtype.val : {p : ℤ × ℤ // p ≠ 0} → ℤ × ℤ) h
      have hsub2 : Summable (fun p : {p : ℤ × ℤ // p ≠ 0} => f p.1) :=
        hprod.comp_injective Subtype.val_injective
      exact tsum_comp_le_tsum_of_inj hsub2 (fun _ => by positivity) hinj
    exact hle1.trans hle2
  have hsplit : ∑' p : {p : ℤ × ℤ // p ≠ 0}, f p.1 = (∑' p : ℤ × ℤ, f p) - 1 := by
    have h := hprod.sum_add_tsum_subtype_compl ({(0, 0)} : Finset (ℤ × ℤ))
    simp only [Finset.sum_singleton, Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    have hcompl : (∑' p : {p : ℤ × ℤ // p ∉ ({(0, 0)} : Finset (ℤ × ℤ))}, f p.1) =
        ∑' p : {p : ℤ × ℤ // p ≠ 0}, f p.1 := by
      let e : {p : ℤ × ℤ // p ∉ ({(0, 0)} : Finset (ℤ × ℤ))} ≃ {p : ℤ × ℤ // p ≠ 0} :=
        Equiv.subtypeEquivRight fun p => by simp [Prod.ext_iff]
      exact e.tsum_eq (fun p : {p : ℤ × ℤ // p ≠ 0} => f p.1)
    rw [hcompl] at h
    linarith
  have hprod_eq : ∑' p : ℤ × ℤ, f p =
      ((1 + Real.exp (-2)) / (1 - Real.exp (-2))) ^ 2 := by
    rw [← h1.tsum_mul_tsum h1 hprod, tsum_exp_neg_abs_eq (by norm_num : (0 : ℝ) < 2), sq]
  have hq : Real.exp (-2) < 1 / 6 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (6 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hsq]
      nlinarith
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hq0 : 0 < Real.exp (-2) := Real.exp_pos _
  have hfrac : (1 + Real.exp (-2)) / (1 - Real.exp (-2)) < 7 / 5 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hfrac0 : 0 ≤ (1 + Real.exp (-2)) / (1 - Real.exp (-2)) := by
    apply div_nonneg <;> linarith
  have hsq : ((1 + Real.exp (-2)) / (1 - Real.exp (-2))) ^ 2 < 2 := by
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  refine ⟨fun x hx => summable_S hx, fun x hx => ?_, ?_⟩
  · have h := S_sub_two_S_two hx
    change 2 * S (2 * x) = S x ↔ g x = 1
    constructor <;> intro h' <;> linarith
  · have h1 : (1 : ℝ) ∈ Set.Icc (g 4) (g 1) := ⟨g_four_lt_one.le, one_lt_g_one.le⟩
    have hmem := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 4) continuousOn_g h1
    rcases hmem with ⟨x₀, hx₀_mem, hx₀_eq⟩
    have hx₀_pos : 0 < x₀ := by linarith [hx₀_mem.1]
    refine ⟨x₀, ⟨hx₀_pos, ?_⟩, ?_⟩
    · have h := S_sub_two_S_two hx₀_pos
      linarith
    · rintro y ⟨hy_pos, hy_eq⟩
      have hgy : g y = 1 := by linarith [S_sub_two_S_two hy_pos]
      exact strictAntiOn_g.injOn hy_pos hx₀_pos (hgy.trans hx₀_eq.symm)
