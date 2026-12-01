import OMAStatements.S_mo_457882
import Mathlib

open OMA.S_mo_457882

private lemma transvection_mul (p : ℕ) [Fact p.Prime] {i j : Fin 2} (hij : i ≠ j)
    (x y : ℤ_[p]) :
    Matrix.SpecialLinearGroup.transvection hij x *
      Matrix.SpecialLinearGroup.transvection hij y =
    Matrix.SpecialLinearGroup.transvection hij (x + y) := by
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.transvection_coe]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single, add_comm]
  · fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single, add_comm]
  · exact absurd rfl hij

private lemma transvection_pow (p : ℕ) [Fact p.Prime] {i j : Fin 2} (hij : i ≠ j)
    (x : ℤ_[p]) (n : ℕ) :
    (Matrix.SpecialLinearGroup.transvection hij x) ^ n =
      Matrix.SpecialLinearGroup.transvection hij ((n : ℤ_[p]) * x) := by
  induction n with
  | zero =>
    simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
  | succ k ih =>
    rw [pow_succ, ih, transvection_mul, Nat.cast_succ, add_mul, one_mul]

private lemma tendsto_transvection_p_pow (p : ℕ) [Fact p.Prime] {i j : Fin 2} (hij : i ≠ j)
    (x : ℤ_[p]) :
    Filter.Tendsto
      (fun n : ℕ => Matrix.SpecialLinearGroup.transvection hij ((p : ℤ_[p]) ^ n * x))
      Filter.atTop (nhds 1) := by
  have hp_norm : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ hp_gt
  have htend : Filter.Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n * x) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp_norm).mul_const x
  have hcont : Continuous (fun b : ℤ_[p] => Matrix.SpecialLinearGroup.transvection hij b) := by
    rw [Matrix.SpecialLinearGroup.isInducing_toGL.continuous_iff, Units.continuous_iff]
    constructor
    · change Continuous (fun t : ℤ_[p] => (fun a b : Fin 2 =>
        ((Matrix.SpecialLinearGroup.transvection hij t :
          Matrix (Fin 2) (Fin 2) ℤ_[p]) a b)))
      rw [continuous_pi_iff]
      intro a
      rw [continuous_pi_iff]
      intro b
      have h_entry :
          (fun t : ℤ_[p] =>
            ((Matrix.SpecialLinearGroup.transvection hij t :
              Matrix (Fin 2) (Fin 2) ℤ_[p]) a b)) =
          (fun t : ℤ_[p] =>
            (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b +
              if a = i ∧ b = j then t else 0) := by
        ext t
        simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, eq_comm]
      rw [h_entry]
      by_cases hab : a = i ∧ b = j
      · simp [hab]
        exact continuous_const.add continuous_id
      · simp [hab]
        exact continuous_const
    · change Continuous (fun t : ℤ_[p] => (fun a b : Fin 2 =>
        ((((Matrix.SpecialLinearGroup.transvection hij t :
          Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) :
          Matrix (Fin 2) (Fin 2) ℤ_[p]) a b)))
      rw [continuous_pi_iff]
      intro a
      rw [continuous_pi_iff]
      intro b
      have h_inv : ∀ t : ℤ_[p],
          (((Matrix.SpecialLinearGroup.transvection hij t :
            Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
          (Matrix.SpecialLinearGroup.transvection hij (-t) : Matrix (Fin 2) (Fin 2) ℤ_[p]) := by
        intro t
        have hmul : Matrix.SpecialLinearGroup.transvection hij t *
            Matrix.SpecialLinearGroup.transvection hij (-t) = 1 := by
          rw [transvection_mul, add_neg_cancel, Matrix.SpecialLinearGroup.transvection_coeff_zero]
        have hmul' : (Matrix.SpecialLinearGroup.transvection hij t :
              Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) *
            (Matrix.SpecialLinearGroup.transvection hij (-t) :
              Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) = 1 := by
          rw [← map_mul, hmul, map_one]
        rw [mul_eq_one_iff_inv_eq.mp hmul']
        rfl
      have h_entry :
          (fun t : ℤ_[p] =>
            ((((Matrix.SpecialLinearGroup.transvection hij t :
              Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])⁻¹ :
              Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) :
              Matrix (Fin 2) (Fin 2) ℤ_[p]) a b)) =
          (fun t : ℤ_[p] =>
            (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b +
              if a = i ∧ b = j then -t else 0) := by
        ext t
        rw [h_inv t]
        simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, eq_comm]
      rw [h_entry]
      by_cases hab : a = i ∧ b = j
      · simp [hab]
        exact continuous_const.add continuous_neg
      · simp [hab]
        exact continuous_const
  have ht := (hcont.tendsto 0).comp htend
  rw [Matrix.SpecialLinearGroup.transvection_coeff_zero] at ht
  exact ht

private lemma transvection_mem_of_open_normal (p : ℕ) [Fact p.Prime]
    (N : Subgroup (SL2 p)) [N.Normal] (hN_open : IsOpen (N : Set (SL2 p)))
    (hN_idx : ¬ p ∣ N.index) {i j : Fin 2} (hij : i ≠ j) (x : ℤ_[p]) :
    Matrix.SpecialLinearGroup.transvection hij x ∈ N := by
  have hnhds : (N : Set (SL2 p)) ∈ nhds (1 : SL2 p) := hN_open.mem_nhds N.one_mem
  have htend := tendsto_transvection_p_pow p hij x
  obtain ⟨n, hn⟩ := (htend.eventually hnhds).exists
  have hpow : (Matrix.SpecialLinearGroup.transvection hij x) ^ (p ^ n) ∈ N := by
    rw [transvection_pow, Nat.cast_pow]
    exact hn
  let q : SL2 p ⧸ N := QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection hij x)
  have hq1 : q ^ (p ^ n) = 1 := by
    change QuotientGroup.mk ((Matrix.SpecialLinearGroup.transvection hij x) ^ (p ^ n)) = 1
    rw [QuotientGroup.eq_one_iff]
    exact hpow
  have hq2 : q ^ N.index = 1 := by
    have hcard : Nat.card (SL2 p ⧸ N) = N.index := by rw [Subgroup.index_eq_card]
    rw [← hcard]
    exact pow_card_eq_one'
  have hcop : Nat.Coprime (p ^ n) N.index :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN_idx).pow_left n
  have hdvd : orderOf q ∣ 1 := hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hq1) (orderOf_dvd_of_pow_eq_one hq2)
  have hq_one : q = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  exact (QuotientGroup.eq_one_iff _).mp hq_one

private lemma sl2_mem_of_unit_00 (p : ℕ) [Fact p.Prime] (N : Subgroup (SL2 p))
    (h12 : ∀ x : ℤ_[p], Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) x ∈ N)
    (h21 : ∀ y : ℤ_[p], Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) y ∈ N)
    (A : SL2 p) (hu : IsUnit (A 0 0)) : A ∈ N := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨u, hu_eq⟩ := hu
  let w : ℤ_[p]ˣ → SL2 p := fun t =>
    Matrix.SpecialLinearGroup.transvection h01 (t : ℤ_[p]) *
      Matrix.SpecialLinearGroup.transvection h10 (-(↑(t⁻¹) : ℤ_[p])) *
      Matrix.SpecialLinearGroup.transvection h01 (t : ℤ_[p])
  have hw_mem : ∀ t : ℤ_[p]ˣ, w t ∈ N := fun t =>
    N.mul_mem (N.mul_mem (h12 _) (h21 _)) (h12 _)
  let D : SL2 p := w u * w (-1)
  have hD_mem : D ∈ N := N.mul_mem (hw_mem u) (hw_mem (-1))
  let L : SL2 p := Matrix.SpecialLinearGroup.transvection h10 (-(A 1 0) * (↑(u⁻¹) : ℤ_[p]))
  let R : SL2 p := Matrix.SpecialLinearGroup.transvection h01 (-(↑(u⁻¹) : ℤ_[p]) * A 0 1)
  have hL_mem : L ∈ N := h21 _
  have hR_mem : R ∈ N := h12 _
  have h_eq : L * A * R = D := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact A.det_coe
    have hu_val : A 0 0 = (u : ℤ_[p]) := hu_eq.symm
    have hu_inv : (u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) = 1 := Units.mul_inv u
    have h11 : A 1 1 = (↑(u⁻¹) : ℤ_[p]) + (↑(u⁻¹) : ℤ_[p]) * A 0 1 * A 1 0 := by
      have hmul := congrArg (fun z : ℤ_[p] => (↑(u⁻¹) : ℤ_[p]) * z) hdet
      rw [hu_val] at hmul
      linear_combination hmul - A 1 1 * hu_inv
    fin_cases i <;> fin_cases j
    all_goals
      simp [L, R, D, w, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single_apply, hu_val, h11, Units.mul_inv, Units.inv_mul]
      try ring
  have hLAR : L * A * R ∈ N := h_eq ▸ hD_mem
  have hA : A = L⁻¹ * (L * A * R) * R⁻¹ := by group
  rw [hA]
  exact N.mul_mem (N.mul_mem (N.inv_mem hL_mem) hLAR) (N.inv_mem hR_mem)

private lemma sl2_eq_top_of_transvections (p : ℕ) [Fact p.Prime] (N : Subgroup (SL2 p))
    (h12 : ∀ x : ℤ_[p], Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) x ∈ N)
    (h21 : ∀ y : ℤ_[p], Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) y ∈ N) :
    N = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro A
  by_cases ha : IsUnit (A 0 0)
  · exact sl2_mem_of_unit_00 p N h12 h21 A ha
  · have hdet : IsUnit (A 0 0 * A 1 1 + -(A 0 1 * A 1 0)) := by
      have : A 0 0 * A 1 1 + -(A 0 1 * A 1 0) = 1 := by
        rw [← sub_eq_add_neg, ← Matrix.det_fin_two]
        exact A.det_coe
      rw [this]
      exact isUnit_one
    have hbc : IsUnit (-(A 0 1 * A 1 0)) := by
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hdet with had | hbc
      · exact absurd (isUnit_of_mul_isUnit_left had) ha
      · exact hbc
    have hc : IsUnit (A 1 0) := isUnit_of_mul_isUnit_right (by simpa using hbc.neg)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let T := Matrix.SpecialLinearGroup.transvection h01 (1 : ℤ_[p])
    let A' := T * A
    have hA'_00 : A' 0 0 = A 0 0 + A 1 0 := by
      simp [A', T, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
    have ha'_unit : IsUnit (A' 0 0) := by
      rw [hA'_00]
      have hc' : IsUnit ((A 0 0 + A 1 0) + -(A 0 0)) := by simpa using hc
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hc' with h | h
      · exact h
      · exact absurd (by simpa using h.neg) ha
    have hA'_mem : A' ∈ N := sl2_mem_of_unit_00 p N h12 h21 A' ha'_unit
    have hA : A = T⁻¹ * A' := by simp [A']
    rw [hA]
    exact N.mul_mem (N.inv_mem (h12 1)) hA'_mem

private lemma psl2_open_normal_prime_to_p_eq_top (p : ℕ) [Fact p.Prime]
    (N : Subgroup (PSL2 p)) [N.Normal] (hN_open : IsOpen (N : Set (PSL2 p)))
    (hN_idx : ¬ p ∣ N.index) : N = ⊤ := by
  let π : SL2 p →* PSL2 p := QuotientGroup.mk' (pmOne p)
  let M : Subgroup (SL2 p) := N.comap π
  have hM_open : IsOpen (M : Set (SL2 p)) :=
    hN_open.preimage continuous_quotient_mk'
  have hM_idx : ¬ p ∣ M.index := by
    rwa [Subgroup.index_comap_of_surjective N (QuotientGroup.mk'_surjective (pmOne p))]
  have hM_top : M = ⊤ := by
    apply sl2_eq_top_of_transvections p M
    · intro x
      exact transvection_mem_of_open_normal p M hM_open hM_idx (by decide) x
    · intro y
      exact transvection_mem_of_open_normal p M hM_open hM_idx (by decide) y
  rw [Subgroup.eq_top_iff']
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (pmOne p) q
  have hg : g ∈ M := hM_top ▸ Subgroup.mem_top g
  exact hg

theorem OMA.solution : type_of% @OMA.S_mo_457882.main := by
  intro p hp
  constructor
  · refine ⟨fun x y => ?_⟩
    apply Subtype.ext
    funext N
    have : N.1.Normal := N.2.1
    have htop : N.1 = ⊤ := psl2_open_normal_prime_to_p_eq_top p N.1 N.2.2.1 N.2.2.2
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x.1 N)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (y.1 N)
    rw [← ha, ← hb]
    exact QuotientGroup.eq.mpr (htop ▸ Subgroup.mem_top _)
  · rintro ⟨H, _, _, _, _, f, hf_cont, hf_surj, hcard, A, _, hncyc⟩
    let N : Subgroup (PSL2 p) := f.ker
    have hN_open : IsOpen (N : Set (PSL2 p)) :=
      (isOpen_discrete ({1} : Set H)).preimage hf_cont
    have hN_idx : ¬ p ∣ N.index := by
      have heq : N.index = Nat.card H := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
      rwa [heq]
    have hN_top : N = ⊤ := psl2_open_normal_prime_to_p_eq_top p N hN_open hN_idx
    have hsubH : Subsingleton H := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := hf_surj x
      obtain ⟨b, rfl⟩ := hf_surj y
      have ha : a ∈ N := hN_top ▸ Subgroup.mem_top a
      have hb : b ∈ N := hN_top ▸ Subgroup.mem_top b
      rw [MonoidHom.mem_ker.mp ha, MonoidHom.mem_ker.mp hb]
    have hcyc : IsCyclic A := ⟨⟨1, fun x => ⟨0, by simp [Subsingleton.elim x 1]⟩⟩⟩
    exact hncyc hcyc
