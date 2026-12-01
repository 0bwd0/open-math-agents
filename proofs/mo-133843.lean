import OMAStatements.S_mo_133843
import Mathlib

open scoped InnerProductSpace

private lemma lp_norm_sum_single_two {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (s : Finset ι) :
    ‖∑ i ∈ s, lp.single (2 : ENNReal) i (f i)‖ ^ (2 : ℝ) = ∑ i ∈ s, ‖f i‖ ^ (2 : ℝ) := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  simpa using lp.norm_sum_single (E := fun _ : ι => ℝ) hp f s

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133843.main) := by
  classical
  intro hmain
  let H := ↥(lp (fun _ : ULift ℝ => ℝ) 2)
  have hnotfin : ¬ FiniteDimensional ℝ H := by
    intro hfin
    let d := Module.finrank ℝ H
    let f : Fin (d + 1) → H := fun k => lp.single 2 (ULift.up (k : ℝ)) (1 : ℝ)
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h0 := congr_arg (fun v : H => (v : ULift ℝ → ℝ) (ULift.up (k : ℝ))) hc
      simp only [lp.coeFn_zero, Pi.zero_apply] at h0
      have hsum : ((∑ j : Fin (d + 1), c j • f j : H) : ULift ℝ → ℝ) (ULift.up (k : ℝ)) = c k := by
        have hind : ∀ s : Finset (Fin (d + 1)),
            ((∑ j ∈ s, c j • f j : H) : ULift ℝ → ℝ) (ULift.up (k : ℝ)) =
              ∑ j ∈ s, c j * (f j : ULift ℝ → ℝ) (ULift.up (k : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, lp.coeFn_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
        rw [hind Finset.univ]
        simp only [f, lp.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp only [Pi.single_apply, ULift.up.injEq]
          split_ifs with heq
          · exfalso
            exact hjk (Fin.ext (Nat.cast_injective heq.symm))
          · simp
        · intro hkmem
          exact (hkmem (Finset.mem_univ k)).elim
      rw [hsum] at h0
      exact h0
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    change d + 1 ≤ d at hcard
    omega
  obtain ⟨e⟩ := hmain ℝ H hnotfin
  let toH : WeakSpace ℝ H ≃ₗ[ℝ] H := LinearEquiv.refl ℝ H
  let D := InnerProductSpace.toDual ℝ H
  let weakHomeo : WeakSpace ℝ H ≃ₜ WeakDual ℝ H :=
    { toFun := fun x => (WeakDual.toStrongDual).symm (D (toH x))
      invFun := fun g => toH.symm (D.symm (WeakDual.toStrongDual g))
      left_inv := fun x => D.symm_apply_apply (toH x)
      right_inv := fun g => D.apply_symm_apply (WeakDual.toStrongDual g)
      continuous_toFun := by
        apply WeakBilin.continuous_of_continuous_eval
        intro y
        have heq : (fun x : WeakSpace ℝ H =>
            (topDualPairing ℝ H) ((WeakDual.toStrongDual).symm (D (toH x))) y) =
            fun x : WeakSpace ℝ H => (topDualPairing ℝ H).flip x (D y) := by
          ext x
          change (D (toH x)) y = (D y) (toH x)
          rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
            real_inner_comm]
        rw [heq]
        exact WeakBilin.eval_continuous (topDualPairing ℝ H).flip (D y)
      continuous_invFun := by
        apply WeakBilin.continuous_of_continuous_eval
        intro f
        have heq : (fun g : WeakDual ℝ H =>
            (topDualPairing ℝ H).flip (toH.symm (D.symm (WeakDual.toStrongDual g))) f) =
            fun g : WeakDual ℝ H => (topDualPairing ℝ H) g (D.symm f) := by
          ext g
          change f (D.symm (WeakDual.toStrongDual g)) = (WeakDual.toStrongDual g) (D.symm f)
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
              (x := D.symm (WeakDual.toStrongDual g)) (y := f),
            real_inner_comm, InnerProductSpace.toDual_symm_apply]
        rw [heq]
        exact WeakBilin.eval_continuous (topDualPairing ℝ H) (D.symm f) }
  let B : ℕ → Set (WeakSpace ℝ H) := fun n => {x : WeakSpace ℝ H | ‖toH x‖ ≤ (n : ℝ)}
  have hB_compact : ∀ n : ℕ, IsCompact (B n) := by
    intro n
    have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (n : ℝ)) :=
      WeakDual.isCompact_closedBall 0 (n : ℝ)
    have himg : weakHomeo.symm '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (n : ℝ)) = B n := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, B,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨g, hg, rfl⟩
        change ‖D.symm (WeakDual.toStrongDual g)‖ ≤ (n : ℝ)
        rwa [D.symm.norm_map]
      · intro hx
        refine ⟨weakHomeo x, ?_, weakHomeo.left_inv x⟩
        change ‖D (toH x)‖ ≤ (n : ℝ)
        rwa [D.norm_map]
    rw [← himg]
    exact hcomp.image weakHomeo.symm.continuous
  let K : ℕ → Set (WeakSpace ℝ H) := fun n => Subtype.val '' (e '' B n)
  have hK_compact : ∀ n : ℕ, IsCompact (K n) := fun n =>
    ((hB_compact n).image e.continuous).image continuous_subtype_val
  have hK_zero : ∀ n : ℕ, (0 : WeakSpace ℝ H) ∉ K n := by
    intro n ⟨y, _, hy⟩
    exact y.2 hy
  have hK_cover : ∀ x : WeakSpace ℝ H, x ≠ 0 → ∃ n : ℕ, x ∈ K n := by
    intro x hx
    let y : {z : WeakSpace ℝ H // z ≠ 0} := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖toH (e.symm y)‖
    refine ⟨n, y, ⟨e.symm y, hn, e.apply_symm_apply y⟩, rfl⟩
  have hF_exists : ∀ n : ℕ, ∃ I : Finset (StrongDual ℝ H),
      {x : WeakSpace ℝ H | ∀ f ∈ I, f (toH x) = 0} ⊆ (K n)ᶜ := by
    intro n
    have hopen : IsOpen (K n)ᶜ := (hK_compact n).isClosed.isOpen_compl
    have h0mem : (0 : WeakSpace ℝ H) ∈ (K n)ᶜ := hK_zero n
    change IsOpen (X := WeakBilin (topDualPairing ℝ H).flip) (K n)ᶜ at hopen
    rw [show (WeakBilin.instTopologicalSpace (topDualPairing ℝ H).flip) =
        TopologicalSpace.induced (fun (x : WeakBilin (topDualPairing ℝ H).flip) y =>
          (topDualPairing ℝ H).flip x y) Pi.topologicalSpace from rfl] at hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hVopen, hVeq⟩ := hopen
    have h0V : (fun y : StrongDual ℝ H => (topDualPairing ℝ H).flip (toH 0) y) ∈ V := by
      change (0 : WeakSpace ℝ H) ∈ (fun (x : WeakSpace ℝ H) y => (topDualPairing ℝ H).flip (toH x) y) ⁻¹' V
      rw [show (fun (x : WeakSpace ℝ H) y => (topDualPairing ℝ H).flip (toH x) y) ⁻¹' V = (K n)ᶜ from hVeq]
      exact h0mem
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨I, u, hu, hIsub⟩ := hVopen _ h0V
    refine ⟨I, fun x hx => ?_⟩
    have hxV : x ∈ (fun (x : WeakSpace ℝ H) y => (topDualPairing ℝ H).flip (toH x) y) ⁻¹' V := by
      apply hIsub
      intro f hf
      have hfx : (topDualPairing ℝ H).flip (toH x) f = 0 := hx f hf
      have h0fx : (topDualPairing ℝ H).flip (toH 0) f = 0 := by
        change f 0 = 0
        exact map_zero f
      dsimp only
      rw [hfx, ← h0fx]
      exact (hu f hf).2
    rwa [show (fun (x : WeakSpace ℝ H) y => (topDualPairing ℝ H).flip (toH x) y) ⁻¹' V = (K n)ᶜ from hVeq] at hxV
  choose I hI using hF_exists
  have hsupp_countable : ∀ f : StrongDual ℝ H,
      ({i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0}).Countable := by
    intro f
    have hsub : {i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0} ⊆
        ⋃ k : ℕ, {i : ULift ℝ | (1 : ℝ) / ((k : ℝ) + 1) < |f (lp.single 2 i (1 : ℝ))|} := by
      intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      have hpos : 0 < |f (lp.single 2 i (1 : ℝ))| := abs_pos.2 hi
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.2 ⟨k, hk⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun k => ?_)
    have hfin : ({i : ULift ℝ | (1 : ℝ) / ((k : ℝ) + 1) < |f (lp.single 2 i (1 : ℝ))|}).Finite := by
      by_contra hinf
      have hinf' : ({i : ULift ℝ | (1 : ℝ) / ((k : ℝ) + 1) < |f (lp.single 2 i (1 : ℝ))|}).Infinite := hinf
      obtain ⟨N, hN⟩ := exists_nat_gt (((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2)
      obtain ⟨S, hSsub, hScard⟩ := hinf'.exists_subset_card_eq N
      let sgn : ULift ℝ → ℝ := fun i => if 0 ≤ f (lp.single 2 i (1 : ℝ)) then 1 else -1
      let u : H := ∑ i ∈ S, lp.single 2 i (sgn i)
      have hnorm2 : ‖u‖ ^ (2 : ℝ) = (N : ℝ) := by
        rw [lp_norm_sum_single_two]
        have h1 : ∀ i ∈ S, ‖sgn i‖ ^ (2 : ℝ) = 1 := by
          intro i _
          dsimp [sgn]
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      have hnorm_sq : ‖u‖ ^ 2 = (N : ℝ) := by
        simpa using hnorm2
      have hfu_lower : (N : ℝ) / ((k : ℝ) + 1) ≤ f u := by
        have hmap : f u = ∑ i ∈ S, |f (lp.single 2 i (1 : ℝ))| := by
          dsimp [u]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsmul : lp.single (2 : ENNReal) i (sgn i) =
              sgn i • lp.single (E := fun _ : ULift ℝ => ℝ) (2 : ENNReal) i (1 : ℝ) := by
            ext j
            simp [lp.single_apply, Pi.single_apply]
          rw [hsmul, map_smul, smul_eq_mul]
          dsimp [sgn]
          split_ifs with hpos
          · rw [one_mul, abs_of_nonneg hpos]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
        rw [hmap]
        have hterm : ∀ i ∈ S, (1 : ℝ) / ((k : ℝ) + 1) ≤ |f (lp.single 2 i (1 : ℝ))| := fun i hi =>
          le_of_lt (hSsub hi)
        calc
          (N : ℝ) / ((k : ℝ) + 1) = ∑ _i ∈ S, (1 : ℝ) / ((k : ℝ) + 1) := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ i ∈ S, |f (lp.single 2 i (1 : ℝ))| := Finset.sum_le_sum hterm
      have hfu_upper : f u ≤ ‖f‖ * ‖u‖ :=
        le_trans (le_abs_self _) (f.le_opNorm u)
      have hcomb : (N : ℝ) / ((k : ℝ) + 1) ≤ ‖f‖ * ‖u‖ := le_trans hfu_lower hfu_upper
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hN_mul : (N : ℝ) ≤ ((k : ℝ) + 1) * (‖f‖ * ‖u‖) := by
        have h := (div_le_iff₀ hkpos).1 hcomb
        linarith
      have hsq : (N : ℝ) ^ 2 ≤ (((k : ℝ) + 1) * (‖f‖ * ‖u‖)) ^ 2 := by
        nlinarith [sq_nonneg (N : ℝ), norm_nonneg f, norm_nonneg u]
      have hsq2 : (N : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2 * (N : ℝ) := by
        calc
          (N : ℝ) ^ 2 ≤ (((k : ℝ) + 1) * (‖f‖ * ‖u‖)) ^ 2 := hsq
          _ = ((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2 * (‖u‖ ^ 2) := by ring
          _ = ((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2 * (N : ℝ) := by rw [hnorm_sq]
      have hNpos : (0 : ℝ) < N := by
        have h0 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2 := by positivity
        linarith
      have hcontra : (N : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ‖f‖ ^ 2 := by
        nlinarith
      linarith
    exact hfin.countable
  have hall_countable : (⋃ n : ℕ, ⋃ f ∈ I n, {i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0}).Countable := by
    refine Set.countable_iUnion fun n => ?_
    refine Set.Countable.biUnion (I n).countable_toSet fun f _ => hsupp_countable f
  have hreal_countable : (ULift.down '' (⋃ n : ℕ, ⋃ f ∈ I n, {i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0})).Countable :=
    hall_countable.image ULift.down
  have hexists : ∃ r : ℝ, r ∉ ULift.down '' (⋃ n : ℕ, ⋃ f ∈ I n, {i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0}) := by
    by_contra hno
    push Not at hno
    have huniv : (Set.univ : Set ℝ).Countable :=
      hreal_countable.mono (fun r _ => hno r)
    exact Cardinal.not_countable_real huniv
  obtain ⟨r, hr⟩ := hexists
  let i0 : ULift ℝ := ULift.up r
  have hi0 : i0 ∉ ⋃ n : ℕ, ⋃ f ∈ I n, {i : ULift ℝ | f (lp.single 2 i (1 : ℝ)) ≠ 0} := by
    intro hmem
    exact hr ⟨i0, hmem, rfl⟩
  let v : H := lp.single 2 i0 (1 : ℝ)
  have hv_ne : toH.symm v ≠ 0 := by
    intro hzero
    have hnorm : ‖v‖ = 1 := by
      have h := lp.norm_single (E := fun _ : ULift ℝ => ℝ) (by norm_num : (0 : ENNReal) < 2) i0 (1 : ℝ)
      change ‖v‖ = ‖(1 : ℝ)‖ at h
      rw [h]
      norm_num
    have hv0 : v = 0 := hzero
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨n, hn⟩ := hK_cover (toH.symm v) hv_ne
  have hv_in : toH.symm v ∈ (K n)ᶜ := by
    apply hI n
    intro f hf
    by_contra hfn0
    exact hi0 (Set.mem_iUnion.2 ⟨n, Set.mem_biUnion hf hfn0⟩)
  exact hv_in hn
