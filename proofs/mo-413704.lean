import OMAStatements.S_mo_413704
import Mathlib

open OMA.S_mo_413704
open scoped ComplexConjugate

private noncomputable def rootN (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma rootN_pow_N (N : ℕ) [NeZero N] : rootN N ^ N = 1 := by
  unfold rootN
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hN]
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma rootN_pow_mod (N : ℕ) [NeZero N] (m : ℕ) :
    rootN N ^ (m % N) = rootN N ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N]
  rw [pow_add, pow_mul, rootN_pow_N, one_pow, one_mul]

private lemma rootN_conj (N : ℕ) : conj (rootN N) = (rootN N)⁻¹ := by
  unfold rootN
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal]
  ring

private lemma rootN_pow_eq_one_iff (N : ℕ) [NeZero N] {m : ℕ} (hm : m < N) :
    rootN N ^ m = 1 ↔ m = 0 := by
  constructor
  · intro h1
    unfold rootN at h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : ((m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
          ((m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [← this, hn]
    have hdiv : (m : ℂ) / (N : ℂ) = (n : ℂ) :=
      mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) heq
    have hmul : (m : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv
    have hmul_int : (m : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    have hm_lt : (m : ℤ) < (N : ℤ) := by exact_mod_cast hm
    have hn_nn : 0 ≤ n := by nlinarith
    have hn_lt : n < 1 := by nlinarith
    have hn0 : n = 0 := by omega
    rw [hn0, zero_mul] at hmul_int
    exact_mod_cast hmul_int
  · rintro rfl
    simp

private lemma fourier_ortho (N : ℕ) [NeZero N] (k l : ZMod N) :
    innerPer N (fun x => rootN N ^ (k.val * x.val)) (fun x => rootN N ^ (l.val * x.val)) =
      if k = l then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold innerPer
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hterm : ∀ x : ZMod N,
        rootN N ^ (k.val * x.val) * conj (rootN N ^ (k.val * x.val)) = 1 := by
      intro x
      rw [map_pow, rootN_conj, ← inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _))]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    field_simp [hN_ne]
  · rw [if_neg hkl]
    let d : ZMod N := k - l
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hkl
    have hd_val_ne : d.val ≠ 0 := fun h0 => hd_ne ((ZMod.val_eq_zero d).mp h0)
    have hd_lt : d.val < N := ZMod.val_lt d
    let ω : ℂ := rootN N ^ d.val
    have hω_ne : ω ≠ 1 := fun h1 => hd_val_ne ((rootN_pow_eq_one_iff N hd_lt).mp h1)
    have hω_pow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← pow_mul, mul_comm, pow_mul, rootN_pow_N, one_pow]
    have hterm : ∀ x : ZMod N,
        rootN N ^ (k.val * x.val) * conj (rootN N ^ (l.val * x.val)) = ω ^ x.val := by
      intro x
      rw [map_pow, rootN_conj, ← inv_pow]
      dsimp only [ω]
      rw [← pow_mul]
      have hmod : (d.val * x.val + l.val * x.val) % N = (k.val * x.val) % N := by
        have hdl : (d.val + l.val) % N = k.val := by
          have := congrArg ZMod.val (sub_add_cancel k l)
          rw [ZMod.val_add] at this
          exact this
        rw [← add_mul, Nat.mul_mod, hdl, ← Nat.mul_mod]
      have heq_pow : rootN N ^ (d.val * x.val) * rootN N ^ (l.val * x.val) =
          rootN N ^ (k.val * x.val) := by
        rw [← pow_add, ← rootN_pow_mod, hmod, rootN_pow_mod]
      rw [← heq_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
    simp_rw [hterm]
    have hsum_range : ∑ x : ZMod N, ω ^ x.val = ∑ j ∈ Finset.range N, ω ^ j := by
      refine Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x₁ _ x₂ _ h => ZMod.val_injective N h)
        (fun j hj => ⟨(j : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [hsum_range]
    have hgeom := geom_sum_mul ω N
    rw [hω_pow, sub_self] at hgeom
    have hzero : ∑ j ∈ Finset.range N, ω ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    rw [hzero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N hN
  let v : ZMod N → (ZMod N → ℂ) := fun k x => rootN N ^ (k.val * x.val)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have hinner : innerPer N (∑ k : ZMod N, c k • v k) (v l) = c l := by
      unfold innerPer
      have hexp : ∑ x : ZMod N, (∑ k : ZMod N, c k • v k) x * conj (v l x) =
          ∑ k : ZMod N, c k * ∑ x : ZMod N, v k x * conj (v l x) := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hexp, Finset.mul_sum]
      have hterm : ∀ k : ZMod N,
          (1 / (N : ℂ)) * (c k * ∑ x : ZMod N, v k x * conj (v l x)) =
            c k * innerPer N (v k) (v l) := fun k => by unfold innerPer; ring
      simp_rw [hterm, fourier_ortho]
      simp
    rw [hc] at hinner
    have hzero : innerPer N (0 : ZMod N → ℂ) (v l) = 0 := by simp [innerPer]
    rw [hzero] at hinner
    exact hinner.symm
  let b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_pi, Fintype.card_zmod])
  have hb_eq : ∀ k, b k = v k := fun k => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro k
    refine ⟨Complex.I * (N : ℂ) * (rootN N ^ k.val - 1), ?_⟩
    rw [hb_eq]
    ext x
    simp only [diffOp, v, Pi.smul_apply, smul_eq_mul]
    have hshift : rootN N ^ (k.val * (x + 1).val) = rootN N ^ k.val * rootN N ^ (k.val * x.val) := by
      have hmod : (k.val * (x + 1).val) % N = (k.val + k.val * x.val) % N := by
        have hx1 : (x + 1).val = (x.val + 1) % N := by
          have h1 : (1 : ZMod N).val = 1 % N := ZMod.val_one'
          rw [ZMod.val_add, h1, Nat.add_mod_mod]
        rw [hx1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add, mul_one, add_comm]
      rw [← pow_add, ← rootN_pow_mod, hmod, rootN_pow_mod]
    rw [hshift]
    ring
  · intro k l
    rw [hb_eq, hb_eq]
    exact fourier_ortho N k l
  · intro k l
    rw [hb_eq, hb_eq]
    have hlit : innerLit N (v k) (v l) = innerPer N (v k) (v l) + 1 / (N : ℂ) := by
      unfold innerLit innerPer
      have h0 : v k 0 * conj (v l 0) = 1 := by simp [v]
      rw [h0, mul_add, mul_one]
    rw [hlit, fourier_ortho, add_sub_cancel_left]
    rw [one_div, norm_inv, Complex.norm_natCast, one_div]
