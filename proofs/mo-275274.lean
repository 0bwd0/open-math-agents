import OMAStatements.S_mo_275274
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_275274.main := by
  intro A _ _ _ q
  set N := Fintype.card A with hN
  have hNpos : 0 < N := Fintype.card_pos
  set s : ℂ := (Real.sqrt N : ℂ) with hs
  have hs2 : s * s = N := by
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs2
    exact (Nat.cast_ne_zero.2 hNpos.ne') hs2.symm
  set F := OMA.S_mo_275274.fourier q with hF
  -- the transposed characters
  let τ : A → AddChar A ℂ := fun c =>
    { toFun := fun b => q b c
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun b b' => by simp }
  have hτapp : ∀ c b, τ c b = q b c := fun _ _ => rfl
  have hτinj : Function.Injective τ := by
    intro c c' h
    by_contra hne
    obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := c - c')).2 (sub_ne_zero.2 hne)
    obtain ⟨b, rfl⟩ := q.surjective ψ
    apply hψ
    have hb : q b c = q b c' := by
      rw [← hτapp, ← hτapp, h]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hb]
    exact mul_inv_cancel₀ (AddChar.val_isUnit (q b) c').ne_zero
  have hτbij : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).2 ⟨hτinj, AddChar.card_eq.symm⟩
  let σ : Equiv.Perm A :=
    (q.toEquiv.trans (Equiv.neg _)).trans (Equiv.ofBijective τ hτbij).symm
  have hσ : ∀ a, τ (σ a) = -(q a) := by
    intro a
    show (Equiv.ofBijective τ hτbij) ((Equiv.ofBijective τ hτbij).symm (-(q a))) = _
    rw [Equiv.apply_symm_apply]
  -- F * F is the permutation matrix of σ
  have hFF : F * F = Matrix.of fun a c => if c = σ a then (1 : ℂ) else 0 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [hF, OMA.S_mo_275274.fourier]
    have : ∑ b, q a b / s * (q b c / s) = (∑ b, (q a + τ c) b) / (s * s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [AddChar.add_apply, hτapp]
      field_simp
    rw [this]
    by_cases hc : c = σ a
    · rw [if_pos hc, hc, hσ, add_neg_cancel]
      simp only [AddChar.zero_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hs2, div_self (Nat.cast_ne_zero.2 hNpos.ne')]
    · rw [if_neg hc]
      have hne : q a + τ c ≠ 0 := by
        intro h0
        apply hc
        apply hτinj
        rw [hσ]
        exact eq_neg_of_add_eq_zero_right h0
      rw [AddChar.sum_eq_zero_iff_ne_zero.2 hne, zero_div]
  have hpow : ∀ k : ℕ, (F * F) ^ k = Matrix.of fun a c => if c = (σ ^ k) a then (1 : ℂ) else 0 := by
    intro k
    induction k with
    | zero =>
      ext a c
      simp [Matrix.one_apply, eq_comm]
    | succ k ih =>
      rw [pow_succ, ih, hFF]
      ext a c
      rw [Matrix.mul_apply, Matrix.of_apply]
      simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ ((σ ^ k) a)]
      simp only [Finset.mem_univ, if_true, pow_succ', Equiv.Perm.mul_apply]
  have hσN : σ ^ N.factorial = 1 := by
    have := pow_card_eq_one (G := Equiv.Perm A) (x := σ)
    rwa [Fintype.card_perm] at this
  have hFpow : F ^ (2 * N.factorial) = 1 := by
    rw [pow_mul, sq, hpow, hσN]
    ext a c
    simp [Matrix.one_apply, eq_comm]
  have h2N : 0 < 2 * N.factorial := by positivity
  -- eigenvalues are roots of unity
  have hroot : ∀ z, IsRoot F.charpoly z → z ∈ nthRootsFinset (2 * N.factorial) (1 : ℂ) := by
    intro z hz
    rw [mem_nthRootsFinset h2N]
    have hzs := (Matrix.mem_spectrum_iff_isRoot_charpoly).2 hz
    have hsp := spectrum.pow_mem_pow F (2 * N.factorial) hzs
    have : Nonempty A := ⟨0⟩
    rw [hFpow, spectrum.one_eq] at hsp
    simpa using hsp
  have hne0 : F.charpoly ≠ 0 := (Matrix.charpoly_monic F).ne_zero
  have htrace : F.trace = ∑ z ∈ nthRootsFinset (2 * N.factorial) (1 : ℂ),
      (rootMultiplicity z F.charpoly : ℂ) * z := by
    rw [Matrix.trace_eq_sum_roots_charpoly,
      Finset.sum_multiset_count_of_subset _ (nthRootsFinset (2 * N.factorial) (1 : ℂ))]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [count_roots, nsmul_eq_mul]
    · intro z hz
      rw [Multiset.mem_toFinset, mem_roots hne0] at hz
      exact hroot z hz
  have htr2 : F.trace = (∑ a, q a a) / s := by
    rw [Matrix.trace, Finset.sum_div]
    rfl
  rw [← htrace, htr2, mul_div_cancel₀ _ hs0]
