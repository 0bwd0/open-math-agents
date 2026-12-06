import OMAReductions.R_PartitionParity_subbarao_even_R1_H1_R1
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic

/-! # Frobenius Divergence of Completely Split Primes

We prove `OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H2`: for any monic integer polynomial `f`
of degree at least `1` with squarefree rational image, any `M ≥ 1`, and any real bound `B`, there
exists a finite set `s` of primes not dividing `M` that split `f` into distinct linear factors
modulo `p` with `∑ p ∈ s, 1 / p ≥ B`.

Proof strategy (via Dedekind zeta residue / ideal norm asymptotics):
1. Pass to the splitting field `K` of `f` over `ℚ` (a `NumberField`), lift the distinct roots of
   `f` to the ring of integers `𝓞 K`, and form the nonzero nonzero-norm discriminant product `D`.
2. Show that any prime `p` not dividing `N₀ = |(Algebra.norm ℤ D)|` that admits a degree-1 prime
   ideal `𝔓` in `𝓞 K` (`Ideal.absNorm 𝔓 = p`) forces `f mod p ∣ X ^ p - X`.
3. Combine `NumberField.Ideal.tendsto_norm_le_div_atTop₀` (`NumberField.dedekindZeta_residue_pos`)
   with summation by parts to show `∑ I : absNorm I ≤ X, 1 / absNorm I → ∞`, while a finite
   Euler product bounds it by `exp (2 * ∑ Q prime, absNorm Q ≤ X, 1 / absNorm Q)`, forcing the
   degree-1 splitting primes to have divergent reciprocal sum.
-/

open Filter Polynomial
open scoped Classical BigOperators Topology NumberField

namespace FrobeniusSplitH2

private lemma multiset_prod_eq_finset_prod_count {M : Type*} [DecidableEq M] [CommMonoid M]
    (m : Multiset M) (t : Finset M) (hm : ∀ x ∈ m, x ∈ t) :
    m.prod = ∏ x ∈ t, x ^ m.count x := by
  induction m using Multiset.induction_on with
  | empty =>
    simp
  | @cons a m ih =>
    have ha : a ∈ t := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ x ∈ m, x ∈ t := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, ih hm', ← Finset.mul_prod_erase t (fun x => x ^ m.count x) ha,
      ← Finset.mul_prod_erase t (fun x => x ^ (a ::ₘ m).count x) ha]
    rw [Multiset.count_cons_self, pow_succ']
    rw [mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    rw [Multiset.count_cons_of_ne hne]

private lemma geom_sum_le_exp_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (n : ℕ) :
    ∑ e ∈ Finset.range n, t ^ e ≤ Real.exp (2 * t) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hmul : (1 - t) * ∑ e ∈ Finset.range n, t ^ e ≤ 1 := by
    induction n with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero]
      have : (1 - t) * ((∑ i ∈ Finset.range k, t ^ (i + 1)) + 1) =
          1 - t + t * ((1 - t) * ∑ i ∈ Finset.range k, t ^ i) := by
        simp only [pow_succ', ← Finset.mul_sum]
        ring
      rw [this]
      nlinarith
  have hsum_le : ∑ e ∈ Finset.range n, t ^ e ≤ 1 / (1 - t) :=
    (le_div_iff₀ h1t_pos).mpr (by linarith)
  have hdiv_le : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ h1t_pos]
    nlinarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    linarith [Real.add_one_le_exp (2 * t)]
  linarith

private lemma inv_sq_Ico_sum_le (k : ℕ) :
    ∑ p ∈ Finset.Ico 2 (k + 2), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
        1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hm1.ne' hm2.ne', one_mul, mul_one]
      have hnum : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      rw [hnum]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm1 hm2) ?_
      push_cast
      nlinarith
    have hsub : (m + 1 + 1 : ℕ) = m + 2 := by omega
    rw [hsub]
    linarith

private lemma inv_sq_Icc_sum_le (X : ℕ) :
    ∑ p ∈ Finset.Icc 2 X, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  by_cases hX : X < 2
  · have hemp : Finset.Icc 2 X = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, X + 1 = k + 2 := ⟨X - 1, by omega⟩
    have hIcc : Finset.Icc 2 X = Finset.Ico 2 (k + 2) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc]
    have hle := inv_sq_Ico_sum_le k
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma summation_by_parts_id (X k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Ico 1 X,
        (if k ≤ n then (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) else 0) =
      if k ≤ X then 1 / (k : ℝ) - 1 / (X : ℝ) else 0 := by
  induction X with
  | zero =>
    simp [show ¬ k ≤ 0 by omega]
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hk1 : k ≤ 1
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp
      · simp [hk1]
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Ico_succ_top hm1, ih]
      by_cases hkm : k ≤ m
      · have hkm1 : k ≤ m + 1 := by omega
        rw [if_pos hkm, if_pos hkm, if_pos hkm1]
        ring
      · rw [if_neg hkm, if_neg hkm, zero_add]
        by_cases hkm1 : k ≤ m + 1
        · have hk_eq : k = m + 1 := by omega
          subst hk_eq
          simp
        · simp [hkm1]

private lemma harmonic_block_ge (X₀ k : ℕ) (hX₀ : 1 ≤ X₀) :
    (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Ico X₀ (2 ^ k * X₀), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    let B := 2 ^ m * X₀
    have hpow : 2 ^ (m + 1) * X₀ = 2 * B := by
      dsimp [B]
      rw [pow_succ']
      ring
    have hm1 : X₀ ≤ B := by
      dsimp [B]
      simpa using Nat.mul_le_mul_right X₀ (Nat.one_le_pow m 2 (by norm_num))
    have hm2 : B ≤ 2 * B := by omega
    have hsplit : ∑ n ∈ Finset.Ico X₀ (2 * B), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (∑ n ∈ Finset.Ico X₀ B, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) +
        (∑ n ∈ Finset.Ico B (2 * B), (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (Finset.sum_Ico_consecutive _ hm1 hm2).symm
    have hblock : (1 : ℝ) / 2 ≤
        ∑ n ∈ Finset.Ico B (2 * B), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hB_pos : 0 < B := Nat.mul_pos (pow_pos (by norm_num) m) hX₀
      have hterm : ∀ n ∈ Finset.Ico B (2 * B),
          (1 : ℝ) / ((2 * B : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        intro n hn
        have hn_lt : n < 2 * B := (Finset.mem_Ico.mp hn).2
        have hn1 : n + 1 ≤ 2 * B := hn_lt
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast hn1
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
      have hcard : 2 * B - B = B := by omega
      rw [hcard] at hsum_ge
      have heq : ((B : ℕ) : ℝ) * (1 / ((2 * B : ℕ) : ℝ)) = 1 / 2 := by
        have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
        push_cast
        field_simp
      linarith
    rw [hpow, hsplit]
    have hcast : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    rw [hcast]
    have h_ih : (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Ico X₀ B, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := ih
    linarith

private lemma dvd_X_pow_sub_X_of_absNorm_eq_prime {K : Type*} [Field K] [NumberField K]
    {f : Polynomial ℤ} {R : Finset (𝓞 K)}
    (hf_prod : Polynomial.map (algebraMap ℤ (𝓞 K)) f = ∏ α ∈ R, (Polynomial.X - Polynomial.C α))
    {D : 𝓞 K} (hD_mem : ∀ {α β : 𝓞 K}, α ∈ R → β ∈ R → α ≠ β → (α - β) ∣ D)
    {p : ℕ} (hp : p.Prime) (hpD : ¬ p ∣ (Algebra.norm ℤ D).natAbs)
    {𝔓 : Ideal (𝓞 K)} (h𝔓 : Ideal.absNorm 𝔓 = p) :
    Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X := by
  have h𝔓_ne_zero : Ideal.absNorm 𝔓 ≠ 0 := by
    rw [h𝔓]
    exact hp.ne_zero
  have : Finite (𝓞 K ⧸ 𝔓) := (Ideal.absNorm_ne_zero_iff 𝔓).mp h𝔓_ne_zero
  let _ : Fintype (𝓞 K ⧸ 𝔓) := Fintype.ofFinite (𝓞 K ⧸ 𝔓)
  have hcard : Fintype.card (𝓞 K ⧸ 𝔓) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact h𝔓
  let e : (𝓞 K ⧸ 𝔓) ≃+* ZMod p := (ZMod.ringEquivOfPrime (𝓞 K ⧸ 𝔓) hp hcard).symm
  let π : 𝓞 K →+* ZMod p := e.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  have hπ_comp : π.comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hf_mod : Polynomial.map (Int.castRingHom (ZMod p)) f =
      ∏ α ∈ R, (Polynomial.X - Polynomial.C (π α)) := by
    rw [← hπ_comp, ← Polynomial.map_map, hf_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun α _ => ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hinj : ∀ α ∈ R, ∀ β ∈ R, α ≠ β → π α ≠ π β := by
    intro α hα β hβ hne hEq
    have hsub0 : π (α - β) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hq0 : Ideal.Quotient.mk 𝔓 (α - β) = 0 := e.injective (by simpa [π] using hsub0)
    have hmem_sub : α - β ∈ 𝔓 := Ideal.Quotient.eq_zero_iff_mem.mp hq0
    have hmem_D : D ∈ 𝔓 := 𝔓.mem_of_dvd (hD_mem hα hβ hne) hmem_sub
    have hdvd_norm : (p : ℤ) ∣ Algebra.norm ℤ D := by
      rw [← h𝔓]
      exact Ideal.absNorm_dvd_norm_of_mem hmem_D
    exact hpD (Int.natCast_dvd.mp hdvd_norm)
  rw [hf_mod]
  have : Fact p.Prime := ⟨hp⟩
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro α hα β hβ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj α hα β hβ hne)))
  · intro α _
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, ZMod.pow_card, sub_self]

private lemma card_primes_over_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ Q ∈ S, Q.IsPrime ∧ (p : 𝓞 K) ∈ Q) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hJ_norm : Ideal.absNorm J = p ^ Module.finrank ℤ (𝓞 K) := Ideal.absNorm_span_natCast p
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    apply pow_ne_zero (Module.finrank ℤ (𝓞 K)) hp.ne_zero
    rw [← hJ_norm, hbot, Ideal.absNorm_bot]
  let F := UniqueFactorizationMonoid.normalizedFactors J
  have hF_prod : F.prod = J := Ideal.prod_normalizedFactors_eq_self hJ_ne_bot
  have hF_norm_ge : ∀ Q ∈ F, p ≤ Ideal.absNorm Q := by
    intro Q hQ
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ_ne_top : Q ≠ ⊤ := by
      rw [← Ideal.one_eq_top]
      exact hQ_prime.ne_one
    have hQ_norm_ne_one : Ideal.absNorm Q ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]
      exact hQ_ne_top
    have hQ_dvd_J : Q ∣ J := by
      rw [← hF_prod]
      exact Multiset.dvd_prod hQ
    have hQ_norm_dvd : Ideal.absNorm Q ∣ p ^ Module.finrank ℤ (𝓞 K) := by
      rw [← hJ_norm]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hQ_dvd_J)
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hQ_norm_dvd
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      rw [hm0', pow_zero] at hm_eq
      exact hQ_norm_ne_one hm_eq
    rw [hm_eq]
    exact Nat.le_self_pow hm_pos.ne' p
  have hpow_le : p ^ F.card ≤ p ^ Module.finrank ℤ (𝓞 K) := by
    calc p ^ F.card
        = (F.map fun _ => p).prod := by simp
      _ ≤ (F.map Ideal.absNorm).prod := by
          refine Multiset.prod_map_le_prod_map₀ _ _ (fun Q _ => Nat.zero_le _) fun Q hQ => ?_
          exact hF_norm_ge Q hQ
      _ = Ideal.absNorm F.prod := by rw [map_multiset_prod]
      _ = p ^ Module.finrank ℤ (𝓞 K) := by rw [hF_prod, hJ_norm]
  have hF_card_le : F.card ≤ Module.finrank ℤ (𝓞 K) :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hS_sub : S ⊆ F.toFinset := by
    intro Q hQ
    obtain ⟨hQp, hpQ⟩ := hS Q hQ
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ_ne_bot]
    refine ⟨hQp, ?_⟩
    exact (Ideal.span_singleton_le_iff_mem Q).mpr hpQ
  calc S.card
      ≤ F.toFinset.card := Finset.card_le_card hS_sub
    _ ≤ F.card := Multiset.toFinset_card_le F
    _ ≤ Module.finrank ℤ (𝓞 K) := hF_card_le

private lemma exists_large_ideal_inv_sum (K : Type*) [Field K] [NumberField K] (U : ℝ) :
    ∃ X : ℕ, 1 ≤ X ∧
      U < ∑ I ∈ (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) X).toFinset,
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ := by
  let Iset : ℕ → Finset (nonZeroDivisors (Ideal (𝓞 K))) := fun n =>
    (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) n).toFinset
  have hmem_Iset : ∀ {n : ℕ} {I : nonZeroDivisors (Ideal (𝓞 K))},
      I ∈ Iset n ↔ Ideal.absNorm I.1 ≤ n := by
    intro n I
    simp [Iset]
  let L : ℝ := NumberField.dedekindZeta_residue K
  have hL_pos : 0 < L := NumberField.dedekindZeta_residue_pos K
  have hL_half_pos : 0 < L / 2 := half_pos hL_pos
  have htend : Filter.Tendsto (fun s : ℝ =>
      (Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s} : ℝ) / s)
      Filter.atTop (𝓝 L) := by
    simpa [L, NumberField.dedekindZeta_residue_def] using
      NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have hev := htend.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let X₀ : ℕ := max 1 (Nat.ceil S₀)
  have hX₀_pos : 1 ≤ X₀ := le_max_left 1 _
  have hA_lower : ∀ n : ℕ, X₀ ≤ n → (L / 2) * (n : ℝ) ≤ ((Iset n).card : ℝ) := by
    intro n hn
    have hS₀_le : S₀ ≤ (n : ℝ) := by
      have : Nat.ceil S₀ ≤ n := le_trans (le_max_right 1 _) hn
      exact le_trans (Nat.le_ceil S₀) (by exact_mod_cast this)
    have hdiv := hS₀ (n : ℝ) hS₀_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < X₀) hn)
    have hcard_eq : Nat.card {I : nonZeroDivisors (Ideal (𝓞 K)) //
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (n : ℝ)} =
        (Iset n).card := by
      let e1 : {I : nonZeroDivisors (Ideal (𝓞 K)) //
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (n : ℝ)} ≃
          {I : nonZeroDivisors (Ideal (𝓞 K)) // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} :=
        Equiv.subtypeEquivRight fun _ => Nat.cast_le
      rw [Nat.card_congr e1]
      let e2 : {I : nonZeroDivisors (Ideal (𝓞 K)) // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} ≃
          {I // I ∈ Iset n} :=
        Equiv.subtypeEquivRight fun I => (hmem_Iset).symm
      rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcard_eq, lt_div_iff₀ hn_pos] at hdiv
    exact le_of_lt hdiv
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (4 * (max U 0 + 1)) / L < (k : ℝ) :=
    exists_nat_gt _
  let X : ℕ := 2 ^ k * X₀
  have hX_ge_X₀ : X₀ ≤ X := Nat.le_mul_of_pos_left X₀ (pow_pos (by norm_num) k)
  have hX_ge_1 : 1 ≤ X := le_trans hX₀_pos hX_ge_X₀
  refine ⟨X, hX_ge_1, ?_⟩
  have hinv_ge : ∀ I ∈ Iset X,
      ∑ n ∈ Finset.Ico 1 X,
        (if Ideal.absNorm I.1 ≤ n then (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) else 0) ≤
      (Ideal.absNorm I.1 : ℝ)⁻¹ := by
    intro I hI
    have hI_pos : 1 ≤ Ideal.absNorm I.1 := Ideal.absNorm_pos_of_nonZeroDivisors I
    have hI_le : Ideal.absNorm I.1 ≤ X := hmem_Iset.mp hI
    rw [summation_by_parts_id X (Ideal.absNorm I.1) hI_pos, if_pos hI_le, one_div]
    have hXinv : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
    linarith
  have hsum_ge := Finset.sum_le_sum hinv_ge
  rw [Finset.sum_comm] at hsum_ge
  have hsplit_inner : ∀ n ∈ Finset.Ico 1 X,
      (∑ I ∈ Iset X, if Ideal.absNorm I.1 ≤ n then (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) else 0) =
      ((Iset n).card : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn_lt : n < X := (Finset.mem_Ico.mp hn).2
    have hsub : Iset n ⊆ Iset X := by
      intro I hI
      exact hmem_Iset.mpr (le_trans (hmem_Iset.mp hI) hn_lt.le)
    have hfilt : (Iset X).filter (fun I => Ideal.absNorm I.1 ≤ n) = Iset n := by
      ext I
      simp only [Finset.mem_filter, hmem_Iset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨le_trans h hn_lt.le, h⟩⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hsplit_inner] at hsum_ge
  have htail_le :
      (∑ n ∈ Finset.Ico X₀ X, ((Iset n).card : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) ≤
      (∑ n ∈ Finset.Ico 1 X, ((Iset n).card : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hX₀_pos) ?_
    intro n hn _
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n)
    exact mul_nonneg (Nat.cast_nonneg _) hdiff
  have hlower_block :
      (L / 2) * ∑ n ∈ Finset.Ico X₀ X, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Ico X₀ X, ((Iset n).card : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnX₀ : X₀ ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < X₀) hnX₀)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
        1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne', one_mul, mul_one]
      have hnum : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by
        push_cast
        ring
      rw [hnum]
    rw [hdiff]
    calc (L / 2) * (1 / ((n + 1 : ℕ) : ℝ))
        = ((L / 2) * (n : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
          field_simp
      _ ≤ ((Iset n).card : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
          exact mul_le_mul_of_nonneg_right (hA_lower n hnX₀) (by positivity)
  have hharm := harmonic_block_ge X₀ k hX₀_pos
  have hk_bound : U < (L / 2) * ((k : ℝ) / 2) := by
    have hk' : 4 * (max U 0 + 1) < (k : ℝ) * L := (div_lt_iff₀ hL_pos).mp hk
    have : max U 0 + 1 ≤ (L / 2) * ((k : ℝ) / 2) := by linarith
    have hU_le : U ≤ max U 0 := le_max_left U 0
    linarith
  have hmul_harm : (L / 2) * ((k : ℝ) / 2) ≤
      (L / 2) * ∑ n ∈ Finset.Ico X₀ X, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hharm hL_half_pos.le
  change U < ∑ I ∈ Iset X, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹
  linarith

private lemma ideal_inv_sum_le_exp_prime_sum (K : Type*) [Field K] [NumberField K] (X : ℕ) :
    let Iset := (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) X).toFinset
    let Pset := (Iset.image Subtype.val).filter (fun Q : Ideal (𝓞 K) => Q.IsPrime)
    ∑ I ∈ Iset, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ ≤
      Real.exp (2 * ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹) := by
  intro Iset Pset
  have hP_props : ∀ Q ∈ Pset, Q.IsPrime ∧ Q ≠ ⊥ ∧ 2 ≤ Ideal.absNorm Q ∧ Ideal.absNorm Q ≤ X := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_image] at hQ
    rcases hQ with ⟨⟨I, hI, rfl⟩, hQ_prime⟩
    have hI_le : Ideal.absNorm I.1 ≤ X := by simpa [Iset] using hI
    have hQ_ne_bot : I.1 ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    have hQ_max : I.1.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
    have hQ_ne_top : I.1 ≠ ⊤ := hQ_max.ne_top
    have hQ_ne_zero : Ideal.absNorm I.1 ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    have hQ_ne_one : Ideal.absNorm I.1 ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]
      exact hQ_ne_top
    refine ⟨hQ_prime, hQ_ne_bot, by omega, hI_le⟩
  have hI_factors : ∀ I ∈ Iset,
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I.1, Q ∈ Pset := by
    intro I hI Q hQ
    have hI_le : Ideal.absNorm I.1 ≤ X := by simpa [Iset] using hI
    have hI_ne_bot : I.1 ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQ_prime
    have hQ_ne_bot : Q ≠ ⊥ := hQ_prime.ne_zero
    have hQ_nz : Q ∈ nonZeroDivisors (Ideal (𝓞 K)) := by
      rwa [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
    have hQ_dvd : Q ∣ I.1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    have hQ_norm_dvd : Ideal.absNorm Q ∣ Ideal.absNorm I.1 :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hQ_dvd)
    have hQ_norm_le : Ideal.absNorm Q ≤ X :=
      le_trans (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hQ_norm_dvd) hI_le
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨⟨Q, hQ_nz⟩, by simpa [Iset] using hQ_norm_le, rfl⟩, hQ_isPrime⟩
  have hI_prod_factors : ∀ I ∈ Iset,
      I.1 = ∏ Q ∈ Pset, Q ^ ((UniqueFactorizationMonoid.normalizedFactors I.1).count Q) := by
    intro I hI
    have hI_ne_bot : I.1 ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI_ne_bot]
    exact multiset_prod_eq_finset_prod_count _ Pset (hI_factors I hI)
  have hI_count_le : ∀ I ∈ Iset, ∀ Q ∈ Pset,
      (UniqueFactorizationMonoid.normalizedFactors I.1).count Q ≤ X := by
    intro I hI Q hQ
    have hI_le : Ideal.absNorm I.1 ≤ X := by simpa [Iset] using hI
    let c := (UniqueFactorizationMonoid.normalizedFactors I.1).count Q
    have hpow_dvd_prod : Q ^ c ∣ I.1 := by
      conv_rhs => rw [hI_prod_factors I hI]
      exact Finset.dvd_prod_of_mem (fun Q' => Q' ^ ((UniqueFactorizationMonoid.normalizedFactors I.1).count Q')) hQ
    have hpow_norm_dvd : (Ideal.absNorm Q) ^ c ∣ Ideal.absNorm I.1 := by
      rw [← map_pow Ideal.absNorm Q c]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hpow_dvd_prod)
    have hQ_ge2 : 2 ≤ Ideal.absNorm Q := (hP_props Q hQ).2.2.1
    have h2pow_le : 2 ^ c ≤ X :=
      le_trans (Nat.pow_le_pow_left hQ_ge2 c)
        (le_trans (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hpow_norm_dvd) hI_le)
    have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
    omega
  let PSub := {Q : Ideal (𝓞 K) // Q ∈ Pset}
  let φ : nonZeroDivisors (Ideal (𝓞 K)) → (PSub → ℕ) := fun I Q =>
    (UniqueFactorizationMonoid.normalizedFactors I.1).count Q.1
  have hI_eq_prod : ∀ I ∈ Iset,
      I.1 = ∏ Q : PSub, Q.1 ^ (φ I Q) := by
    intro I hI
    rw [hI_prod_factors I hI]
    exact Finset.prod_subtype Pset (fun _ => Iff.rfl) fun Q =>
      Q ^ (UniqueFactorizationMonoid.normalizedFactors I.1).count Q
  have hφ_inj : Set.InjOn φ (Iset : Set (nonZeroDivisors (Ideal (𝓞 K)))) := by
    intro I₁ hI₁ I₂ hI₂ hEq
    ext1
    rw [hI_eq_prod I₁ hI₁, hI_eq_prod I₂ hI₂]
    refine Finset.prod_congr rfl fun Q _ => ?_
    rw [congr_fun hEq Q]
  have hφ_mem : φ '' (Iset : Set (nonZeroDivisors (Ideal (𝓞 K)))) ⊆
      (Fintype.piFinset (fun _ : PSub => Finset.range (X + 1)) : Set (PSub → ℕ)) := by
    rintro g ⟨I, hI, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro Q
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hI_count_le I hI Q.1 Q.2))
  have hI_norm_eq : ∀ I ∈ Iset,
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ =
      ∏ Q : PSub, ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ (φ I Q) := by
    intro I hI
    have hnorm : Ideal.absNorm I.1 = ∏ Q : PSub, (Ideal.absNorm Q.1) ^ (φ I Q) := by
      conv_lhs => rw [hI_eq_prod I hI]
      rw [map_prod Ideal.absNorm]
      refine Finset.prod_congr rfl fun Q _ => ?_
      rw [map_pow Ideal.absNorm]
    rw [hnorm]
    push_cast
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun Q _ => ?_
    rw [inv_pow]
  have hsum_image :
      ∑ I ∈ Iset, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ =
      ∑ g ∈ Iset.image φ, ∏ Q : PSub, ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ (g Q) := by
    rw [Finset.sum_image (fun I₁ hI₁ I₂ hI₂ hEq => hφ_inj hI₁ hI₂ hEq)]
    exact Finset.sum_congr rfl hI_norm_eq
  have hsub_finset : Iset.image φ ⊆ Fintype.piFinset (fun _ : PSub => Finset.range (X + 1)) := by
    intro g hg
    rw [Finset.mem_image] at hg
    rcases hg with ⟨I, hI, rfl⟩
    exact hφ_mem ⟨I, hI, rfl⟩
  have hsum_le_pi :
      ∑ g ∈ Iset.image φ, ∏ Q : PSub, ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ (g Q) ≤
      ∑ g ∈ Fintype.piFinset (fun _ : PSub => Finset.range (X + 1)),
        ∏ Q : PSub, ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ (g Q) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_finset ?_
    intro g _ _
    exact Finset.prod_nonneg fun Q _ => by positivity
  have hprod_sum :
      ∑ g ∈ Fintype.piFinset (fun _ : PSub => Finset.range (X + 1)),
        ∏ Q : PSub, ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ (g Q) =
      ∏ Q : PSub, ∑ e ∈ Finset.range (X + 1), ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ e :=
    Finset.sum_prod_piFinset (Finset.range (X + 1))
      (fun (Q : PSub) (e : ℕ) => ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ e)
  have hprod_le_exp :
      ∏ Q : PSub, ∑ e ∈ Finset.range (X + 1), ((Ideal.absNorm Q.1 : ℝ)⁻¹) ^ e ≤
      ∏ Q : PSub, Real.exp (2 * (Ideal.absNorm Q.1 : ℝ)⁻¹) := by
    refine Finset.prod_le_prod (fun Q _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro Q _
    have hQ2 : 2 ≤ Ideal.absNorm Q.1 := (hP_props Q.1 Q.2).2.2.1
    have ht0 : (0 : ℝ) ≤ (Ideal.absNorm Q.1 : ℝ)⁻¹ := by positivity
    have ht1 : (Ideal.absNorm Q.1 : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hQ2)
    exact geom_sum_le_exp_two ht0 ht1 (X + 1)
  have hexp_prod :
      ∏ Q : PSub, Real.exp (2 * (Ideal.absNorm Q.1 : ℝ)⁻¹) =
      Real.exp (2 * ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    exact (Finset.sum_subtype Pset (fun _ => Iff.rfl)
      (fun Q => 2 * (Ideal.absNorm Q : ℝ)⁻¹)).symm
  change ∑ I ∈ Iset, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ ≤
    Real.exp (2 * ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹)
  linarith

end FrobeniusSplitH2

theorem OMA.solution : OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H2 := by
  intro f M B hf hM
  rcases hf with ⟨hf_monic, hf_deg, hf_sqfree⟩
  by_cases hB : B ≤ 0
  · refine ⟨∅, by simp, by simpa using hB⟩
  have hB_pos : 0 < B := lt_of_not_ge hB
  let fQ : Polynomial ℚ := Polynomial.map (algebraMap ℤ ℚ) f
  let K := fQ.SplittingField
  let fK : Polynomial K := Polynomial.map (algebraMap ℚ K) fQ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := ⟨⟩
  have hfQ_sep : fQ.Separable := PerfectField.separable_iff_squarefree.mpr hf_sqfree
  have hfK_sep : fK.Separable := hfQ_sep.map
  have hfK_nodup : fK.roots.Nodup := Polynomial.nodup_roots hfK_sep
  have hfK_splits : fK.Splits := Polynomial.SplittingField.splits fQ
  have hfK_card : fK.roots.card = fK.natDegree := Polynomial.splits_iff_card_roots.mp hfK_splits
  have hfK_monic : fK.Monic := (hf_monic.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)
  have hfK_eq : (fK.roots.map fun a => Polynomial.X - Polynomial.C a).prod = fK :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfK_monic hfK_card
  have hfK_int : fK = Polynomial.map (algebraMap ℤ K) f := by
    dsimp [fK, fQ]
    rw [Polynomial.map_map]
    congr 1
  have hroot_int : ∀ a ∈ fK.roots, a ∈ integralClosure ℤ K := by
    intro a ha
    refine ⟨f, hf_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, ← hfK_int]
    exact Polynomial.isRoot_of_mem_roots ha
  let lift : fK.roots.toFinset → 𝓞 K := fun a =>
    ⟨a.1, hroot_int a.1 (Multiset.mem_toFinset.mp a.2)⟩
  let R : Finset (𝓞 K) := fK.roots.toFinset.attach.image lift
  have hlift_inj : Function.Injective lift := by
    intro a b hEq
    exact Subtype.ext (congrArg (fun x : 𝓞 K => (x : K)) hEq)
  have hf_prod : Polynomial.map (algebraMap ℤ (𝓞 K)) f =
      ∏ α ∈ R, (Polynomial.X - Polynomial.C α) := by
    refine Polynomial.map_injective (algebraMap (𝓞 K) K) Subtype.val_injective ?_
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)))
      (algebraMap ℤ K), ← hfK_int, Polynomial.map_prod]
    rw [Finset.prod_image (fun a _ b _ hEq => hlift_inj hEq)]
    have hprod_toFinset :
        ∏ a ∈ fK.roots.toFinset.attach,
          Polynomial.map (algebraMap (𝓞 K) K) (Polynomial.X - Polynomial.C (lift a)) =
        ∏ a ∈ fK.roots.toFinset.attach, (Polynomial.X - Polynomial.C a.1) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hprod_toFinset, Finset.prod_attach fK.roots.toFinset (fun a => Polynomial.X - Polynomial.C a)]
    conv_lhs => rw [← hfK_eq]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hfK_nodup]
  let D : 𝓞 K := ∏ q ∈ R.offDiag, (q.1 - q.2)
  have hD_mem : ∀ {α β : 𝓞 K}, α ∈ R → β ∈ R → α ≠ β → (α - β) ∣ D := by
    intro α β hα hβ hne
    dsimp [D]
    exact Finset.dvd_prod_of_mem (fun (q : 𝓞 K × 𝓞 K) => q.1 - q.2)
      ((Finset.mem_offDiag (x := (α, β))).mpr ⟨hα, hβ, hne⟩)
  have hD_ne_zero : D ≠ 0 := by
    change (∏ q ∈ R.offDiag, (q.1 - q.2)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2
  have hnorm_ne_zero : Algebra.norm ℤ D ≠ 0 := Algebra.norm_ne_zero_iff.mpr hD_ne_zero
  let N₀ : ℕ := (Algebra.norm ℤ D).natAbs
  have hN₀_pos : 1 ≤ N₀ := Int.natAbs_pos.mpr hnorm_ne_zero
  by_contra hcontra
  push Not at hcontra
  let d : ℕ := Module.finrank ℤ (𝓞 K)
  let U : ℝ := Real.exp (2 * (d : ℝ) * (1 + ((M * N₀ : ℕ) : ℝ) + B))
  obtain ⟨X, _, hX_large⟩ := FrobeniusSplitH2.exists_large_ideal_inv_sum K U
  have hX_upper := FrobeniusSplitH2.ideal_inv_sum_le_exp_prime_sum K X
  dsimp only at hX_upper
  let Iset := (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) X).toFinset
  let Pset := (Iset.image Subtype.val).filter (fun Q : Ideal (𝓞 K) => Q.IsPrime)
  have hP_props : ∀ Q ∈ Pset, Q.IsPrime ∧ Q ≠ ⊥ ∧ 2 ≤ Ideal.absNorm Q ∧ Ideal.absNorm Q ≤ X := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_image] at hQ
    rcases hQ with ⟨⟨I, hI, rfl⟩, hQ_prime⟩
    have hI_le : Ideal.absNorm I.1 ≤ X := by simpa [Iset] using hI
    have hQ_ne_bot : I.1 ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    have hQ_max : I.1.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
    have hQ_ne_top : I.1 ≠ ⊤ := hQ_max.ne_top
    have hQ_ne_one : Ideal.absNorm I.1 ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]
      exact hQ_ne_top
    have hQ_ne_zero : Ideal.absNorm I.1 ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
    exact ⟨hQ_prime, hQ_ne_bot, by omega, hI_le⟩
  let hasPow : Ideal (𝓞 K) → Prop := fun Q =>
    ∃ (p : ℕ) (n : ℕ), 0 < n ∧ (p : 𝓞 K) ∈ Q ∧ p.Prime ∧ Ideal.absNorm Q = p ^ n
  let pQ : Ideal (𝓞 K) → ℕ := fun Q =>
    if h : ∃ (p : ℕ) (n : ℕ), 0 < n ∧ (p : 𝓞 K) ∈ Q ∧ p.Prime ∧ Ideal.absNorm Q = p ^ n then
      Classical.choose h
    else 2
  let nQ : Ideal (𝓞 K) → ℕ := fun Q =>
    if h : ∃ (p : ℕ) (n : ℕ), 0 < n ∧ (p : 𝓞 K) ∈ Q ∧ p.Prime ∧ Ideal.absNorm Q = p ^ n then
      Classical.choose (Classical.choose_spec h)
    else 1
  have hQ_spec : ∀ Q ∈ Pset,
      0 < nQ Q ∧ (pQ Q : 𝓞 K) ∈ Q ∧ (pQ Q).Prime ∧ Ideal.absNorm Q = (pQ Q) ^ (nQ Q) := by
    intro Q hQ
    obtain ⟨hQp, hQne, _, _⟩ := hP_props Q hQ
    have : Q.IsMaximal := hQp.isMaximal hQne
    have hh : ∃ (p : ℕ) (n : ℕ), 0 < n ∧ (p : 𝓞 K) ∈ Q ∧ p.Prime ∧ Ideal.absNorm Q = p ^ n :=
      Ideal.exists_prime_and_absNorm_eq_pow (S := 𝓞 K) Q
    have hs := Classical.choose_spec (Classical.choose_spec hh)
    simpa [pQ, nQ, hh] using hs
  let P_hi := Pset.filter (fun Q => 2 ≤ nQ Q)
  let P_bad := Pset.filter (fun Q => nQ Q = 1 ∧ pQ Q ∣ M * N₀)
  let P_good := Pset.filter (fun Q => nQ Q = 1 ∧ ¬ pQ Q ∣ M * N₀)
  have hP_cover : Pset ⊆ P_hi ∪ (P_bad ∪ P_good) := by
    intro Q hQ
    have hn_pos : 0 < nQ Q := (hQ_spec Q hQ).1
    simp only [Finset.mem_union, Finset.mem_filter, P_hi, P_bad, P_good]
    by_cases h2 : 2 ≤ nQ Q
    · exact Or.inl ⟨hQ, h2⟩
    · have hn1 : nQ Q = 1 := by omega
      by_cases hd : pQ Q ∣ M * N₀
      · exact Or.inr (Or.inl ⟨hQ, hn1, hd⟩)
      · exact Or.inr (Or.inr ⟨hQ, hn1, hd⟩)
  have hP_sum_split :
      ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹ ≤
      (∑ Q ∈ P_hi, (Ideal.absNorm Q : ℝ)⁻¹) +
      (∑ Q ∈ P_bad, (Ideal.absNorm Q : ℝ)⁻¹) +
      (∑ Q ∈ P_good, (Ideal.absNorm Q : ℝ)⁻¹) := by
    have h1 : ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹ ≤
        ∑ Q ∈ P_hi ∪ (P_bad ∪ P_good), (Ideal.absNorm Q : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_cover (fun _ _ _ => by positivity)
    have h2 : ∑ Q ∈ P_hi ∪ (P_bad ∪ P_good), (Ideal.absNorm Q : ℝ)⁻¹ ≤
        (∑ Q ∈ P_hi, (Ideal.absNorm Q : ℝ)⁻¹) +
        ∑ Q ∈ P_bad ∪ P_good, (Ideal.absNorm Q : ℝ)⁻¹ := by
      have hi := Finset.sum_union_inter (s₁ := P_hi) (s₂ := P_bad ∪ P_good)
        (f := fun Q => (Ideal.absNorm Q : ℝ)⁻¹)
      have hnn : 0 ≤ ∑ Q ∈ P_hi ∩ (P_bad ∪ P_good), (Ideal.absNorm Q : ℝ)⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h3 : ∑ Q ∈ P_bad ∪ P_good, (Ideal.absNorm Q : ℝ)⁻¹ ≤
        (∑ Q ∈ P_bad, (Ideal.absNorm Q : ℝ)⁻¹) +
        (∑ Q ∈ P_good, (Ideal.absNorm Q : ℝ)⁻¹) := by
      have hi := Finset.sum_union_inter (s₁ := P_bad) (s₂ := P_good)
        (f := fun Q => (Ideal.absNorm Q : ℝ)⁻¹)
      have hnn : 0 ≤ ∑ Q ∈ P_bad ∩ P_good, (Ideal.absNorm Q : ℝ)⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    linarith
  have h_hi_bound : ∑ Q ∈ P_hi, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) := by
    have hmaps : ∀ Q ∈ P_hi, pQ Q ∈ Finset.Icc 2 X := by
      intro Q hQ
      have hQ' : Q ∈ Pset := (Finset.mem_filter.mp hQ).1
      obtain ⟨hn_pos, _, hp_prime, hp_norm⟩ := hQ_spec Q hQ'
      have hQ_le : Ideal.absNorm Q ≤ X := (hP_props Q hQ').2.2.2
      have hp_le_pow : pQ Q ≤ (pQ Q) ^ nQ Q := Nat.le_self_pow hn_pos.ne' (pQ Q)
      exact Finset.mem_Icc.mpr ⟨hp_prime.two_le, le_trans hp_le_pow (hp_norm ▸ hQ_le)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ p ∈ Finset.Icc 2 X,
        ∑ Q ∈ P_hi.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹ ≤
        (d : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hp
      let Fp := P_hi.filter (fun Q => pQ Q = p)
      by_cases hne : Fp.Nonempty
      · obtain ⟨Q₀, hQ₀⟩ := hne
        have hQ₀' : Q₀ ∈ Pset := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1
        have hp_eq₀ : pQ Q₀ = p := (Finset.mem_filter.mp hQ₀).2
        have hp_prime : p.Prime := hp_eq₀ ▸ (hQ_spec Q₀ hQ₀').2.2.1
        have hFp_card : Fp.card ≤ d := by
          refine FrobeniusSplitH2.card_primes_over_le_finrank K hp_prime Fp fun Q hQ => ?_
          have hQ_hi := (Finset.mem_filter.mp hQ).1
          have hQ_pset := (Finset.mem_filter.mp hQ_hi).1
          have hp_eq := (Finset.mem_filter.mp hQ).2
          exact ⟨(hP_props Q hQ_pset).1, hp_eq ▸ (hQ_spec Q hQ_pset).2.1⟩
        have hterm : ∀ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by
          intro Q hQ
          have hQ_hi := (Finset.mem_filter.mp hQ).1
          have hQ_pset := (Finset.mem_filter.mp hQ_hi).1
          have hn2 : 2 ≤ nQ Q := (Finset.mem_filter.mp hQ_hi).2
          have hp_eq := (Finset.mem_filter.mp hQ).2
          have hnorm : Ideal.absNorm Q = p ^ nQ Q := hp_eq ▸ (hQ_spec Q hQ_pset).2.2.2
          have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
            have : 2 ≤ p := (Finset.mem_Icc.mp hp).1
            positivity
          have hpow_le : p ^ 2 ≤ Ideal.absNorm Q := by
            rw [hnorm]
            exact Nat.pow_le_pow_right hp_prime.pos hn2
          rw [← one_div]
          exact one_div_le_one_div_of_le hp2_pos (by exact_mod_cast hpow_le)
        calc ∑ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹
            ≤ ∑ _Q ∈ Fp, ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
          _ = (Fp.card : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFp_card) (by positivity)
      · have hempty : Fp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        change ∑ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2)
        rw [hempty, Finset.sum_empty]
        positivity
    calc ∑ p ∈ Finset.Icc 2 X, ∑ Q ∈ P_hi.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹
        ≤ ∑ p ∈ Finset.Icc 2 X, (d : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum hfiber
      _ = (d : ℝ) * ∑ p ∈ Finset.Icc 2 X, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (FrobeniusSplitH2.inv_sq_Icc_sum_le X)
          (Nat.cast_nonneg d)
      _ = (d : ℝ) := mul_one _
  have hMN_pos : 1 ≤ M * N₀ := Nat.mul_pos hM hN₀_pos
  have h_bad_bound : ∑ Q ∈ P_bad, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) * ((M * N₀ : ℕ) : ℝ) := by
    have hmaps : ∀ Q ∈ P_bad, pQ Q ∈ Finset.Icc 1 (M * N₀) := by
      intro Q hQ
      have hQ_pset := (Finset.mem_filter.mp hQ).1
      have hp_prime := (hQ_spec Q hQ_pset).2.2.1
      have hdvd : pQ Q ∣ M * N₀ := (Finset.mem_filter.mp hQ).2.2
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, Nat.le_of_dvd hMN_pos hdvd⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ p ∈ Finset.Icc 1 (M * N₀),
        ∑ Q ∈ P_bad.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) := by
      intro p _
      let Fp := P_bad.filter (fun Q => pQ Q = p)
      by_cases hne : Fp.Nonempty
      · obtain ⟨Q₀, hQ₀⟩ := hne
        have hQ₀' : Q₀ ∈ Pset := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).1
        have hp_eq₀ : pQ Q₀ = p := (Finset.mem_filter.mp hQ₀).2
        have hp_prime : p.Prime := hp_eq₀ ▸ (hQ_spec Q₀ hQ₀').2.2.1
        have hFp_card : Fp.card ≤ d := by
          refine FrobeniusSplitH2.card_primes_over_le_finrank K hp_prime Fp fun Q hQ => ?_
          have hQ_bad := (Finset.mem_filter.mp hQ).1
          have hQ_pset := (Finset.mem_filter.mp hQ_bad).1
          have hp_eq := (Finset.mem_filter.mp hQ).2
          exact ⟨(hP_props Q hQ_pset).1, hp_eq ▸ (hQ_spec Q hQ_pset).2.1⟩
        have hterm : ∀ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (1 : ℝ) := by
          intro Q hQ
          have hQ_pset := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          have hQ2 : 2 ≤ Ideal.absNorm Q := (hP_props Q hQ_pset).2.2.1
          rw [← one_div]
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ Ideal.absNorm Q)) (by positivity)
        calc ∑ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹
            ≤ ∑ _Q ∈ Fp, (1 : ℝ) := Finset.sum_le_sum hterm
          _ = (Fp.card : ℝ) := by simp
          _ ≤ (d : ℝ) := by exact_mod_cast hFp_card
      · have hempty : Fp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        change ∑ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ)
        rw [hempty, Finset.sum_empty]
        positivity
    calc ∑ p ∈ Finset.Icc 1 (M * N₀), ∑ Q ∈ P_bad.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹
        ≤ ∑ _p ∈ Finset.Icc 1 (M * N₀), (d : ℝ) := Finset.sum_le_sum hfiber
      _ = ((Finset.Icc 1 (M * N₀)).card : ℝ) * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * ((M * N₀ : ℕ) : ℝ) := by
          rw [Nat.card_Icc]
          have hsub : M * N₀ + 1 - 1 = M * N₀ := by omega
          rw [hsub, mul_comm]
  let s_X : Finset ℕ := P_good.image pQ
  have hs_X_props : ∀ p ∈ s_X, Nat.Prime p ∧ ¬ p ∣ M ∧
      Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨Q, hQ, rfl⟩
    have hQ_pset : Q ∈ Pset := (Finset.mem_filter.mp hQ).1
    have hQ_deg1 : nQ Q = 1 := (Finset.mem_filter.mp hQ).2.1
    have hQ_ndvd : ¬ pQ Q ∣ M * N₀ := (Finset.mem_filter.mp hQ).2.2
    have hp_prime := (hQ_spec Q hQ_pset).2.2.1
    have hnorm : Ideal.absNorm Q = pQ Q := by
      rw [(hQ_spec Q hQ_pset).2.2.2, hQ_deg1, pow_one]
    have hp_ndvd_M : ¬ pQ Q ∣ M := fun h => hQ_ndvd (dvd_mul_of_dvd_left h N₀)
    have hp_ndvd_N₀ : ¬ pQ Q ∣ N₀ := fun h => hQ_ndvd (dvd_mul_of_dvd_right h M)
    exact ⟨hp_prime, hp_ndvd_M,
      FrobeniusSplitH2.dvd_X_pow_sub_X_of_absNorm_eq_prime hf_prod hD_mem hp_prime hp_ndvd_N₀ hnorm⟩
  have hs_X_sum_lt : ∑ p ∈ s_X, (1 / (p : ℝ)) < B := hcontra s_X hs_X_props
  have h_good_bound : ∑ Q ∈ P_good, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) * B := by
    have hmaps : ∀ Q ∈ P_good, pQ Q ∈ s_X := fun Q hQ => Finset.mem_image_of_mem pQ hQ
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ p ∈ s_X,
        ∑ Q ∈ P_good.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹ ≤
        (d : ℝ) * (1 / (p : ℝ)) := by
      intro p hp
      let Fp := P_good.filter (fun Q => pQ Q = p)
      rw [Finset.mem_image] at hp
      rcases hp with ⟨Q₀, hQ₀, rfl⟩
      have hQ₀_pset : Q₀ ∈ Pset := (Finset.mem_filter.mp hQ₀).1
      have hp_prime : (pQ Q₀).Prime := (hQ_spec Q₀ hQ₀_pset).2.2.1
      have hFp_card : Fp.card ≤ d := by
        refine FrobeniusSplitH2.card_primes_over_le_finrank K hp_prime Fp fun Q hQ => ?_
        have hQ_good := (Finset.mem_filter.mp hQ).1
        have hQ_pset := (Finset.mem_filter.mp hQ_good).1
        have hp_eq := (Finset.mem_filter.mp hQ).2
        exact ⟨(hP_props Q hQ_pset).1, hp_eq ▸ (hQ_spec Q hQ_pset).2.1⟩
      have hterm : ∀ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹ = 1 / ((pQ Q₀ : ℕ) : ℝ) := by
        intro Q hQ
        have hQ_good := (Finset.mem_filter.mp hQ).1
        have hQ_pset := (Finset.mem_filter.mp hQ_good).1
        have hQ_deg1 : nQ Q = 1 := (Finset.mem_filter.mp hQ_good).2.1
        have hp_eq := (Finset.mem_filter.mp hQ).2
        have hnorm : Ideal.absNorm Q = pQ Q₀ := by
          rw [(hQ_spec Q hQ_pset).2.2.2, hQ_deg1, pow_one, hp_eq]
        rw [hnorm, one_div]
      calc ∑ Q ∈ Fp, (Ideal.absNorm Q : ℝ)⁻¹
          = ∑ _Q ∈ Fp, (1 / ((pQ Q₀ : ℕ) : ℝ)) := Finset.sum_congr rfl hterm
        _ = (Fp.card : ℝ) * (1 / ((pQ Q₀ : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (1 / ((pQ Q₀ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hFp_card) (by positivity)
    calc ∑ p ∈ s_X, ∑ Q ∈ P_good.filter (fun Q => pQ Q = p), (Ideal.absNorm Q : ℝ)⁻¹
        ≤ ∑ p ∈ s_X, (d : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hfiber
      _ = (d : ℝ) * ∑ p ∈ s_X, (1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * B := mul_le_mul_of_nonneg_left hs_X_sum_lt.le (Nat.cast_nonneg d)
  have h_Pset_bound :
      ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹ ≤ (d : ℝ) * (1 + ((M * N₀ : ℕ) : ℝ) + B) := by
    linarith
  have h_exp_bound :
      Real.exp (2 * ∑ Q ∈ Pset, (Ideal.absNorm Q : ℝ)⁻¹) ≤ U := by
    dsimp [U]
    exact Real.exp_le_exp.mpr (by linarith)
  change U < ∑ I ∈ Iset, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ at hX_large
  linarith
