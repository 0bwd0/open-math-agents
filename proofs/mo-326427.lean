import OMAStatements.S_mo_326427
import Mathlib

open OMA.S_mo_326427 MvPolynomial

private lemma base_repr_inj (B : ℕ) (hB : 0 < B) :
    ∀ (k : ℕ) (f g : Fin k → ℕ),
      (∀ i, f i < B) → (∀ i, g i < B) →
      (∑ i : Fin k, f i * B ^ i.val) = (∑ i : Fin k, g i * B ^ i.val) → f = g
  | 0, f, g, _, _, _ => funext fun i => i.elim0
  | k + 1, f, g, hf, hg, heq => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hpull : ∀ u : Fin (k + 1) → ℕ,
        ∑ i : Fin k, u i.succ * (B * B ^ i.val) = B * ∑ i : Fin k, u i.succ * B ^ i.val := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull f, hpull g] at heq
    have h0 : f 0 = g 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hm
      exact hm
    have htail : ∑ i : Fin k, f i.succ * B ^ i.val = ∑ i : Fin k, g i.succ * B ^ i.val := by
      have : B * ∑ i : Fin k, f i.succ * B ^ i.val = B * ∑ i : Fin k, g i.succ * B ^ i.val := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hB this
    have hsucc : (fun i : Fin k => f i.succ) = (fun i : Fin k => g i.succ) :=
      base_repr_inj B hB k _ _ (fun i => hf i.succ) (fun i => hg i.succ) htail
    ext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

private lemma geom_sum_bound (H : ℕ) :
    ∀ N : ℕ, 2 * H * (∑ k ∈ Finset.range N, (2 * H + 1) ^ k) + 1 = (2 * H + 1) ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have ih := geom_sum_bound H N
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  intro n m H hH
  have hadm1 : Admissible (n := n) m H 1 := by
    refine ⟨one_ne_zero, by simp, fun d => ?_⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> omega
  have hone_mem : ∀ a : Fin n → ℂ, (1 : ℝ) ∈ Values m H a := fun a =>
    ⟨1, hadm1, by simp⟩
  constructor
  · let B : ℕ := 2 * H + 1
    let aZ : Fin n → ℤ := fun i => (B : ℤ) ^ ((m + 1) ^ i.val)
    let a : Fin n → ℂ := fun i => ((aZ i : ℤ) : ℂ)
    refine ⟨a, hone_mem a, ?_⟩
    rintro v ⟨p, ⟨hp0, hpdeg, hpcoeff⟩, rfl⟩
    have heval : p.eval₂ (Int.castRingHom ℂ) a = ((MvPolynomial.eval aZ p : ℤ) : ℂ) := by
      change p.eval₂ ((Int.castRingHom ℂ).comp (RingHom.id ℤ)) (fun i => Int.castRingHom ℂ (aZ i)) =
        Int.castRingHom ℂ (p.eval₂ (RingHom.id ℤ) aZ)
      exact (MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℂ) aZ).symm
    rw [heval, Complex.norm_intCast]
    suffices hne : MvPolynomial.eval aZ p ≠ 0 by
      have h1 : (1 : ℤ) ≤ |MvPolynomial.eval aZ p| := Int.one_le_abs hne
      exact_mod_cast h1
    let φ : (Fin n →₀ ℕ) → ℕ := fun d => ∑ i : Fin n, d i * (m + 1) ^ i.val
    have hterm : ∀ d : Fin n →₀ ℕ,
        (∏ i : Fin n, aZ i ^ d i) = (B : ℤ) ^ (φ d) := by
      intro d
      have h2 : ∀ i : Fin n, aZ i ^ d i = (B : ℤ) ^ (d i * (m + 1) ^ i.val) := fun i => by
        dsimp only [aZ]
        rw [← pow_mul, mul_comm]
      simp_rw [h2]
      rw [Finset.prod_pow_eq_pow_sum]
    have hpeval : MvPolynomial.eval aZ p = ∑ d ∈ p.support, p.coeff d * (B : ℤ) ^ (φ d) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hterm d]
    have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
    obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image p.support φ hsupp_ne
    have hlt_m : ∀ d ∈ p.support, ∀ i : Fin n, d i < m + 1 := by
      intro d hd i
      by_cases hdi : d i = 0
      · omega
      · have h1 : d i ≤ d.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hdi)
        have h2 : d.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
        omega
    have hφ_inj : Set.InjOn φ (p.support : Set (Fin n →₀ ℕ)) := by
      intro d1 hd1 d2 hd2 hEq
      have hfun := base_repr_inj (m + 1) (Nat.succ_pos m) n (fun i => d1 i) (fun i => d2 i)
        (hlt_m d1 hd1) (hlt_m d2 hd2) hEq
      ext i
      exact congrFun hfun i
    have hsplit : MvPolynomial.eval aZ p =
        p.coeff d0 * (B : ℤ) ^ (φ d0) +
          ∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d) := by
      rw [hpeval, ← Finset.add_sum_erase _ _ hd0]
    have htail_le : |∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d)| ≤
        (H : ℤ) * ∑ k ∈ Finset.range (φ d0), (B : ℤ) ^ k := by
      have h1 : |∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d)| ≤
          ∑ d ∈ p.support.erase d0, |p.coeff d * (B : ℤ) ^ (φ d)| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ d ∈ p.support.erase d0, |p.coeff d * (B : ℤ) ^ (φ d)| ≤
          ∑ d ∈ p.support.erase d0, (H : ℤ) * (B : ℤ) ^ (φ d) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (a := (B : ℤ) ^ (φ d)) (pow_nonneg (Nat.cast_nonneg B) _)]
        have hc : |p.coeff d| ≤ (H : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hpcoeff d
        exact mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg B) _)
      have h3 : ∑ d ∈ p.support.erase d0, (H : ℤ) * (B : ℤ) ^ (φ d) =
          (H : ℤ) * ∑ k ∈ (p.support.erase d0).image φ, (B : ℤ) ^ k := by
        rw [← Finset.mul_sum]
        congr 1
        symm
        refine Finset.sum_image fun x hx y hy hxy =>
          hφ_inj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hsub : (p.support.erase d0).image φ ⊆ Finset.range (φ d0) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
        rw [Finset.mem_range]
        have hd_supp : d ∈ p.support := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ d0 := (Finset.mem_erase.mp hd).1
        have hle : φ d ≤ φ d0 := hmax d hd_supp
        have hne' : φ d ≠ φ d0 := fun heq => hd_ne (hφ_inj hd_supp hd0 heq)
        omega
      have h4 : ∑ k ∈ (p.support.erase d0).image φ, (B : ℤ) ^ k ≤
          ∑ k ∈ Finset.range (φ d0), (B : ℤ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Nat.cast_nonneg B) _
      have h5 : (H : ℤ) * ∑ k ∈ (p.support.erase d0).image φ, (B : ℤ) ^ k ≤
          (H : ℤ) * ∑ k ∈ Finset.range (φ d0), (B : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg H)
      linarith
    have hgeom : 2 * (H : ℤ) * (∑ k ∈ Finset.range (φ d0), (B : ℤ) ^ k) + 1 = (B : ℤ) ^ (φ d0) := by
      have hnat := geom_sum_bound H (φ d0)
      have hz : ((2 * H * (∑ k ∈ Finset.range (φ d0), (2 * H + 1) ^ k) + 1 : ℕ) : ℤ) =
          (((2 * H + 1) ^ (φ d0) : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hz
      exact hz
    have htail_lt : |∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d)| < (B : ℤ) ^ (φ d0) := by
      have hsum_nn : 0 ≤ (H : ℤ) * ∑ k ∈ Finset.range (φ d0), (B : ℤ) ^ k :=
        mul_nonneg (Nat.cast_nonneg H) (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg B) _)
      linarith
    have hlead_ge : (B : ℤ) ^ (φ d0) ≤ |p.coeff d0 * (B : ℤ) ^ (φ d0)| := by
      have hc0 : p.coeff d0 ≠ 0 := MvPolynomial.mem_support_iff.mp hd0
      have hc1 : (1 : ℤ) ≤ |p.coeff d0| := Int.one_le_abs hc0
      rw [abs_mul, abs_of_nonneg (a := (B : ℤ) ^ (φ d0)) (pow_nonneg (Nat.cast_nonneg B) _)]
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℤ) B) (φ d0)]
    intro hzero
    rw [hsplit] at hzero
    have heq_neg : p.coeff d0 * (B : ℤ) ^ (φ d0) =
        -(∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d)) := by linarith
    have habs_eq : |p.coeff d0 * (B : ℤ) ^ (φ d0)| =
        |∑ d ∈ p.support.erase d0, p.coeff d * (B : ℤ) ^ (φ d)| := by
      rw [heq_neg, abs_neg]
    linarith
  · rintro v ⟨a, _, hv_min⟩
    exact hv_min (hone_mem a)
