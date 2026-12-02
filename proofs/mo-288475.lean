import OMAStatements.S_mo_288475
import Mathlib

namespace W205d

open Polynomial

lemma comm_pow {R : Type*} [Ring R] (u v : R) (huv : u * v - v * u = 1) (j : ℕ) :
    u * v ^ (j + 1) - v ^ (j + 1) * u = ((j + 1 : ℕ) : R) * v ^ j := by
  induction j with
  | zero => simpa using huv
  | succ j ih =>
    have e : u * v ^ (j + 1 + 1) - v ^ (j + 1 + 1) * u =
        (u * v ^ (j + 1) - v ^ (j + 1) * u) * v + v ^ (j + 1) * (u * v - v * u) := by
      rw [pow_succ v (j + 1)]; noncomm_ring
    rw [e, ih, huv, mul_one, mul_assoc, ← pow_succ]
    have : ((j + 1 + 1 : ℕ) : R) = ((j + 1 : ℕ) : R) + 1 := by push_cast; rfl
    rw [this, add_mul, one_mul]

lemma negcomm {R : Type*} [Ring R] (p q : R) (h : q * p - p * q = 1) :
    (-p) * q - q * (-p) = 1 := by
  rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]; exact h

lemma indep_gen {k : Type} [Field k] [CharZero k] {R : Type*} [Ring R] [Algebra k R]
    (u v : R) (huv : u * v - v * u = 1) :
    ∀ (N : ℕ) (B : Fin (N + 1) → R), (∀ j, Commute u (B j)) →
      ∑ j, B j * v ^ (j : ℕ) = 0 → ∀ j, B j = 0 := by
  intro N
  induction N with
  | zero =>
    intro B hB h j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    simpa using h
  | succ N ih =>
    intro B hB h
    have h2 : ∑ j : Fin (N + 1), (((j : ℕ) + 1 : ℕ) : R) * B j.succ * v ^ (j : ℕ) = 0 := by
      have e : u * (∑ j, B j * v ^ (j : ℕ)) - (∑ j, B j * v ^ (j : ℕ)) * u =
          ∑ j : Fin (N + 1), (((j : ℕ) + 1 : ℕ) : R) * B j.succ * v ^ (j : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        rw [(hB 0).eq, sub_self, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, (hB j.succ).eq, mul_assoc, mul_assoc, ← mul_sub, comm_pow u v huv j,
          ← mul_assoc, (Nat.cast_commute ((j : ℕ) + 1) (B j.succ)).eq]
      rw [← e, h]; simp
    have h3 := ih (fun j => (((j : ℕ) + 1 : ℕ) : R) * B j.succ)
      (fun j => (Nat.commute_cast u ((j : ℕ) + 1)).mul_right (hB j.succ)) h2
    have h4 : ∀ j : Fin (N + 1), B j.succ = 0 := fun j => by
      have := h3 j
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k] at this
      exact (smul_eq_zero.1 this).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)
    intro j
    refine Fin.cases ?_ h4 j
    rw [Fin.sum_univ_succ] at h
    simpa [h4] using h

section weylpart

variable (k : Type) [Field k]

lemma xpow (a : ℕ) :
    (OMA.S_mo_288475.xOp k) ^ a = LinearMap.mulLeft k ((X : k[X]) ^ a) := by
  induction a with
  | zero => exact LinearMap.ext fun f => by simp
  | succ a ih =>
    rw [pow_succ, ih]
    exact LinearMap.ext fun f => by
      simp [OMA.S_mo_288475.xOp, pow_succ]

lemma yx (a : ℕ) :
    (Polynomial.derivative : Module.End k k[X]) * (OMA.S_mo_288475.xOp k) ^ (a + 1) =
      (OMA.S_mo_288475.xOp k) ^ (a + 1) * Polynomial.derivative +
        ((a + 1 : ℕ) : k) • (OMA.S_mo_288475.xOp k) ^ a := by
  rw [xpow, xpow]
  refine LinearMap.ext fun f => ?_
  simp [derivative_mul, smul_eq_C_mul]
  ring

/-- span of the monomials `x^a y^b` with `a, b ≤ n` -/
noncomputable def S (n : ℕ) : Submodule k (Module.End k k[X]) :=
  Submodule.span k (Set.range fun ab : Fin (n + 1) × Fin (n + 1) =>
    (OMA.S_mo_288475.xOp k) ^ (ab.1 : ℕ) * (Polynomial.derivative : Module.End k k[X]) ^ (ab.2 : ℕ))

noncomputable def L : Submodule k (Module.End k k[X]) :=
  Submodule.span k {1, OMA.S_mo_288475.xOp k, (Polynomial.derivative : Module.End k k[X])}

lemma mono_mem {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (OMA.S_mo_288475.xOp k) ^ a * (Polynomial.derivative : Module.End k k[X]) ^ b ∈ S k n :=
  Submodule.subset_span ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩

lemma L_mul_S (n : ℕ) : L k * S k n ≤ S k (n + 1) := by
  rw [L, S, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, s, ⟨⟨a, b⟩, rfl⟩, rfl⟩
  have ha := a.2
  have hb := b.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl
  · simp only [one_mul]
    exact mono_mem k (by omega) (by omega)
  · simp only []
    rw [← mul_assoc, ← pow_succ']
    exact mono_mem k (by omega) (by omega)
  · simp only []
    obtain ⟨a, ha'⟩ := a
    simp only
    rcases a with _ | a
    · rw [pow_zero, one_mul, ← pow_succ']
      have := mono_mem k (n := n + 1) (a := 0) (b := (b : ℕ) + 1) (by omega) (by omega)
      simpa using this
    · rw [← mul_assoc, yx, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]
      exact Submodule.add_mem _ (mono_mem k (by omega) (by omega))
        (Submodule.smul_mem _ _ (mono_mem k (by omega) (by omega)))

lemma L_pow_le (n : ℕ) : L k ^ n ≤ S k n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have := mono_mem k (n := 0) (a := 0) (b := 0) le_rfl le_rfl
    simpa using this
  | succ n ih =>
    rw [pow_succ']
    refine le_trans ?_ (L_mul_S k n)
    exact Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul hm (ih hx)

lemma one_mem_L : (1 : Module.End k k[X]) ∈ L k := Submodule.subset_span (by simp)

lemma Lmono {w : Module.End k k[X]} {a b : ℕ} (hw : w ∈ L k ^ a) (h : a ≤ b) : w ∈ L k ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have := Submodule.mul_mem_mul hw (Submodule.pow_mem_pow (L k) (one_mem_L k) c)
  simpa using this

lemma weyl_mem (w : Module.End k k[X]) (hw : w ∈ OMA.S_mo_288475.weyl k) : ∃ d, w ∈ L k ^ d := by
  unfold OMA.S_mo_288475.weyl at hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact Submodule.subset_span (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)⟩
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [pow_one, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_L k)
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ (Lmono k ha (by omega)) (Lmono k hb (by omega))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [pow_add]; exact Submodule.mul_mem_mul ha hb⟩

lemma finrank_S (n : ℕ) : Module.finrank k (S k n) ≤ (n + 1) * (n + 1) := by
  have := finrank_range_le_card (R := k) (fun ab : Fin (n + 1) × Fin (n + 1) =>
    (OMA.S_mo_288475.xOp k) ^ (ab.1 : ℕ) * (Polynomial.derivative : Module.End k k[X]) ^ (ab.2 : ℕ))
  unfold S
  simp only [Set.finrank, Fintype.card_prod, Fintype.card_fin] at this
  convert this

instance (n : ℕ) : Module.Finite k (S k n) :=
  FiniteDimensional.span_of_finite k (Set.finite_range _)

end weylpart

end W205d

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_288475.main := by
  intro k _ _ p q hp hq hqp
  obtain ⟨d1, hd1⟩ := W205d.weyl_mem k p hp
  obtain ⟨d2, hd2⟩ := W205d.weyl_mem k q hq
  obtain ⟨d, hd⟩ : ∃ d, d = d1 + d2 := ⟨_, rfl⟩
  have hpd : p ∈ W205d.L k ^ d := W205d.Lmono k hd1 (by omega)
  have hqd : q ∈ W205d.L k ^ d := W205d.Lmono k hd2 (by omega)
  have hx1 : OMA.S_mo_288475.xOp k ∈ W205d.L k := Submodule.subset_span (by simp)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * d + 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = K * K := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * d * N + N := ⟨_, rfl⟩
  let v : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) → Module.End k k[X] := fun t =>
    q ^ (t.1 : ℕ) * p ^ (t.2.1 : ℕ) * OMA.S_mo_288475.xOp k ^ (t.2.2 : ℕ)
  have hv : ∀ t, v t ∈ W205d.S k n := by
    intro t
    apply W205d.L_pow_le k n
    have h1 : q ^ (t.1 : ℕ) ∈ W205d.L k ^ (d * (t.1 : ℕ)) := by
      rw [pow_mul]; exact Submodule.pow_mem_pow _ hqd _
    have h2 : p ^ (t.2.1 : ℕ) ∈ W205d.L k ^ (d * (t.2.1 : ℕ)) := by
      rw [pow_mul]; exact Submodule.pow_mem_pow _ hpd _
    have h3 : OMA.S_mo_288475.xOp k ^ (t.2.2 : ℕ) ∈ W205d.L k ^ (t.2.2 : ℕ) :=
      Submodule.pow_mem_pow _ hx1 _
    have h4 := Submodule.mul_mem_mul (Submodule.mul_mem_mul h1 h2) h3
    rw [← pow_add, ← pow_add] at h4
    refine W205d.Lmono k h4 ?_
    have e1 : d * (t.1 : ℕ) ≤ d * N := Nat.mul_le_mul_left _ (by have := t.1.2; omega)
    have e2 : d * (t.2.1 : ℕ) ≤ d * N := Nat.mul_le_mul_left _ (by have := t.2.1.2; omega)
    have e3 : (t.2.2 : ℕ) ≤ N := by have := t.2.2.2; omega
    rw [hn]
    nlinarith
  have hcard : (n + 1) * (n + 1) < (N + 1) * ((N + 1) * (N + 1)) := by
    have a1 : n + 1 < K * (N + 1) := by
      rw [hn, hK]; nlinarith
    have a2 := Nat.mul_self_lt_mul_self a1
    have a3 : K * (N + 1) * (K * (N + 1)) = N * ((N + 1) * (N + 1)) := by rw [hN]; ring
    rw [a3] at a2
    nlinarith
  let Φ : ((Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) → k) →ₗ[k] W205d.S k n :=
    LinearMap.codRestrict (W205d.S k n) (Fintype.linearCombination k v) (fun c => by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hv t))
  have hninj : ¬ Function.Injective Φ := fun hinj => by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 := W205d.finrank_S k n
    omega
  obtain ⟨c, hc0, hcne⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hninj ((injective_iff_map_eq_zero Φ).2 hcon)
  have hsum : ∑ t, c t • v t = 0 := by
    have := congrArg Subtype.val hc0
    simpa [Φ, Fintype.linearCombination_apply] using this
  refine ⟨N, fun m => ∑ i, ∑ j, c (i, j, m) • (q ^ (i : ℕ) * p ^ (j : ℕ)), ?_, ?_, ?_⟩
  · intro m
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)) _
  · obtain ⟨⟨i0, j0, m0⟩, hne⟩ : ∃ t, c t ≠ 0 := by
      by_contra h
      push Not at h
      exact hcne (funext h)
    refine ⟨m0, fun ha0 => hne ?_⟩
    have ha : ∑ i, ∑ j, c (i, j, m0) • (q ^ (i : ℕ) * p ^ (j : ℕ)) = 0 := ha0
    have hB : ∀ j, ∑ i, c (i, j, m0) • q ^ (i : ℕ) = 0 := by
      apply W205d.indep_gen (k := k) q p hqp N (fun j => ∑ i, c (i, j, m0) • q ^ (i : ℕ))
      · intro j
        exact Commute.sum_right _ _ _ fun i _ =>
          (Commute.pow_right (Commute.refl q) _).smul_right _
      · rw [← ha, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]
    have hC := W205d.indep_gen (k := k) (-p) q (W205d.negcomm p q hqp) N
      (fun i => c (i, j0, m0) • (1 : Module.End k k[X]))
      (fun i => (Commute.one_right _).smul_right _)
      (by rw [← hB j0]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, one_mul]) i0
    exact (smul_eq_zero.1 hC).resolve_right one_ne_zero
  · calc ∑ m, (∑ i, ∑ j, c (i, j, m) • (q ^ (i : ℕ) * p ^ (j : ℕ))) * OMA.S_mo_288475.xOp k ^ (m : ℕ)
        = ∑ m, ∑ i, ∑ j, c (i, j, m) • v (i, j, m) := by
          simp only [Finset.sum_mul, smul_mul_assoc, v]
      _ = ∑ i, ∑ m, ∑ j, c (i, j, m) • v (i, j, m) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ m, c (i, j, m) • v (i, j, m) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t, c t • v t := by simp only [Fintype.sum_prod_type]
      _ = 0 := hsum
