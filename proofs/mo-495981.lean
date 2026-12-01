import OMAStatements.S_mo_495981
import Mathlib

open OMA.S_mo_495981

private local instance {K : Type} [Field K] {p : ℕ} :
    LieRing (Matrix (Fin p) (Fin p) K) :=
  LieRing.ofAssociativeRing

private local instance {K : Type} [Field K] {p : ℕ} :
    LieAlgebra K (Matrix (Fin p) (Fin p) K) :=
  LieAlgebra.ofAssociativeAlgebra

private def slIdeal (K : Type) [Field K] (p : ℕ) :
    LieIdeal K (Matrix (Fin p) (Fin p) K) where
  carrier := {A | Matrix.trace A = 0}
  add_mem' := by
    intro A B hA hB
    simp at hA hB ⊢
    simp [hA, hB]
  zero_mem' := by
    simp
  smul_mem' := by
    intro c A hA
    simp at hA ⊢
    simp [hA]
  lie_mem := by
    intro X A _
    change Matrix.trace (X * A - A * X) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private lemma stdBasis_repr_apply {K : Type} [Field K] {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (i j : Fin p) :
    (Matrix.stdBasis K (Fin p) (Fin p)).repr M (i, j) = M i j := by
  have hM : M = ∑ ij : Fin p × Fin p,
      M ij.1 ij.2 • Matrix.stdBasis K (Fin p) (Fin p) ij := by
    ext a b
    simp [Matrix.stdBasis_eq_single, Matrix.sum_apply, Matrix.single_apply,
      Fintype.sum_prod_type, ite_and]
  conv_lhs => rw [hM]
  simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]

private lemma mul_single_one_apply {K : Type} [Field K] {p : ℕ}
    (A : Matrix (Fin p) (Fin p) K) (i j a b : Fin p) :
    (A * Matrix.single i j (1 : K)) a b = if j = b then A a i else 0 := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

private lemma single_one_mul_apply {K : Type} [Field K] {p : ℕ}
    (A : Matrix (Fin p) (Fin p) K) (i j a b : Fin p) :
    (Matrix.single i j (1 : K) * A) a b = if i = a then A j b else 0 := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

private lemma single_mul_single_one {K : Type} [Field K] {p : ℕ} (i j k l : Fin p) :
    Matrix.single i j (1 : K) * Matrix.single k l (1 : K) =
      if j = k then Matrix.single i l (1 : K) else 0 := by
  ext a b
  rw [mul_single_one_apply]
  by_cases hjk : j = k <;> by_cases hlb : l = b <;> by_cases hia : i = a <;>
    simp [hjk, hlb, hia]

private lemma ad_ad_single_apply {K : Type} [Field K] {p : ℕ}
    (x y : Matrix (Fin p) (Fin p) K) (i j : Fin p) :
    (LieAlgebra.ad K (Matrix (Fin p) (Fin p) K) x
      (LieAlgebra.ad K (Matrix (Fin p) (Fin p) K) y
        (Matrix.single i j (1 : K)))) i j =
      (x * y) i i - x i i * y j j - y i i * x j j + (y * x) j j := by
  have h1 : LieAlgebra.ad K (Matrix (Fin p) (Fin p) K) x
      (LieAlgebra.ad K (Matrix (Fin p) (Fin p) K) y (Matrix.single i j (1 : K))) =
      x * y * Matrix.single i j 1 - x * (Matrix.single i j 1 * y) -
      y * Matrix.single i j 1 * x + Matrix.single i j 1 * (y * x) := by
    simp only [LieAlgebra.ad_apply, Ring.lie_def]
    noncomm_ring
  rw [h1]
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_single_one_apply, single_one_mul_apply,
    ite_true]
  have h2 : (x * (Matrix.single i j (1 : K) * y)) i j = x i i * y j j := by
    rw [Matrix.mul_apply]
    simp [single_one_mul_apply]
  have h3 : (y * Matrix.single i j (1 : K) * x) i j = y i i * x j j := by
    rw [Matrix.mul_apply]
    simp [mul_single_one_apply]
  rw [h2, h3]

private lemma killingForm_slIdeal_eq_zero {K : Type} [Field K] {p : ℕ} [CharP K p] :
    killingForm K (slIdeal K p) = 0 := by
  ext x y
  change killingForm K (slIdeal K p) x y = 0
  rw [LieIdeal.killingForm_eq (L := Matrix (Fin p) (Fin p) K) (I := slIdeal K p)]
  change killingForm K (Matrix (Fin p) (Fin p) K) x.val y.val = 0
  rw [killingForm_apply_apply]
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K (Fin p) (Fin p))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.stdBasis_eq_single, stdBasis_repr_apply, ad_ad_single_apply]
  have hp : (p : K) = 0 := CharP.cast_eq_zero K p
  have hx : ∑ i : Fin p, x.val i i = 0 := x.property
  have hy : ∑ i : Fin p, y.val i i = 0 := y.property
  have h1 : ∑ i : Fin p, ∑ _j : Fin p, (x.val * y.val) i i = 0 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ i : Fin p, ∑ j : Fin p, x.val i i * y.val j j = 0 := by
    simp_rw [← Finset.mul_sum, hy, mul_zero, Finset.sum_const_zero]
  have h3 : ∑ i : Fin p, ∑ j : Fin p, y.val i i * x.val j j = 0 := by
    simp_rw [← Finset.mul_sum, hx, mul_zero, Finset.sum_const_zero]
  have h4 : ∑ _i : Fin p, ∑ j : Fin p, (y.val * x.val) j j = 0 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
  ring

private lemma not_isSolvable_slIdeal {K : Type} [Field K] {p : ℕ} [CharP K p]
    (hp0 : p ≠ 0) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ LieAlgebra.IsSolvable (slIdeal K p) := by
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp0
  have hp4 : p ≠ 4 := by
    intro h
    rw [h] at hp_prime
    exact absurd hp_prime (by decide)
  have hp5 : 5 ≤ p := by
    have h2 := hp_prime.two_le
    omega
  have h2ne : (2 : K) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e : slIdeal K p := ⟨Matrix.single i0 i1 (1 : K), by
    change Matrix.trace (Matrix.single i0 i1 (1 : K)) = 0
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun x _ => by
      simp only [Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, h⟩
      exact absurd h.symm hi01⟩
  let f : slIdeal K p := ⟨Matrix.single i1 i0 (1 : K), by
    change Matrix.trace (Matrix.single i1 i0 (1 : K)) = 0
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun x _ => by
      simp only [Matrix.single_apply, ite_eq_right_iff]
      rintro ⟨rfl, h⟩
      exact absurd h hi01⟩
  let h : slIdeal K p := ⟨Matrix.single i0 i0 (1 : K) - Matrix.single i1 i1 (1 : K), by
    simp [slIdeal, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
  have hhe : ⁅h, e⁆ = (2 : K) • e := by
    apply Subtype.ext
    change h.val * e.val - e.val * h.val = (2 : K) • e.val
    dsimp only [e, h]
    simp only [sub_mul, mul_sub, single_mul_single_one, ite_true, hi01.symm, ite_false]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hhf : ⁅h, f⁆ = (-2 : K) • f := by
    apply Subtype.ext
    change h.val * f.val - f.val * h.val = (-2 : K) • f.val
    dsimp only [f, h]
    simp only [sub_mul, mul_sub, single_mul_single_one, ite_true, hi01, ite_false]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hef : ⁅e, f⁆ = h := by
    apply Subtype.ext
    change e.val * f.val - f.val * e.val = h.val
    dsimp only [e, f, h]
    simp only [single_mul_single_one, ite_true]
  have hmem : ∀ k : ℕ,
      e ∈ LieAlgebra.derivedSeries K (slIdeal K p) k ∧
      f ∈ LieAlgebra.derivedSeries K (slIdeal K p) k ∧
      h ∈ LieAlgebra.derivedSeries K (slIdeal K p) k := by
    intro k
    induction k with
    | zero =>
      simp [LieAlgebra.derivedSeries_def]
    | succ k ih =>
      rcases ih with ⟨he_k, hf_k, hh_k⟩
      have hhe_mem : ⁅h, e⁆ ∈ LieAlgebra.derivedSeries K (slIdeal K p) (k + 1) := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie hh_k he_k
      have hhf_mem : ⁅h, f⁆ ∈ LieAlgebra.derivedSeries K (slIdeal K p) (k + 1) := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie hh_k hf_k
      have hef_mem : ⁅e, f⁆ ∈ LieAlgebra.derivedSeries K (slIdeal K p) (k + 1) := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie he_k hf_k
      refine ⟨?_, ?_, ?_⟩
      · have h1 := (LieAlgebra.derivedSeries K (slIdeal K p) (k + 1)).smul_mem (2 : K)⁻¹ hhe_mem
        rw [hhe, inv_smul_smul₀ h2ne] at h1
        exact h1
      · have h1 := (LieAlgebra.derivedSeries K (slIdeal K p) (k + 1)).smul_mem (-(2 : K)⁻¹) hhf_mem
        rw [hhf, smul_smul] at h1
        have hinv : -(2 : K)⁻¹ * (-2 : K) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ h2ne]
        rw [hinv, one_smul] at h1
        exact h1
      · rw [hef] at hef_mem
        exact hef_mem
  intro hsolv
  rcases (LieAlgebra.isSolvable_iff K (slIdeal K p)).mp hsolv with ⟨k, hk⟩
  have he_bot : e ∈ (⊥ : LieIdeal K (slIdeal K p)) := by
    rw [← hk]
    exact (hmem k).1
  rw [LieSubmodule.mem_bot] at he_bot
  have hval := congrArg (fun x : slIdeal K p => x.val i0 i1) he_bot
  simp [e] at hval

theorem OMA.solution : type_of% @OMA.S_mo_495981.main := by
  intro K _ p _ hp0 hp2 hp3
  refine ⟨slIdeal K p, inferInstance, inferInstance, inferInstance,
    killingForm_slIdeal_eq_zero, not_isSolvable_slIdeal hp0 hp2 hp3⟩
