import OMAStatements.S_mo_504129
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace OMA.S_mo_504129

open MvPolynomial
open scoped Pointwise

section Helpers

variable {k : Type*} [Field k]

private noncomputable def formPoly (c : Fin 3 → k) : MvPolynomial (Fin 5) k :=
  C (c 0) * (X 0 - X 3) + C (c 1) * (X 1 - X 4) + C (c 2) * X 2

private lemma formImage_eq_mk (c : Fin 3 → k) :
    formImage c = Ideal.Quotient.mk (srIdeal k) (formPoly c) := rfl

private lemma formPoly_smul (a : k) (c : Fin 3 → k) :
    formPoly (a • c) = C a * formPoly c := by
  simp only [formPoly, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma formImage_sub (c₁ c₂ : Fin 3 → k) :
    formImage (c₁ - c₂) = formImage c₁ - formImage c₂ := by
  have h : formPoly (c₁ - c₂) = formPoly c₁ - formPoly c₂ := by
    simp only [formPoly, Pi.sub_apply, map_sub]
    ring
  simp only [formImage_eq_mk, h, map_sub]

private lemma formImage_smul (a : k) (c : Fin 3 → k) :
    formImage (a • c) = Ideal.Quotient.mk (srIdeal k) (C a) * formImage c := by
  simp only [formImage_eq_mk, formPoly_smul, map_mul]

private lemma srIdeal_mem_gens :
    (X 0 * X 3 : MvPolynomial (Fin 5) k) ∈ srIdeal k ∧
    (X 0 * X 4 : MvPolynomial (Fin 5) k) ∈ srIdeal k ∧
    (X 1 * X 3 : MvPolynomial (Fin 5) k) ∈ srIdeal k ∧
    (X 1 * X 4 : MvPolynomial (Fin 5) k) ∈ srIdeal k := by
  refine ⟨Ideal.subset_span ?_, Ideal.subset_span ?_, Ideal.subset_span ?_, Ideal.subset_span ?_⟩ <;> simp

private lemma monomial_mem_srIdeal {d : Fin 5 →₀ ℕ} {a : k}
    (h01 : d 0 ≠ 0 ∨ d 1 ≠ 0) (h34 : d 3 ≠ 0 ∨ d 4 ≠ 0) :
    monomial d a ∈ srIdeal k := by
  have helper : ∀ (i j : Fin 5), i ≠ j → d i ≠ 0 → d j ≠ 0 →
      (X i * X j : MvPolynomial (Fin 5) k) ∈ srIdeal k →
      monomial d a ∈ srIdeal k := by
    intro i j hij hi hj hmem
    let e : Fin 5 →₀ ℕ := (d - Finsupp.single i 1) - Finsupp.single j 1
    have hd : d = e + (Finsupp.single i 1 + Finsupp.single j 1) := by
      ext t
      simp only [e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases h1 : i = t <;> by_cases h2 : j = t
      · exfalso; exact hij (h1.trans h2.symm)
      · subst h1; simp [h2]; omega
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
    have hmon : monomial d a = monomial e a * (X i * X j) := by
      rw [hd, X, X, monomial_mul, monomial_mul, mul_one, mul_one]
    rw [hmon]
    exact (srIdeal k).mul_mem_left _ hmem
  rcases srIdeal_mem_gens (k := k) with ⟨g03, g04, g13, g14⟩
  rcases h01 with h0 | h1 <;> rcases h34 with h3 | h4
  · exact helper 0 3 (by decide) h0 h3 g03
  · exact helper 0 4 (by decide) h0 h4 g04
  · exact helper 1 3 (by decide) h1 h3 g13
  · exact helper 1 4 (by decide) h1 h4 g14

-- Evaluation at 0 on SR k
private noncomputable def evalZeroPoly : MvPolynomial (Fin 5) k →+* k :=
  eval (fun _ => (0 : k))

private lemma srIdeal_le_ker_evalZeroPoly :
    srIdeal k ≤ RingHom.ker (evalZeroPoly (k := k)) := by
  rw [srIdeal, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [evalZeroPoly]

private noncomputable def evalZero : SR k →+* k :=
  Ideal.Quotient.lift (srIdeal k) evalZeroPoly (fun _ ha => srIdeal_le_ker_evalZeroPoly ha)

private lemma evalZero_formImage (c : Fin 3 → k) : evalZero (formImage c) = 0 := by
  change evalZeroPoly (formPoly c) = 0
  simp [evalZeroPoly, formPoly]

private lemma top_ne_ofList_smul_top (cs : List (Fin 3 → k)) :
    (⊤ : Submodule (SR k) (SR k)) ≠ Ideal.ofList (cs.map formImage) • ⊤ := by
  intro h
  have h1 : (1 : SR k) ∈ Ideal.ofList (cs.map formImage) := by
    have : (1 : SR k) ∈ (Ideal.ofList (cs.map formImage) • (⊤ : Submodule (SR k) (SR k))) := by
      rw [← h]; trivial
    simpa [smul_eq_mul, Ideal.mul_top] using this
  have hle : Ideal.ofList (cs.map formImage) ≤ RingHom.ker (evalZero (k := k)) := by
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_map] at hx
    rcases hx with ⟨c, _, rfl⟩
    exact evalZero_formImage c
  have h0 : evalZero (1 : SR k) = 0 := hle h1
  rw [map_one] at h0
  exact one_ne_zero h0

-- Two projections into MvPolynomial (Fin 3) k
private noncomputable def proj1Poly : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 3) k :=
  eval₂Hom C ![X 0, X 1, X 2, 0, 0]

private noncomputable def proj2Poly : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 3) k :=
  eval₂Hom C ![0, 0, X 2, X 0, X 1]

private lemma srIdeal_le_ker_proj1 : srIdeal k ≤ RingHom.ker (proj1Poly (k := k)) := by
  rw [srIdeal, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [proj1Poly]

private lemma srIdeal_le_ker_proj2 : srIdeal k ≤ RingHom.ker (proj2Poly (k := k)) := by
  rw [srIdeal, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [proj2Poly]

private noncomputable def proj1 : SR k →+* MvPolynomial (Fin 3) k :=
  Ideal.Quotient.lift (srIdeal k) proj1Poly (fun _ ha => srIdeal_le_ker_proj1 ha)

private noncomputable def proj2 : SR k →+* MvPolynomial (Fin 3) k :=
  Ideal.Quotient.lift (srIdeal k) proj2Poly (fun _ ha => srIdeal_le_ker_proj2 ha)

private lemma proj1Poly_monomial (d : Fin 5 →₀ ℕ) (a : k) :
    proj1Poly (monomial d a) =
      if d 3 = 0 ∧ d 4 = 0 then
        monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)) a
      else 0 := by
  rw [proj1Poly, eval₂Hom_monomial]
  have hprod : (d.prod fun i e => (![X 0, X 1, X 2, 0, 0] : Fin 5 → MvPolynomial (Fin 3) k) i ^ e) =
      (X 0 : MvPolynomial (Fin 3) k) ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 *
        (0 : MvPolynomial (Fin 3) k) ^ d 3 * 0 ^ d 4 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp [Fin.prod_univ_five, mul_assoc]
  rw [hprod]
  split_ifs with h
  · rcases h with ⟨h3, h4⟩
    rw [h3, h4]
    simp [X, monomial_pow, C_mul_monomial, monomial_mul]
  · have h34 : d 3 ≠ 0 ∨ d 4 ≠ 0 := by tauto
    rcases h34 with h3 | h4
    · rw [zero_pow h3]; simp
    · rw [zero_pow h4]; simp

private lemma proj2Poly_monomial (d : Fin 5 →₀ ℕ) (a : k) :
    proj2Poly (monomial d a) =
      if d 0 = 0 ∧ d 1 = 0 then
        monomial (Finsupp.single 0 (d 3) + Finsupp.single 1 (d 4) + Finsupp.single 2 (d 2)) a
      else 0 := by
  rw [proj2Poly, eval₂Hom_monomial]
  have hprod : (d.prod fun i e => (![0, 0, X 2, X 0, X 1] : Fin 5 → MvPolynomial (Fin 3) k) i ^ e) =
      (0 : MvPolynomial (Fin 3) k) ^ d 0 * 0 ^ d 1 * X 2 ^ d 2 * X 0 ^ d 3 * X 1 ^ d 4 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp [Fin.prod_univ_five, mul_assoc]
  rw [hprod]
  split_ifs with h
  · rcases h with ⟨h0, h1⟩
    rw [h0, h1]
    simp only [pow_zero, one_mul, X, monomial_pow, C_mul_monomial, monomial_mul, mul_one, one_pow]
    refine congrArg (fun u => monomial u a) ?_
    ext i; fin_cases i <;> simp
  · have h01 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by tauto
    rcases h01 with h0 | h1
    · rw [zero_pow h0]; simp
    · rw [zero_pow h1]; simp

private lemma mem_srIdeal_of_proj1_proj2_eq_zero {p : MvPolynomial (Fin 5) k}
    (h1 : proj1Poly p = 0) (h2 : proj2Poly p = 0) : p ∈ srIdeal k := by
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have hcoeff : coeff d p ≠ 0 := mem_support_iff.mp hd
  by_cases h34 : d 3 = 0 ∧ d 4 = 0
  · exfalso
    let e : Fin 3 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)
    have hc : coeff e (proj1Poly p) = coeff d p := by
      conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [proj1Poly_monomial, if_pos h34, coeff_monomial, if_pos rfl]
      · intro b _ hbd
        rw [proj1Poly_monomial]
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro heq
          apply hbd
          ext i; fin_cases i
          · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
          · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
          · exact hb.1.trans h34.1.symm
          · exact hb.2.trans h34.2.symm
        · simp
      · intro hnd; exact absurd hd hnd
    rw [h1, coeff_zero] at hc
    exact hcoeff hc.symm
  · by_cases h01 : d 0 = 0 ∧ d 1 = 0
    · exfalso
      let e : Fin 3 →₀ ℕ := Finsupp.single 0 (d 3) + Finsupp.single 1 (d 4) + Finsupp.single 2 (d 2)
      have hc : coeff e (proj2Poly p) = coeff d p := by
        conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
        rw [Finset.sum_eq_single d]
        · rw [proj2Poly_monomial, if_pos h01, coeff_monomial, if_pos rfl]
        · intro b _ hbd
          rw [proj2Poly_monomial]
          split_ifs with hb
          · rw [coeff_monomial, if_neg]
            intro heq
            apply hbd
            ext i; fin_cases i
            · exact hb.1.trans h01.1.symm
            · exact hb.2.trans h01.2.symm
            · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
            · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
            · simpa [e] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
          · simp
        · intro hnd; exact absurd hd hnd
      rw [h2, coeff_zero] at hc
      exact hcoeff hc.symm
    · exact monomial_mem_srIdeal (by tauto) (by tauto)

private lemma eq_zero_of_proj1_proj2 {x : SR k} (h1 : proj1 x = 0) (h2 : proj2 x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact mem_srIdeal_of_proj1_proj2_eq_zero h1 h2

private lemma proj1_formImage (c : Fin 3 → k) :
    proj1 (formImage c) = C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2 := by
  change proj1Poly (formPoly c) = _
  simp [proj1Poly, formPoly]

private lemma proj2_formImage (c : Fin 3 → k) :
    proj2 (formImage c) = C (-c 0) * X 0 + C (-c 1) * X 1 + C (c 2) * X 2 := by
  change proj2Poly (formPoly c) = _
  simp [proj2Poly, formPoly, map_neg]

private lemma lin_fin3_ne_zero {a b c : k} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) k) ≠ 0 := by
  intro h0
  rcases h with ha | hb | hc
  · have := congrArg (coeff (Finsupp.single 0 1)) h0
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] at this
    exact ha this
  · have := congrArg (coeff (Finsupp.single 1 1)) h0
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] at this
    exact hb this
  · have := congrArg (coeff (Finsupp.single 2 1)) h0
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] at this
    exact hc this

private lemma isSMulRegular_formImage {c : Fin 3 → k} (hc : c ≠ 0) :
    IsSMulRegular (SR k) (formImage c) := by
  have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
  have hp1 : proj1 (formImage c) ≠ 0 := by
    rw [proj1_formImage]
    exact lin_fin3_ne_zero hne
  have hp2 : proj2 (formImage c) ≠ 0 := by
    rw [proj2_formImage]
    exact lin_fin3_ne_zero (by
      rcases hne with h | h | h
      · exact Or.inl (neg_ne_zero.mpr h)
      · exact Or.inr (Or.inl (neg_ne_zero.mpr h))
      · exact Or.inr (Or.inr h))
  intro x y hxy
  have hsub : formImage c * (x - y) = 0 := by
    have : formImage c * x = formImage c * y := hxy
    rw [mul_sub, this, sub_self]
  have h1 : proj1 (x - y) = 0 := by
    have := congrArg proj1 hsub
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hp1
  have h2 : proj2 (x - y) = 0 := by
    have := congrArg proj2 hsub
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hp2
  exact sub_eq_zero.mp (eq_zero_of_proj1_proj2 h1 h2)

-- Subcase 2a: c₀ 2 ≠ 0
private lemma reg_mod_of_c0_2_ne_zero {c₀ c₁ : Fin 3 → k} (hc0 : c₀ 2 ≠ 0)
    (hli : ∀ a b : k, a • c₀ + b • c₁ = 0 → a = 0 ∧ b = 0) :
    ∀ x : SR k, formImage c₁ * x ∈ Ideal.span {formImage c₀} →
      x ∈ Ideal.span {formImage c₀} := by
  let x2sub : MvPolynomial (Fin 5) k :=
    -(C (c₀ 2)⁻¹ * (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4)))
  let σPoly : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) k :=
    eval₂Hom C ![X 0, X 1, x2sub, X 3, X 4]
  have hsr : ∀ p ∈ srIdeal k, σPoly p ∈ srIdeal k := by
    intro p hp
    have hle : srIdeal k ≤ Ideal.comap σPoly (srIdeal k) := by
      rw [srIdeal, Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases srIdeal_mem_gens (k := k) with ⟨g03, g04, g13, g14⟩
      rcases hq with rfl | rfl | rfl | rfl
      · change σPoly (X 0 * X 3) ∈ srIdeal k; simpa [σPoly] using g03
      · change σPoly (X 0 * X 4) ∈ srIdeal k; simpa [σPoly] using g04
      · change σPoly (X 1 * X 3) ∈ srIdeal k; simpa [σPoly] using g13
      · change σPoly (X 1 * X 4) ∈ srIdeal k; simpa [σPoly] using g14
    exact hle hp
  let σ : SR k →+* SR k :=
    Ideal.Quotient.lift (srIdeal k) ((Ideal.Quotient.mk (srIdeal k)).comp σPoly) (by
      intro a ha
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hsr a ha)
  have hσ_c0 : σ (formImage c₀) = 0 := by
    change Ideal.Quotient.mk (srIdeal k) (σPoly (formPoly c₀)) = 0
    have hpoly : σPoly (formPoly c₀) = 0 := by
      simp only [σPoly, formPoly, x2sub, map_add, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hinv : (C (c₀ 2) : MvPolynomial (Fin 5) k) * C (c₀ 2)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
      have h1 : (C (c₀ 0) : MvPolynomial (Fin 5) k) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4) +
            C (c₀ 2) * -(C (c₀ 2)⁻¹ * (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4)))
          = (1 - C (c₀ 2) * C (c₀ 2)⁻¹) *
              (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4)) := by ring
      rw [h1, hinv, sub_self, zero_mul]
    rw [hpoly, map_zero]
  have hsub_mem : ∀ z : SR k, z - σ z ∈ Ideal.span {formImage c₀} := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C a =>
      change Ideal.Quotient.mk (srIdeal k) (C a) - Ideal.Quotient.mk (srIdeal k) (σPoly (C a)) ∈ _
      simp [σPoly]
    | add p q hp hq =>
      have : Ideal.Quotient.mk (srIdeal k) (p + q) - σ (Ideal.Quotient.mk (srIdeal k) (p + q)) =
          (Ideal.Quotient.mk (srIdeal k) p - σ (Ideal.Quotient.mk (srIdeal k) p)) +
          (Ideal.Quotient.mk (srIdeal k) q - σ (Ideal.Quotient.mk (srIdeal k) q)) := by
        simp only [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      have hXi : Ideal.Quotient.mk (srIdeal k) (X i) - σ (Ideal.Quotient.mk (srIdeal k) (X i)) ∈
          Ideal.span {formImage c₀} := by
        fin_cases i
        · change Ideal.Quotient.mk (srIdeal k) (X 0) - Ideal.Quotient.mk (srIdeal k) (σPoly (X 0)) ∈ _
          simp [σPoly]
        · change Ideal.Quotient.mk (srIdeal k) (X 1) - Ideal.Quotient.mk (srIdeal k) (σPoly (X 1)) ∈ _
          simp [σPoly]
        · change Ideal.Quotient.mk (srIdeal k) (X 2) - Ideal.Quotient.mk (srIdeal k) (σPoly (X 2)) ∈ _
          have h2 : (X 2 : MvPolynomial (Fin 5) k) - σPoly (X 2) = C (c₀ 2)⁻¹ * formPoly c₀ := by
            simp only [σPoly, formPoly, x2sub, eval₂Hom_X', Matrix.cons_val]
            have hinv : (C (c₀ 2)⁻¹ : MvPolynomial (Fin 5) k) * C (c₀ 2) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
            calc (X 2 : MvPolynomial (Fin 5) k) - -(C (c₀ 2)⁻¹ * (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4)))
                = C (c₀ 2)⁻¹ * (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4)) +
                    (C (c₀ 2)⁻¹ * C (c₀ 2)) * X 2 := by rw [hinv, one_mul]; ring
              _ = C (c₀ 2)⁻¹ * (C (c₀ 0) * (X 0 - X 3) + C (c₀ 1) * (X 1 - X 4) + C (c₀ 2) * X 2) := by ring
          rw [← map_sub, h2, map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        · change Ideal.Quotient.mk (srIdeal k) (X 3) - Ideal.Quotient.mk (srIdeal k) (σPoly (X 3)) ∈ _
          simp [σPoly]
        · change Ideal.Quotient.mk (srIdeal k) (X 4) - Ideal.Quotient.mk (srIdeal k) (σPoly (X 4)) ∈ _
          simp [σPoly]
      let xp := Ideal.Quotient.mk (srIdeal k) p
      let xi := Ideal.Quotient.mk (srIdeal k) (X i)
      have hdecomp : xp * xi - σ (xp * xi) = (xp - σ xp) * xi + σ xp * (xi - σ xi) := by
        rw [map_mul]; ring
      change xp * xi - σ (xp * xi) ∈ _
      rw [hdecomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXi)
  let c' : Fin 3 → k := c₁ - (c₁ 2 * (c₀ 2)⁻¹) • c₀
  have hc'_ne : c' ≠ 0 := by
    intro h0
    have hcomb : (-(c₁ 2 * (c₀ 2)⁻¹)) • c₀ + (1 : k) • c₁ = 0 := by
      rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]
      exact h0
    exact one_ne_zero (hli _ _ hcomb).2
  have hσ_c1 : σ (formImage c₁) = formImage c' := by
    change Ideal.Quotient.mk (srIdeal k) (σPoly (formPoly c₁)) = Ideal.Quotient.mk (srIdeal k) (formPoly c')
    congr 1
    simp only [σPoly, formPoly, x2sub, c', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h2 : (C (c₁ 2) : MvPolynomial (Fin 5) k) - C (c₁ 2) * C (c₀ 2)⁻¹ * C (c₀ 2) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      have hinv : c₀ 2 * (c₀ 2)⁻¹ = 1 := mul_inv_cancel₀ hc0
      have : c₁ 2 - c₁ 2 * (c₀ 2)⁻¹ * c₀ 2 = 0 := by
        calc c₁ 2 - c₁ 2 * (c₀ 2)⁻¹ * c₀ 2 = c₁ 2 * (1 - c₀ 2 * (c₀ 2)⁻¹) := by ring
          _ = 0 := by rw [hinv, sub_self, mul_zero]
      rw [this, map_zero]
    rw [h2, zero_mul, add_zero]
    ring
  intro x hx
  rw [Ideal.mem_span_singleton] at hx
  rcases hx with ⟨y, hy⟩
  have hσ0 : σ (formImage c₁) * σ x = 0 := by
    rw [← map_mul, hy, map_mul, hσ_c0, zero_mul]
  rw [hσ_c1] at hσ0
  have hσx : σ x = 0 := by
    have hreg := isSMulRegular_formImage hc'_ne
    exact hreg (by simpa [smul_eq_mul] using hσ0)
  have := hsub_mem x
  rw [hσx, sub_zero] at this
  exact this

-- Subcase 2b: c₀ 2 = 0 and c₁ 2 ≠ 0, using coeff2 extraction on X 2
private noncomputable def coeff2 (d : ℕ) (p : MvPolynomial (Fin 5) k) : MvPolynomial (Fin 5) k :=
  ∑ m ∈ p.support.filter (fun m => m 2 = d), monomial (m.erase 2) (coeff m p)

private lemma coeff2_coeff (d : ℕ) (p : MvPolynomial (Fin 5) k) (e : Fin 5 →₀ ℕ) :
    coeff e (coeff2 d p) = if e 2 = 0 then coeff (e + Finsupp.single 2 d) p else 0 := by
  rw [coeff2, coeff_sum]
  split_ifs with he
  · by_cases hmem : e + Finsupp.single 2 d ∈ p.support
    · rw [Finset.sum_eq_single (e + Finsupp.single 2 d)]
      · have herase : (e + Finsupp.single 2 d).erase 2 = e := by
          ext i
          by_cases hi : i = 2
          · subst hi; simp [he]
          · simp [Finsupp.erase_ne hi, Finsupp.single_apply, Ne.symm hi]
        rw [herase, coeff_monomial, if_pos rfl]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        rw [coeff_monomial, if_neg]
        intro hEq
        apply hne
        ext i
        by_cases hi : i = 2
        · subst hi; simp [hm.2, he]
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f i) hEq
          simp [Finsupp.erase_ne hi] at this
          simp [Finsupp.single_apply, Ne.symm hi, this]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter]
        exact ⟨hmem, by simp [he]⟩
    · have h0 : coeff (e + Finsupp.single 2 d) p = 0 := notMem_support_iff.mp hmem
      rw [h0]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [coeff_monomial, if_neg]
      intro hEq
      apply hmem
      have hmeq : m = e + Finsupp.single 2 d := by
        ext i
        by_cases hi : i = 2
        · subst hi; simp [hm.2, he]
        · have := congrArg (fun f : Fin 5 →₀ ℕ => f i) hEq
          simp [Finsupp.erase_ne hi] at this
          simp [Finsupp.single_apply, Ne.symm hi, this]
      rw [← hmeq]
      exact hm.1
  · apply Finset.sum_eq_zero
    intro m _
    rw [coeff_monomial, if_neg]
    intro hEq
    have := congrArg (fun f : Fin 5 →₀ ℕ => f 2) hEq
    simp at this
    exact he this.symm

private lemma coeff2_add (d : ℕ) (p q : MvPolynomial (Fin 5) k) :
    coeff2 d (p + q) = coeff2 d p + coeff2 d q := by
  ext e
  rw [coeff_add, coeff2_coeff, coeff2_coeff, coeff2_coeff]
  split_ifs <;> simp

private lemma coeff2_zero (d : ℕ) : coeff2 d (0 : MvPolynomial (Fin 5) k) = 0 := by
  ext e; rw [coeff2_coeff]; split_ifs <;> simp

private lemma coeff2_mul_monomial_of_no_X2 (d : ℕ) (p : MvPolynomial (Fin 5) k)
    (m : Fin 5 →₀ ℕ) (a : k) (hm : m 2 = 0) :
    coeff2 d (p * monomial m a) = coeff2 d p * monomial m a := by
  ext e
  rw [coeff2_coeff]
  have hcm : ∀ (q : MvPolynomial (Fin 5) k) (u : Fin 5 →₀ ℕ),
      coeff u (q * monomial m a) = if m ≤ u then coeff (u - m) q * a else 0 := by
    intro q u
    rw [mul_comm, coeff_monomial_mul']
    split_ifs <;> ring
  rw [hcm (coeff2 d p) e, hcm p (e + Finsupp.single 2 d)]
  by_cases he : e 2 = 0
  · rw [if_pos he]
    have hiff : m ≤ e + Finsupp.single 2 d ↔ m ≤ e := by
      constructor
      · intro h i
        have hi := h i
        simp only [Finsupp.add_apply, Finsupp.single_apply] at hi
        split_ifs at hi with h2
        · subst h2; omega
        · exact hi
      · intro h i
        have hi := h i
        simp only [Finsupp.add_apply]
        omega
    by_cases hle : m ≤ e
    · rw [if_pos (hiff.mpr hle), if_pos hle, coeff2_coeff, if_pos (by simp [he])]
      have hsub : e + Finsupp.single 2 d - m = (e - m) + Finsupp.single 2 d := by
        ext i
        have hmi : m i ≤ e i := hle i
        simp only [Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      rw [hsub]
    · rw [if_neg (fun h => hle (hiff.mp h)), if_neg hle]
  · rw [if_neg he]
    split_ifs with hle
    · rw [coeff2_coeff, if_neg]
      · simp
      · intro h0
        apply he
        have : e 2 - m 2 = 0 := h0
        omega
    · rfl

private lemma coeff2_mul_of_no_X2 (d : ℕ) (p s : MvPolynomial (Fin 5) k)
    (hs : ∀ m ∈ s.support, m 2 = 0) :
    coeff2 d (p * s) = coeff2 d p * s := by
  conv_lhs => rw [s.as_sum, Finset.mul_sum]
  conv_rhs => rw [s.as_sum, Finset.mul_sum]
  have hsum : ∀ (S : Finset (Fin 5 →₀ ℕ)) (f : (Fin 5 →₀ ℕ) → MvPolynomial (Fin 5) k),
      coeff2 d (∑ m ∈ S, f m) = ∑ m ∈ S, coeff2 d (f m) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [coeff2_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, coeff2_add, ih, Finset.sum_insert ha]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro m hm
  exact coeff2_mul_monomial_of_no_X2 d p m (coeff m s) (hs m hm)

private lemma coeff2_mul_X2 (d : ℕ) (p : MvPolynomial (Fin 5) k) :
    coeff2 (d + 1) (p * X 2) = coeff2 d p := by
  ext e
  rw [coeff2_coeff, coeff2_coeff]
  split_ifs with he
  · have h1 : e + Finsupp.single 2 (d + 1) = (e + Finsupp.single 2 d) + Finsupp.single 2 1 := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h1, coeff_mul_X]
  · rfl

private lemma coeff2_eq_zero_of_gt (p : MvPolynomial (Fin 5) k) (d : ℕ)
    (hd : ∀ m ∈ p.support, m 2 < d) : coeff2 d p = 0 := by
  ext e
  rw [coeff2_coeff, coeff_zero]
  split_ifs with he
  · apply notMem_support_iff.mp
    intro hmem
    have hlt := hd _ hmem
    simp [he] at hlt
  · rfl

private lemma sum_coeff2_mul_X2_pow (p : MvPolynomial (Fin 5) k) (N : ℕ)
    (hN : ∀ m ∈ p.support, m 2 < N) :
    p = ∑ d ∈ Finset.range N, coeff2 d p * (X 2 : MvPolynomial (Fin 5) k) ^ d := by
  ext e
  rw [coeff_sum]
  have hcm : ∀ d : ℕ, coeff e (coeff2 d p * (X 2 : MvPolynomial (Fin 5) k) ^ d) =
      if e 2 = d then coeff e p else 0 := by
    intro d
    rw [X, monomial_pow, one_pow, mul_comm, coeff_monomial_mul']
    have hsd : d • Finsupp.single (2 : Fin 5) 1 = Finsupp.single 2 d := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsd]
    split_ifs with h1 h2 h2
    · rw [coeff2_coeff]
      have hsub : (e - Finsupp.single (2 : Fin 5) d) 2 = 0 := by
        simp [Finsupp.tsub_apply, h2]
      rw [if_pos hsub, one_mul]
      have heq : (e - Finsupp.single (2 : Fin 5) d) + Finsupp.single 2 d = e := by
        ext i
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      rw [heq]
    · rw [coeff2_coeff]
      have hsub : (e - Finsupp.single (2 : Fin 5) d) 2 ≠ 0 := by
        have hle : d ≤ e 2 := by simpa using h1 2
        simp [Finsupp.tsub_apply]; omega
      rw [if_neg hsub, mul_zero]
    · exfalso; apply h1; intro i
      simp only [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · omega
    · rfl
  simp_rw [hcm]
  by_cases hmem : e ∈ p.support
  · rw [Finset.sum_eq_single (e 2)]
    · simp
    · intro d _ hd; rw [if_neg (Ne.symm hd)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (hN e hmem)) hnot
  · have h0 : coeff e p = 0 := notMem_support_iff.mp hmem
    rw [h0]
    simp

private lemma no_X2_support_of_mul_X {i j : Fin 5} (hi : i ≠ 2) (hj : j ≠ 2) :
    ∀ m ∈ (X i * X j : MvPolynomial (Fin 5) k).support, m 2 = 0 := by
  intro m hm
  have hmon : (X i * X j : MvPolynomial (Fin 5) k) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [X, X, monomial_mul, mul_one]
  rw [hmon] at hm
  have hmeq : m = Finsupp.single i 1 + Finsupp.single j 1 := by
    by_contra hne
    have := mem_support_iff.mp hm
    rw [coeff_monomial, if_neg (Ne.symm hne)] at this
    exact this rfl
  rw [hmeq]
  simp [Finsupp.add_apply, Finsupp.single_apply, hi, hj]

private lemma reg_mod_of_c0_2_eq_zero {c₀ c₁ : Fin 3 → k} (hc0 : c₀ 2 = 0) (hc1 : c₁ 2 ≠ 0) :
    ∀ x : SR k, formImage c₁ * x ∈ Ideal.span {formImage c₀} →
      x ∈ Ideal.span {formImage c₀} := by
  classical
  let I₀ : Ideal (MvPolynomial (Fin 5) k) := srIdeal k ⊔ Ideal.span {formPoly c₀}
  have hI0_eq : I₀ = Ideal.span {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4, formPoly c₀} := by
    rw [show I₀ = srIdeal k ⊔ Ideal.span {formPoly c₀} from rfl, srIdeal, ← Ideal.span_union]
    congr 1
    ext p
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hgen_no_X2 : ∀ s ∈ ({X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4, formPoly c₀} :
      Set (MvPolynomial (Fin 5) k)), ∀ m ∈ s.support, m 2 = 0 := by
    intro s hs m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact no_X2_support_of_mul_X (by decide) (by decide) m hm
    · exact no_X2_support_of_mul_X (by decide) (by decide) m hm
    · exact no_X2_support_of_mul_X (by decide) (by decide) m hm
    · exact no_X2_support_of_mul_X (by decide) (by decide) m hm
    · have hfp : formPoly c₀ = C (c₀ 0) * X 0 - C (c₀ 0) * X 3 + C (c₀ 1) * X 1 - C (c₀ 1) * X 4 := by
        simp [formPoly, hc0]; ring
      rw [hfp] at hm
      have hne : coeff m (C (c₀ 0) * X 0 - C (c₀ 0) * X 3 + C (c₀ 1) * X 1 - C (c₀ 1) * X 4) ≠ 0 :=
        mem_support_iff.mp hm
      by_contra hm2
      apply hne
      have hzero : ∀ (i : Fin 5) (a : k), i ≠ 2 → coeff m (C a * X i) = 0 := by
        intro i a hi
        rw [coeff_C_mul, coeff_X]
        split_ifs with h
        · exfalso; apply hm2; rw [← h]; simp [Finsupp.single_apply, hi]
        · simp
      simp only [coeff_sub, coeff_add, hzero 0 _ (by decide), hzero 3 _ (by decide),
        hzero 1 _ (by decide), hzero 4 _ (by decide), sub_self, add_zero]
  have hcoeff2_mem : ∀ h ∈ I₀, ∀ d : ℕ, coeff2 d h ∈ I₀ := by
    intro h hh d
    have hmem_span : ∀ (S : Finset (MvPolynomial (Fin 5) k)),
        (∀ s ∈ S, ∀ m ∈ s.support, m 2 = 0) →
        ∀ q ∈ Ideal.span (S : Set (MvPolynomial (Fin 5) k)),
        coeff2 d q ∈ Ideal.span (S : Set (MvPolynomial (Fin 5) k)) := by
      intro S hS q hq
      rw [Submodule.mem_span_finset] at hq
      rcases hq with ⟨f, _, hfq⟩
      rw [← hfq]
      have hsum : ∀ (T : Finset (MvPolynomial (Fin 5) k))
          (g : MvPolynomial (Fin 5) k → MvPolynomial (Fin 5) k),
          coeff2 d (∑ s ∈ T, g s) = ∑ s ∈ T, coeff2 d (g s) := by
        intro T g
        induction T using Finset.induction_on with
        | empty => simp [coeff2_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, coeff2_add, ih, Finset.sum_insert ha]
      rw [hsum]
      apply Ideal.sum_mem
      intro s hs
      rw [smul_eq_mul, coeff2_mul_of_no_X2 d (f s) s (hS s hs)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr hs))
    let S : Finset (MvPolynomial (Fin 5) k) :=
      {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4, formPoly c₀}
    have hScoe : (S : Set (MvPolynomial (Fin 5) k)) =
        {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4, formPoly c₀} := by
      simp [S]
    rw [hI0_eq, ← hScoe] at hh ⊢
    exact hmem_span S (fun s hs => hgen_no_X2 s (hScoe ▸ Finset.mem_coe.mpr hs)) h hh
  -- Now prove: if formPoly c₁ * p ∈ I₀ then p ∈ I₀
  let g₁ : MvPolynomial (Fin 5) k := C (c₁ 0) * (X 0 - X 3) + C (c₁ 1) * (X 1 - X 4)
  have hf1_eq : formPoly c₁ = g₁ + C (c₁ 2) * X 2 := rfl
  have hg1_no_X2 : ∀ m ∈ g₁.support, m 2 = 0 := by
    intro m hm
    have hg1' : g₁ = C (c₁ 0) * X 0 - C (c₁ 0) * X 3 + C (c₁ 1) * X 1 - C (c₁ 1) * X 4 := by
      simp [g₁]; ring
    rw [hg1'] at hm
    have hne : coeff m (C (c₁ 0) * X 0 - C (c₁ 0) * X 3 + C (c₁ 1) * X 1 - C (c₁ 1) * X 4) ≠ 0 :=
      mem_support_iff.mp hm
    by_contra hm2
    apply hne
    have hzero : ∀ (i : Fin 5) (a : k), i ≠ 2 → coeff m (C a * X i) = 0 := by
      intro i a hi
      rw [coeff_C_mul, coeff_X]
      split_ifs with h
      · exfalso; apply hm2; rw [← h]; simp [Finsupp.single_apply, hi]
      · simp
    simp only [coeff_sub, coeff_add, hzero 0 _ (by decide), hzero 3 _ (by decide),
      hzero 1 _ (by decide), hzero 4 _ (by decide), sub_self, add_zero]
  have hpoly_reg : ∀ p : MvPolynomial (Fin 5) k, formPoly c₁ * p ∈ I₀ → p ∈ I₀ := by
    intro p hp
    let N : ℕ := p.support.sup (fun m => m 2) + 1
    have hN : ∀ m ∈ p.support, m 2 < N := fun m hm =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m : Fin 5 →₀ ℕ => m 2) hm)
    have hdesc : ∀ t : ℕ, t ≤ N → coeff2 (N - t) p ∈ I₀ := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [Nat.sub_zero, coeff2_eq_zero_of_gt p N hN]
        exact I₀.zero_mem
      | succ t ih =>
        intro ht
        have hprev : coeff2 (N - t) p ∈ I₀ := ih (Nat.le_of_succ_le ht)
        have hstep : N - t = (N - (t + 1)) + 1 := by omega
        have hmem1 : coeff2 ((N - (t + 1)) + 1) (formPoly c₁ * p) ∈ I₀ :=
          hcoeff2_mem (formPoly c₁ * p) hp _
        have hsplit : formPoly c₁ * p = p * g₁ + (C (c₁ 2) * p) * X 2 := by
          rw [hf1_eq]; ring
        rw [hsplit, coeff2_add, coeff2_mul_of_no_X2 _ p g₁ hg1_no_X2, coeff2_mul_X2] at hmem1
        have hCmul : coeff2 (N - (t + 1)) (C (c₁ 2) * p) = C (c₁ 2) * coeff2 (N - (t + 1)) p := by
          rw [mul_comm, show (C (c₁ 2) : MvPolynomial (Fin 5) k) = monomial 0 (c₁ 2) from rfl,
              coeff2_mul_monomial_of_no_X2 _ p 0 (c₁ 2) rfl, mul_comm]
        rw [hCmul] at hmem1
        have h1 : coeff2 ((N - (t + 1)) + 1) p * g₁ ∈ I₀ := by
          rw [← hstep]; exact I₀.mul_mem_right g₁ hprev
        have h2 : C (c₁ 2) * coeff2 (N - (t + 1)) p ∈ I₀ := by
          have := I₀.sub_mem hmem1 h1
          simpa using this
        have h3 := I₀.mul_mem_left (C (c₁ 2)⁻¹) h2
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul] at h3
        exact h3
    rw [sum_coeff2_mul_X2_pow p N hN]
    apply Ideal.sum_mem
    intro d hd
    have hlt : d < N := Finset.mem_range.mp hd
    have hcd : coeff2 d p ∈ I₀ := by
      have := hdesc (N - d) (Nat.sub_le N d)
      rwa [Nat.sub_sub_self (Nat.le_of_lt hlt)] at this
    exact I₀.mul_mem_right _ hcd
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_span_singleton] at hx ⊢
  rcases hx with ⟨y, hy⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : formPoly c₁ * p - formPoly c₀ * q ∈ srIdeal k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul]
    change formImage c₁ * Ideal.Quotient.mk (srIdeal k) p -
      formImage c₀ * Ideal.Quotient.mk (srIdeal k) q = 0
    rw [hy, sub_self]
  have hfpI0 : formPoly c₁ * p ∈ I₀ := by
    have h1 : formPoly c₁ * p - formPoly c₀ * q ∈ I₀ :=
      Ideal.mem_sup_left hsub
    have h2 : formPoly c₀ * q ∈ I₀ :=
      Ideal.mem_sup_right (Ideal.mul_mem_right q _ (Ideal.subset_span rfl))
    simpa using I₀.add_mem h1 h2
  have hpI0 : p ∈ I₀ := hpoly_reg p hfpI0
  rw [show I₀ = srIdeal k ⊔ Ideal.span {formPoly c₀} from rfl, Submodule.mem_sup] at hpI0
  rcases hpI0 with ⟨a, ha, b, hb, hab⟩
  rw [Ideal.mem_span_singleton] at hb
  rcases hb with ⟨r, rfl⟩
  refine ⟨Ideal.Quotient.mk (srIdeal k) r, ?_⟩
  rw [← hab, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  rfl

-- Negative direction tools: degree-1 linear functionals L03 and L14
private noncomputable def L03 (p : MvPolynomial (Fin 5) k) : k :=
  coeff (Finsupp.single 0 1) p + coeff (Finsupp.single 3 1) p

private noncomputable def L14 (p : MvPolynomial (Fin 5) k) : k :=
  coeff (Finsupp.single 1 1) p + coeff (Finsupp.single 4 1) p

private lemma coeff_single_mul_X_mul_X (t i j : Fin 5) (p : MvPolynomial (Fin 5) k) :
    coeff (Finsupp.single t 1) (p * (X i * X j)) = 0 := by
  rw [X, X, monomial_mul, mul_one, mul_comm, coeff_monomial_mul']
  rw [if_neg]
  intro hle
  have hsum : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 5 →₀ ℕ).sum (fun _ n => n) ≤
      (Finsupp.single t 1 : Fin 5 →₀ ℕ).sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum (fun u _ => hle u)
  have hL : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 5 →₀ ℕ).sum (fun _ n => n) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hR : (Finsupp.single t 1 : Fin 5 →₀ ℕ).sum (fun _ n => n) = 1 := by
    rw [Finsupp.sum_single_index rfl]
  omega

private lemma coeff_single_mul_X_eq (t i : Fin 5) (p : MvPolynomial (Fin 5) k) :
    coeff (Finsupp.single t 1) (p * X i) = if t = i then coeff 0 p else 0 := by
  rw [X, mul_comm, coeff_monomial_mul']
  split_ifs with h1 h2 h2
  · subst h2; simp
  · exfalso; apply h2
    have hi := h1 i
    simp [Finsupp.single_apply, h2] at hi
  · exfalso; subst h2; exact h1 le_rfl
  · rfl

private lemma L03_add (p q : MvPolynomial (Fin 5) k) : L03 (p + q) = L03 p + L03 q := by
  simp only [L03, coeff_add]; ring

private lemma L14_add (p q : MvPolynomial (Fin 5) k) : L14 (p + q) = L14 p + L14 q := by
  simp only [L14, coeff_add]; ring

private lemma L03_zero : L03 (0 : MvPolynomial (Fin 5) k) = 0 := by simp [L03]
private lemma L14_zero : L14 (0 : MvPolynomial (Fin 5) k) = 0 := by simp [L14]

private lemma L03_mul_formPoly (p : MvPolynomial (Fin 5) k) (c : Fin 3 → k) :
    L03 (p * formPoly c) = 0 := by
  have hexp : p * formPoly c = (p * C (c 0)) * X 0 - (p * C (c 0)) * X 3 +
      (p * C (c 1)) * X 1 - (p * C (c 1)) * X 4 + (p * C (c 2)) * X 2 := by
    simp only [formPoly]; ring
  rw [hexp]
  simp only [L03, coeff_add, coeff_sub, coeff_single_mul_X_eq]
  simp

private lemma L14_mul_formPoly (p : MvPolynomial (Fin 5) k) (c : Fin 3 → k) :
    L14 (p * formPoly c) = 0 := by
  have hexp : p * formPoly c = (p * C (c 0)) * X 0 - (p * C (c 0)) * X 3 +
      (p * C (c 1)) * X 1 - (p * C (c 1)) * X 4 + (p * C (c 2)) * X 2 := by
    simp only [formPoly]; ring
  rw [hexp]
  simp only [L14, coeff_add, coeff_sub, coeff_single_mul_X_eq]
  simp

private lemma L03_srIdeal {p : MvPolynomial (Fin 5) k} (hp : p ∈ srIdeal k) : L03 p = 0 := by
  classical
  let S : Finset (MvPolynomial (Fin 5) k) := {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4}
  have hS : (S : Set (MvPolynomial (Fin 5) k)) = {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4} := by
    simp [S]
  rw [srIdeal, ← hS, Submodule.mem_span_finset] at hp
  rcases hp with ⟨f, _, rfl⟩
  have hsum : ∀ (T : Finset (MvPolynomial (Fin 5) k)) (g : MvPolynomial (Fin 5) k → MvPolynomial (Fin 5) k),
      L03 (∑ s ∈ T, g s) = ∑ s ∈ T, L03 (g s) := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp [L03_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, L03_add, ih, Finset.sum_insert ha]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro s hs
  have hs' : s ∈ ({X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4} : Set (MvPolynomial (Fin 5) k)) :=
    hS ▸ Finset.mem_coe.mpr hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
  rw [smul_eq_mul]
  rcases hs' with rfl | rfl | rfl | rfl <;>
    simp only [L03, coeff_single_mul_X_mul_X, add_zero]

private lemma L14_srIdeal {p : MvPolynomial (Fin 5) k} (hp : p ∈ srIdeal k) : L14 p = 0 := by
  classical
  let S : Finset (MvPolynomial (Fin 5) k) := {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4}
  have hS : (S : Set (MvPolynomial (Fin 5) k)) = {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4} := by
    simp [S]
  rw [srIdeal, ← hS, Submodule.mem_span_finset] at hp
  rcases hp with ⟨f, _, rfl⟩
  have hsum : ∀ (T : Finset (MvPolynomial (Fin 5) k)) (g : MvPolynomial (Fin 5) k → MvPolynomial (Fin 5) k),
      L14 (∑ s ∈ T, g s) = ∑ s ∈ T, L14 (g s) := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp [L14_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, L14_add, ih, Finset.sum_insert ha]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro s hs
  have hs' : s ∈ ({X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4} : Set (MvPolynomial (Fin 5) k)) :=
    hS ▸ Finset.mem_coe.mpr hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs'
  rw [smul_eq_mul]
  rcases hs' with rfl | rfl | rfl | rfl <;>
    simp only [L14, coeff_single_mul_X_mul_X, add_zero]

private lemma not_mem_ofList_of_ab (cs : List (Fin 3 → k)) {A B : k} (hAB : A ≠ 0 ∨ B ≠ 0) :
    Ideal.Quotient.mk (srIdeal k) (C A * X 0 + C B * X 1) ∉ Ideal.ofList (cs.map formImage) := by
  intro hmem
  have hlift : ∀ (L : List (Fin 3 → k)) (x : SR k),
      x ∈ Ideal.ofList (L.map formImage) →
      ∃ p : MvPolynomial (Fin 5) k, Ideal.Quotient.mk (srIdeal k) p = x ∧ L03 p = 0 ∧ L14 p = 0 := by
    intro L
    induction L with
    | nil =>
      intro x hx
      simp only [List.map_nil, Ideal.ofList_nil, Ideal.mem_bot] at hx
      exact ⟨0, by rw [hx, map_zero], L03_zero, L14_zero⟩
    | cons c cs ih =>
      intro x hx
      rw [List.map_cons, Ideal.ofList_cons, Submodule.mem_sup] at hx
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      rw [Ideal.mem_span_singleton] at hu
      rcases hu with ⟨y, rfl⟩
      rcases ih v hv with ⟨pv, hpv, h0v, h1v⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨q * formPoly c + pv, ?_, ?_, ?_⟩
      · rw [map_add, map_mul, hpv, formImage_eq_mk, mul_comm]
      · rw [L03_add, L03_mul_formPoly, h0v, add_zero]
      · rw [L14_add, L14_mul_formPoly, h1v, add_zero]
  rcases hlift cs _ hmem with ⟨p, hp, h0p, h1p⟩
  have hdiff : C A * X 0 + C B * X 1 - p ∈ srIdeal k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hp, sub_self]
  have hL03 : L03 (C A * X 0 + C B * X 1) = 0 := by
    have h1 := L03_srIdeal hdiff
    have h2 : C A * X 0 + C B * X 1 = (C A * X 0 + C B * X 1 - p) + p := by ring
    rw [h2, L03_add, h1, h0p, add_zero]
  have hL14 : L14 (C A * X 0 + C B * X 1) = 0 := by
    have h1 := L14_srIdeal hdiff
    have h2 : C A * X 0 + C B * X 1 = (C A * X 0 + C B * X 1 - p) + p := by ring
    rw [h2, L14_add, h1, h1p, add_zero]
  have hA : A = 0 := by
    simpa [L03, coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using hL03
  have hB : B = 0 := by
    simpa [L14, coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using hL14
  exact hAB.elim (fun h => h hA) (fun h => h hB)

private lemma mul_formImage_zero_c2 (A B A' B' : k) (c c' : Fin 3 → k)
    (hc : c 0 = A ∧ c 1 = B ∧ c 2 = 0) (hc' : c' 0 = A' ∧ c' 1 = B' ∧ c' 2 = 0) :
    Ideal.Quotient.mk (srIdeal k) (C A * X 0 + C B * X 1) * formImage c' =
    Ideal.Quotient.mk (srIdeal k) (C A' * X 0 + C B' * X 1) * formImage c := by
  rw [formImage_eq_mk, formImage_eq_mk, ← map_mul, ← map_mul, Ideal.Quotient.eq]
  have hdiff : (C A * X 0 + C B * X 1) * formPoly c' - (C A' * X 0 + C B' * X 1) * formPoly c =
      C (A' * B - A * B') * (X 0 * X 4) + C (A * B' - A' * B) * (X 1 * X 3) := by
    simp only [formPoly, hc.1, hc.2.1, hc.2.2, hc'.1, hc'.2.1, hc'.2.2, map_zero, zero_mul, add_zero,
      map_sub, map_mul]
    ring
  rw [hdiff]
  rcases srIdeal_mem_gens (k := k) with ⟨_, g04, g13, _⟩
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ g04) (Ideal.mul_mem_left _ _ g13)

-- Helper: IsSMulRegular on QuotSMulTop vs Ideal.span
private lemma isSMulRegular_quotSMulTop_iff (r s : SR k) :
    IsSMulRegular (QuotSMulTop r (SR k)) s ↔
      ∀ x : SR k, s * x ∈ Ideal.span {r} → x ∈ Ideal.span {r} := by
  have hspan : (r • (⊤ : Submodule (SR k) (SR k))) = Ideal.span {r} := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, smul_eq_mul,
      Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  constructor
  · intro hreg x hx
    have hmk : s • (Submodule.Quotient.mk x : QuotSMulTop r (SR k)) = s • (0 : QuotSMulTop r (SR k)) := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hspan]
      exact hx
    have heq := hreg hmk
    rw [Submodule.Quotient.mk_eq_zero, hspan] at heq
    exact heq
  · intro h a b hab
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hsub : s • (Submodule.Quotient.mk (x - y) : QuotSMulTop r (SR k)) = 0 := by
      dsimp only at hab
      rw [Submodule.Quotient.mk_sub, smul_sub, hab, sub_self]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hspan] at hsub
    have hmem : x - y ∈ Ideal.span {r} := h (x - y) hsub
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, hspan]
    exact hmem

-- Helper: IsSMulRegular on SR k ⧸ (Ideal.ofList rs • ⊤)
private lemma not_isSMulRegular_quot_of_zd (rs : List (SR k)) (s z : SR k)
    (hz : z ∉ Ideal.ofList rs) (hsz : s * z ∈ Ideal.ofList rs) :
    ¬ IsSMulRegular (SR k ⧸ (Ideal.ofList rs • ⊤ : Submodule (SR k) (SR k))) s := by
  intro hreg
  have hI : (Ideal.ofList rs • (⊤ : Submodule (SR k) (SR k))) = Ideal.ofList rs := by
    simp [smul_eq_mul, Ideal.mul_top]
  have hmk : s • (Submodule.Quotient.mk z : SR k ⧸ (Ideal.ofList rs • ⊤ : Submodule (SR k) (SR k))) =
      s • (0 : SR k ⧸ (Ideal.ofList rs • ⊤ : Submodule (SR k) (SR k))) := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hI]
    exact hsz
  have heq := hreg hmk
  rw [Submodule.Quotient.mk_eq_zero, hI] at heq
  exact hz heq

private lemma fin_three_sum (u p : Fin 3 → k) :
    (∑ j : Fin 3, u j * p j) = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp [Fin.sum_univ_three]

private lemma linearIndependent_fin2_comb {v : Fin 2 → Fin 3 → k} (hv : LinearIndependent k v)
    (a b : k) (h : a • v 0 + b • v 1 = 0) : a = 0 ∧ b = 0 := by
  have hsum : ∑ i : Fin 2, (![a, b] i) • v i = 0 := by
    simpa [Fin.sum_univ_two] using h
  have h0 := Fintype.linearIndependent_iff.mp hv ![a, b] hsum
  exact ⟨h0 0, h0 1⟩

private lemma linearIndependent_fin3_locus {v : Fin 3 → Fin 3 → k} (hv : LinearIndependent k v) :
    LocusInE3Line v := by
  have hcomb3 : ∀ a b c : k, a • v 0 + b • v 1 + c • v 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have hsum : ∑ i : Fin 3, (![a, b, c] i) • v i = 0 := by
      simpa [Fin.sum_univ_three] using h
    have h0 := Fintype.linearIndependent_iff.mp hv ![a, b, c] hsum
    exact ⟨h0 0, h0 1, h0 2⟩
  let D : k :=
    v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
    v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
    v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)
  have hD : D ≠ 0 := by
    intro hD0
    have h12 : v 0 1 * v 1 2 - v 0 2 * v 1 1 = 0 := by
      have h : (v 1 1 * v 2 2 - v 1 2 * v 2 1) • v 0 +
          (-(v 0 1 * v 2 2 - v 0 2 * v 2 1)) • v 1 +
          (v 0 1 * v 1 2 - v 0 2 * v 1 1) • v 2 = 0 := by
        ext j; fin_cases j
        · change (v 1 1 * v 2 2 - v 1 2 * v 2 1) * v 0 0 +
            -(v 0 1 * v 2 2 - v 0 2 * v 2 1) * v 1 0 +
            (v 0 1 * v 1 2 - v 0 2 * v 1 1) * v 2 0 = 0
          linear_combination hD0
        · change (v 1 1 * v 2 2 - v 1 2 * v 2 1) * v 0 1 +
            -(v 0 1 * v 2 2 - v 0 2 * v 2 1) * v 1 1 +
            (v 0 1 * v 1 2 - v 0 2 * v 1 1) * v 2 1 = 0
          ring
        · change (v 1 1 * v 2 2 - v 1 2 * v 2 1) * v 0 2 +
            -(v 0 1 * v 2 2 - v 0 2 * v 2 1) * v 1 2 +
            (v 0 1 * v 1 2 - v 0 2 * v 1 1) * v 2 2 = 0
          ring
      exact (hcomb3 _ _ _ h).2.2
    have h02 : v 0 2 * v 1 0 - v 0 0 * v 1 2 = 0 := by
      have h : (v 1 2 * v 2 0 - v 1 0 * v 2 2) • v 0 +
          (-(v 0 2 * v 2 0 - v 0 0 * v 2 2)) • v 1 +
          (v 0 2 * v 1 0 - v 0 0 * v 1 2) • v 2 = 0 := by
        ext j; fin_cases j
        · change (v 1 2 * v 2 0 - v 1 0 * v 2 2) * v 0 0 +
            -(v 0 2 * v 2 0 - v 0 0 * v 2 2) * v 1 0 +
            (v 0 2 * v 1 0 - v 0 0 * v 1 2) * v 2 0 = 0
          ring
        · change (v 1 2 * v 2 0 - v 1 0 * v 2 2) * v 0 1 +
            -(v 0 2 * v 2 0 - v 0 0 * v 2 2) * v 1 1 +
            (v 0 2 * v 1 0 - v 0 0 * v 1 2) * v 2 1 = 0
          linear_combination hD0
        · change (v 1 2 * v 2 0 - v 1 0 * v 2 2) * v 0 2 +
            -(v 0 2 * v 2 0 - v 0 0 * v 2 2) * v 1 2 +
            (v 0 2 * v 1 0 - v 0 0 * v 1 2) * v 2 2 = 0
          ring
      exact (hcomb3 _ _ _ h).2.2
    have h01 : v 0 0 * v 1 1 - v 0 1 * v 1 0 = 0 := by
      have h : (v 1 0 * v 2 1 - v 1 1 * v 2 0) • v 0 +
          (-(v 0 0 * v 2 1 - v 0 1 * v 2 0)) • v 1 +
          (v 0 0 * v 1 1 - v 0 1 * v 1 0) • v 2 = 0 := by
        ext j; fin_cases j
        · change (v 1 0 * v 2 1 - v 1 1 * v 2 0) * v 0 0 +
            -(v 0 0 * v 2 1 - v 0 1 * v 2 0) * v 1 0 +
            (v 0 0 * v 1 1 - v 0 1 * v 1 0) * v 2 0 = 0
          ring
        · change (v 1 0 * v 2 1 - v 1 1 * v 2 0) * v 0 1 +
            -(v 0 0 * v 2 1 - v 0 1 * v 2 0) * v 1 1 +
            (v 0 0 * v 1 1 - v 0 1 * v 1 0) * v 2 1 = 0
          ring
        · change (v 1 0 * v 2 1 - v 1 1 * v 2 0) * v 0 2 +
            -(v 0 0 * v 2 1 - v 0 1 * v 2 0) * v 1 2 +
            (v 0 0 * v 1 1 - v 0 1 * v 1 0) * v 2 2 = 0
          linear_combination hD0
      exact (hcomb3 _ _ _ h).2.2
    have h0_ne : v 0 ≠ 0 := hv.ne_zero 0
    have h0_coord : v 0 0 ≠ 0 ∨ v 0 1 ≠ 0 ∨ v 0 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply h0_ne
      ext j; fin_cases j <;> [exact h.1; exact h.2.1; exact h.2.2]
    rcases h0_coord with hc | hc | hc
    · have h : v 1 0 • v 0 + (-v 0 0) • v 1 + (0 : k) • v 2 = 0 := by
        ext j; fin_cases j
        · change v 1 0 * v 0 0 + -v 0 0 * v 1 0 + 0 * v 2 0 = 0; ring
        · change v 1 0 * v 0 1 + -v 0 0 * v 1 1 + 0 * v 2 1 = 0; linear_combination -h01
        · change v 1 0 * v 0 2 + -v 0 0 * v 1 2 + 0 * v 2 2 = 0; linear_combination h02
      exact hc (neg_eq_zero.mp (hcomb3 _ _ _ h).2.1)
    · have h : v 1 1 • v 0 + (-v 0 1) • v 1 + (0 : k) • v 2 = 0 := by
        ext j; fin_cases j
        · change v 1 1 * v 0 0 + -v 0 1 * v 1 0 + 0 * v 2 0 = 0; linear_combination h01
        · change v 1 1 * v 0 1 + -v 0 1 * v 1 1 + 0 * v 2 1 = 0; ring
        · change v 1 1 * v 0 2 + -v 0 1 * v 1 2 + 0 * v 2 2 = 0; linear_combination -h12
      exact hc (neg_eq_zero.mp (hcomb3 _ _ _ h).2.1)
    · have h : v 1 2 • v 0 + (-v 0 2) • v 1 + (0 : k) • v 2 = 0 := by
        ext j; fin_cases j
        · change v 1 2 * v 0 0 + -v 0 2 * v 1 0 + 0 * v 2 0 = 0; linear_combination -h02
        · change v 1 2 * v 0 1 + -v 0 2 * v 1 1 + 0 * v 2 1 = 0; linear_combination h12
        · change v 1 2 * v 0 2 + -v 0 2 * v 1 2 + 0 * v 2 2 = 0; ring
      exact hc (neg_eq_zero.mp (hcomb3 _ _ _ h).2.1)
  intro p hp
  have hp0 : v 0 0 * p 0 + v 0 1 * p 1 + v 0 2 * p 2 = 0 := by simpa [Fin.sum_univ_three] using hp 0
  have hp1 : v 1 0 * p 0 + v 1 1 * p 1 + v 1 2 * p 2 = 0 := by simpa [Fin.sum_univ_three] using hp 1
  have hp2 : v 2 0 * p 0 + v 2 1 * p 1 + v 2 2 * p 2 = 0 := by simpa [Fin.sum_univ_three] using hp 2
  have hDp0 : D * p 0 = 0 := by
    linear_combination (v 1 1 * v 2 2 - v 1 2 * v 2 1) * hp0 -
      (v 0 1 * v 2 2 - v 0 2 * v 2 1) * hp1 + (v 0 1 * v 1 2 - v 0 2 * v 1 1) * hp2
  have hDp1 : D * p 1 = 0 := by
    linear_combination (v 1 2 * v 2 0 - v 1 0 * v 2 2) * hp0 -
      (v 0 2 * v 2 0 - v 0 0 * v 2 2) * hp1 + (v 0 2 * v 1 0 - v 0 0 * v 1 2) * hp2
  exact ⟨(mul_eq_zero.mp hDp0).resolve_left hD, (mul_eq_zero.mp hDp1).resolve_left hD⟩

private lemma not_isRegular_fin2_zero_c2 {v : Fin 2 → Fin 3 → k} (hv : LinearIndependent k v)
    (hc0 : v 0 2 = 0) (hc1 : v 1 2 = 0) :
    ¬ RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) := by
  intro hreg
  have hwr := hreg.toIsWeaklyRegular
  rw [show (List.ofFn fun i : Fin 2 => formImage (v i)) = [formImage (v 0), formImage (v 1)] by
    simp [List.ofFn_succ]] at hwr
  have h1 := hwr.regular_mod_prev 1 (by simp)
  simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h1
  have hv0_ne : v 0 ≠ 0 := hv.ne_zero 0
  have hAB : v 0 0 ≠ 0 ∨ v 0 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0_ne
    ext j; fin_cases j <;> [exact h.1; exact h.2; exact hc0]
  let z : SR k := Ideal.Quotient.mk (srIdeal k) (C (v 0 0) * X 0 + C (v 0 1) * X 1)
  have hz_not : z ∉ Ideal.ofList [formImage (v 0)] := by
    have := not_mem_ofList_of_ab (k := k) [v 0] hAB
    simpa only [List.map_cons, List.map_nil] using this
  have hsz : formImage (v 1) * z ∈ Ideal.ofList [formImage (v 0)] := by
    rw [mul_comm, mul_formImage_zero_c2 (v 0 0) (v 0 1) (v 1 0) (v 1 1) (v 0) (v 1)
        ⟨rfl, rfl, hc0⟩ ⟨rfl, rfl, hc1⟩]
    rw [Ideal.ofList_singleton]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact not_isSMulRegular_quot_of_zd [formImage (v 0)] (formImage (v 1)) z hz_not hsz h1

private lemma not_isRegular_fin3 {v : Fin 3 → Fin 3 → k} (hv : LinearIndependent k v) :
    ¬ RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) := by
  intro hreg
  have hwr := hreg.toIsWeaklyRegular
  rw [show (List.ofFn fun i : Fin 3 => formImage (v i)) =
      [formImage (v 0), formImage (v 1), formImage (v 2)] by
    simp [List.ofFn_succ]] at hwr
  by_cases h01 : v 0 2 = 0 ∧ v 1 2 = 0
  · have h1 := hwr.regular_mod_prev 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h1
    have hv0_ne : v 0 ≠ 0 := hv.ne_zero 0
    have hAB : v 0 0 ≠ 0 ∨ v 0 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0_ne
      ext j; fin_cases j <;> [exact h.1; exact h.2; exact h01.1]
    let z : SR k := Ideal.Quotient.mk (srIdeal k) (C (v 0 0) * X 0 + C (v 0 1) * X 1)
    have hz_not : z ∉ Ideal.ofList [formImage (v 0)] := by
      have := not_mem_ofList_of_ab (k := k) [v 0] hAB
      simpa only [List.map_cons, List.map_nil] using this
    have hsz : formImage (v 1) * z ∈ Ideal.ofList [formImage (v 0)] := by
      rw [mul_comm, mul_formImage_zero_c2 (v 0 0) (v 0 1) (v 1 0) (v 1 1) (v 0) (v 1)
          ⟨rfl, rfl, h01.1⟩ ⟨rfl, rfl, h01.2⟩]
      rw [Ideal.ofList_singleton]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact not_isSMulRegular_quot_of_zd [formImage (v 0)] (formImage (v 1)) z hz_not hsz h1
  · have h2 := hwr.regular_mod_prev 2 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h2
    let u : Fin 3 → k := v 1 2 • v 0 - v 0 2 • v 1
    have hu2 : u 2 = 0 := by
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hsum : ∑ i : Fin 3, (![v 1 2, -v 0 2, 0] i) • v i = 0 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
        exact hu0
      have hcoeff := Fintype.linearIndependent_iff.mp hv ![v 1 2, -v 0 2, 0] hsum
      have hc1 : v 1 2 = 0 := hcoeff 0
      have hc0 : v 0 2 = 0 := neg_eq_zero.mp (hcoeff 1)
      exact h01 ⟨hc0, hc1⟩
    have hAB : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hu_ne
      ext j; fin_cases j <;> [exact h.1; exact h.2; exact hu2]
    let z : SR k := Ideal.Quotient.mk (srIdeal k) (C (u 0) * X 0 + C (u 1) * X 1)
    have hz_not : z ∉ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
      have := not_mem_ofList_of_ab (k := k) [v 0, v 1] hAB
      simpa only [List.map_cons, List.map_nil] using this
    have hu_mem : formImage u ∈ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
      rw [show u = v 1 2 • v 0 - v 0 2 • v 1 from rfl, formImage_sub, formImage_smul, formImage_smul]
      rw [Ideal.ofList_cons, Ideal.ofList_singleton]
      apply Ideal.sub_mem
      · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    have h_step : ∀ (j : Fin 3), (j = 0 ∨ j = 1) → v j 2 ≠ 0 →
        formImage (v 2) * z ∈ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
      intro j hj hvj
      let w : Fin 3 → k := v j 2 • v 2 - v 2 2 • v j
      have hw2 : w 2 = 0 := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hrel : Ideal.Quotient.mk (srIdeal k) (C (v j 2)) * (formImage (v 2) * z) =
          z * formImage w + Ideal.Quotient.mk (srIdeal k) (C (v 2 2)) * z * formImage (v j) := by
        have : formImage w = Ideal.Quotient.mk (srIdeal k) (C (v j 2)) * formImage (v 2) -
            Ideal.Quotient.mk (srIdeal k) (C (v 2 2)) * formImage (v j) := by
          rw [show w = v j 2 • v 2 - v 2 2 • v j from rfl, formImage_sub, formImage_smul, formImage_smul]
        rw [this]; ring
      have hzw : z * formImage w ∈ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
        rw [mul_formImage_zero_c2 (u 0) (u 1) (w 0) (w 1) u w ⟨rfl, rfl, hu2⟩ ⟨rfl, rfl, hw2⟩]
        exact Ideal.mul_mem_left _ _ hu_mem
      have hvj_mem : formImage (v j) ∈ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
        rw [Ideal.ofList_cons, Ideal.ofList_singleton]
        rcases hj with rfl | rfl
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      have hprod_mem : Ideal.Quotient.mk (srIdeal k) (C (v j 2)) * (formImage (v 2) * z) ∈
          Ideal.ofList [formImage (v 0), formImage (v 1)] := by
        rw [hrel]
        exact Ideal.add_mem _ hzw (Ideal.mul_mem_left _ _ hvj_mem)
      have hinv := Ideal.mul_mem_left _ (Ideal.Quotient.mk (srIdeal k) (C (v j 2)⁻¹)) hprod_mem
      have hcancel : Ideal.Quotient.mk (srIdeal k) (C (v j 2)⁻¹) *
          Ideal.Quotient.mk (srIdeal k) (C (v j 2)) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hvj, map_one, map_one]
      rw [← mul_assoc, hcancel, one_mul] at hinv
      exact hinv
    have hsz : formImage (v 2) * z ∈ Ideal.ofList [formImage (v 0), formImage (v 1)] := by
      by_cases h0 : v 0 2 = 0
      · have h1 : v 1 2 ≠ 0 := fun h1 => h01 ⟨h0, h1⟩
        exact h_step 1 (Or.inr rfl) h1
      · exact h_step 0 (Or.inl rfl) h0
    exact not_isSMulRegular_quot_of_zd [formImage (v 0), formImage (v 1)] (formImage (v 2)) z hz_not hsz h2

theorem w_main :
    ∀ (k : Type) [Field k] (m : ℕ) (v : Fin m → Fin 3 → k), LinearIndependent k v →
      (RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
        ¬ LocusInE3Line v) := by
  intro k _ m v hv
  have hm : m ≤ 3 := by
    have hcard := LinearIndependent.fintype_card_le_finrank hv
    simpa [Fintype.card_fin, Module.finrank_fin_fun] using hcard
  interval_cases m
  · -- m = 0
    have hnotL : ¬ LocusInE3Line v := by
      intro hL
      have := hL ![1, 0, 0] (fun i => Fin.elim0 i)
      exact one_ne_zero this.1
    have hreg : RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) := by
      rw [List.ofFn_zero, RingTheory.Sequence.isRegular_iff]
      refine ⟨⟨fun i hi => by simp at hi⟩, ?_⟩
      simpa using top_ne_ofList_smul_top (k := k) []
    exact ⟨fun _ => hnotL, fun _ => hreg⟩
  · -- m = 1
    have hnotL : ¬ LocusInE3Line v := by
      intro hL
      by_cases hab : v 0 0 = 0 ∧ v 0 1 = 0
      · have := hL ![1, 0, 0] (fun i => by
          fin_cases i; simp [Fin.sum_univ_three, hab.1, hab.2])
        exact one_ne_zero this.1
      · have hp : ∀ i : Fin 1, ∑ j : Fin 3, v i j * ![v 0 1, -v 0 0, 0] j = 0 := by
          intro i; fin_cases i; simp [Fin.sum_univ_three]; ring
        have := hL ![v 0 1, -v 0 0, 0] hp
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at this
        exact hab ⟨this.2, this.1⟩
    have hreg : RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) := by
      rw [show (List.ofFn fun i : Fin 1 => formImage (v i)) = [formImage (v 0)] by
        simp [List.ofFn_succ], RingTheory.Sequence.isRegular_iff]
      refine ⟨?_, ?_⟩
      · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
        refine ⟨isSMulRegular_formImage (hv.ne_zero 0), ⟨fun i hi => by simp at hi⟩⟩
      · simpa using top_ne_ofList_smul_top (k := k) [v 0]
    exact ⟨fun _ => hnotL, fun _ => hreg⟩
  · -- m = 2
    by_cases h01 : v 0 2 = 0 ∧ v 1 2 = 0
    · have hL : LocusInE3Line v := by
        intro p hp
        have hp0 : v 0 0 * p 0 + v 0 1 * p 1 = 0 := by
          have := hp 0; rw [fin_three_sum, h01.1, zero_mul, add_zero] at this; exact this
        have hp1 : v 1 0 * p 0 + v 1 1 * p 1 = 0 := by
          have := hp 1; rw [fin_three_sum, h01.2, zero_mul, add_zero] at this; exact this
        have hdet : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
          intro hd
          by_cases h00 : v 0 0 = 0
          · have h01' : v 0 1 ≠ 0 := by
              intro h; apply hv.ne_zero 0
              ext j; fin_cases j <;> [exact h00; exact h; exact h01.1]
            have h10 : v 1 0 = 0 := by
              rw [h00, zero_mul, zero_sub, neg_eq_zero] at hd
              exact (mul_eq_zero.mp hd).resolve_left h01'
            have hcomb : v 1 1 • v 0 + (-v 0 1) • v 1 = 0 := by
              ext j; fin_cases j
              · simp [h00, h10]
              · simp; ring
              · simp [h01.1, h01.2]
            exact h01' (neg_eq_zero.mp (linearIndependent_fin2_comb hv _ _ hcomb).2)
          · have hcomb : v 1 0 • v 0 + (-v 0 0) • v 1 = 0 := by
              ext j; fin_cases j
              · simp; ring
              · change v 1 0 * v 0 1 + (-v 0 0) * v 1 1 = 0
                linear_combination -hd
              · simp [h01.1, h01.2]
            exact h00 (neg_eq_zero.mp (linearIndependent_fin2_comb hv _ _ hcomb).2)
        have h1 : (v 0 0 * v 1 1 - v 0 1 * v 1 0) * p 0 = 0 := by
          linear_combination v 1 1 * hp0 - v 0 1 * hp1
        have h2 : (v 0 0 * v 1 1 - v 0 1 * v 1 0) * p 1 = 0 := by
          linear_combination v 0 0 * hp1 - v 1 0 * hp0
        exact ⟨(mul_eq_zero.mp h1).resolve_left hdet, (mul_eq_zero.mp h2).resolve_left hdet⟩
      exact ⟨fun hreg => absurd hreg (not_isRegular_fin2_zero_c2 hv h01.1 h01.2),
             fun hnot => absurd hL hnot⟩
    · have hnotL : ¬ LocusInE3Line v := by
        intro hL
        let p : Fin 3 → k := ![v 0 1 * v 1 2 - v 0 2 * v 1 1,
                               v 0 2 * v 1 0 - v 0 0 * v 1 2,
                               v 0 0 * v 1 1 - v 0 1 * v 1 0]
        have hp : ∀ i : Fin 2, ∑ j : Fin 3, v i j * p j = 0 := by
          intro i
          fin_cases i
          · change ∑ j : Fin 3, v 0 j * p j = 0
            simp only [fin_three_sum, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          · change ∑ j : Fin 3, v 1 j * p j = 0
            simp only [fin_three_sum, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
        have h0 := hL p hp
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        by_cases hc0 : v 0 2 = 0
        · have hc1 : v 1 2 ≠ 0 := fun h => h01 ⟨hc0, h⟩
          have hv00 : v 0 0 = 0 := by
            have h02 : v 0 2 * v 1 0 - v 0 0 * v 1 2 = 0 := h0.2
            rw [hc0, zero_mul, zero_sub, neg_eq_zero] at h02
            exact (mul_eq_zero.mp h02).resolve_right hc1
          have hv01 : v 0 1 = 0 := by
            have h01' : v 0 1 * v 1 2 - v 0 2 * v 1 1 = 0 := h0.1
            rw [hc0, zero_mul, sub_zero] at h01'
            exact (mul_eq_zero.mp h01').resolve_right hc1
          apply hv.ne_zero 0
          ext j; fin_cases j <;> [exact hv00; exact hv01; exact hc0]
        · have hcomb : v 1 2 • v 0 + (-v 0 2) • v 1 = 0 := by
            ext j; fin_cases j
            · change v 1 2 * v 0 0 + (-v 0 2) * v 1 0 = 0
              linear_combination -h0.2
            · change v 1 2 * v 0 1 + (-v 0 2) * v 1 1 = 0
              linear_combination h0.1
            · simp; ring
          exact hc0 (neg_eq_zero.mp (linearIndependent_fin2_comb hv _ _ hcomb).2)
      have hreg : RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) := by
        rw [show (List.ofFn fun i : Fin 2 => formImage (v i)) = [formImage (v 0), formImage (v 1)] by
          simp [List.ofFn_succ], RingTheory.Sequence.isRegular_iff]
        refine ⟨?_, ?_⟩
        · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨isSMulRegular_formImage (hv.ne_zero 0), ?_⟩
          rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨?_, ⟨fun i hi => by simp at hi⟩⟩
          rw [isSMulRegular_quotSMulTop_iff]
          by_cases hc0 : v 0 2 = 0
          · have hc1 : v 1 2 ≠ 0 := fun h => h01 ⟨hc0, h⟩
            exact reg_mod_of_c0_2_eq_zero hc0 hc1
          · exact reg_mod_of_c0_2_ne_zero hc0 (linearIndependent_fin2_comb hv)
        · simpa using top_ne_ofList_smul_top (k := k) [v 0, v 1]
      exact ⟨fun _ => hnotL, fun _ => hreg⟩
  · -- m = 3
    exact ⟨fun hreg => absurd hreg (not_isRegular_fin3 hv),
           fun hnot => absurd (linearIndependent_fin3_locus hv) hnot⟩

end Helpers

end OMA.S_mo_504129

theorem OMA.solution : type_of% @OMA.S_mo_504129.main := OMA.S_mo_504129.w_main
