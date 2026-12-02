import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

private lemma mult_comp (p : ℂ[X]) (a : ℂ) :
    (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  classical
  rw [← count_roots, ← count_roots, roots_comp_neg_X]
  conv_lhs => rw [show a = -(-a) by ring]
  exact Multiset.count_map_eq_count' _ _ neg_injective _

private lemma ne_comp {p : ℂ[X]} (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  rwa [Ne, comp_neg_X_eq_zero_iff]

private lemma prod_form (A : ℂ[X]) :
    C A.leadingCoeff * (A.roots.map fun a => X - C a).prod = A :=
  C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  classical
  intro p q hp hq
  have hA : p.comp (-X) * q ≠ 0 := mul_ne_zero (ne_comp hp) hq
  have hB : p * q.comp (-X) ≠ 0 := mul_ne_zero hp (ne_comp hq)
  constructor
  · intro h
    have hroots : (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
      rw [roots_mul hA, roots_mul hB]
      ext a
      rw [Multiset.count_add, Multiset.count_add, count_roots, count_roots, count_roots,
        count_roots, mult_comp, mult_comp]
      have := h a
      omega
    have hlead : (p.comp (-X) * q).leadingCoeff =
        (-1) ^ (p.natDegree + q.natDegree) * (p * q.comp (-X)).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, comp_neg_X_leadingCoeff_eq,
        comp_neg_X_leadingCoeff_eq]
      have : ((-1 : ℂ) ^ q.natDegree) * (-1) ^ q.natDegree = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1) ^ p.natDegree * p.leadingCoeff * q.leadingCoeff
          = (-1) ^ p.natDegree * p.leadingCoeff * q.leadingCoeff *
              ((-1 : ℂ) ^ q.natDegree * (-1) ^ q.natDegree) := by rw [this, mul_one]
        _ = _ := by ring
    have key : p.comp (-X) * q = C ((-1) ^ (p.natDegree + q.natDegree)) * (p * q.comp (-X)) := by
      rw [← prod_form (p.comp (-X) * q), hlead, hroots]
      conv_rhs => rw [← prod_form (p * q.comp (-X))]
      rw [C_mul]; ring
    rcases neg_one_pow_eq_or ℂ (p.natDegree + q.natDegree) with e | e
    · left; rw [key, e]; simp
    · right; rw [key, e]; simp
  · intro h
    intro a
    have e : (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a := by
      rcases h with h | h
      · rw [h]
      · rw [h, ← count_roots, ← count_roots, roots_neg]
    rw [rootMultiplicity_mul hA, rootMultiplicity_mul hB, mult_comp, mult_comp] at e
    omega
