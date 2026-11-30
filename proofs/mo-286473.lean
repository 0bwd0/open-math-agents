import OMAStatements.S_mo_286473
import Mathlib

open MvPolynomial OMA.S_mo_286473

theorem OMA.p286473_d1 {n : ℕ} (k : ℕ) (i : Fin n) :
    pderiv i (psum (Fin n) ℝ k) = (k : ℝ) • (X i ^ (k - 1) : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [psum, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, smul_eq_C_mul, map_natCast]
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem OMA.p286473_d2 {n : ℕ} (k : ℕ) (j : Fin n) :
    pderiv j (pderiv j (psum (Fin n) ℝ k)) =
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) • (X j ^ (k - 1 - 1) : MvPolynomial (Fin n) ℝ) := by
  rw [OMA.p286473_d1, Derivation.map_smul, pderiv_pow, pderiv_X_self, mul_one, mul_smul]
  congr 1
  rw [smul_eq_C_mul, map_natCast]

theorem OMA.p286473_E {n : ℕ} (k : ℕ) (hk : 2 ≤ k) :
    E (psum (Fin n) ℝ k) = ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) • ∑ j, (X j ^ (k - 1) : MvPolynomial (Fin n) ℝ) := by
  rw [E, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [OMA.p286473_d2, mul_smul_comm, ← pow_succ']
  congr 2
  omega

theorem OMA.p286473_li {n : ℕ} (m : ℕ) (hm : m ≠ 0) :
    LinearIndependent ℝ (fun i : Fin n => (X i ^ m : MvPolynomial (Fin n) ℝ)) := by
  have h := (basisMonomials (Fin n) ℝ).linearIndependent.comp (fun i : Fin n => Finsupp.single i m)
    (Finsupp.single_left_injective hm)
  have heq : (fun i : Fin n => (X i ^ m : MvPolynomial (Fin n) ℝ)) =
      ⇑(basisMonomials (Fin n) ℝ) ∘ fun i : Fin n => Finsupp.single i m := by
    funext i
    simp [coe_basisMonomials, X_pow_eq_monomial]
  rw [heq]
  exact h

theorem OMA.p286473_span {n : ℕ} (k : ℕ) (hk : 2 ≤ k) :
    Submodule.span ℝ (A (psum (Fin n) ℝ k)) =
      Submodule.span ℝ (Set.range fun i : Fin n => (X i ^ (k - 1) : MvPolynomial (Fin n) ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro p (⟨i, rfl⟩ | hp)
    · dsimp only
      rw [OMA.p286473_d1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff] at hp
      rw [hp, OMA.p286473_E k hk]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      exact Submodule.subset_span ⟨j, rfl⟩
  · rw [Submodule.span_le]
    rintro p ⟨i, rfl⟩
    have e : (X i ^ (k - 1) : MvPolynomial (Fin n) ℝ) =
        (k : ℝ)⁻¹ • pderiv i (psum (Fin n) ℝ k) := by
      rw [OMA.p286473_d1, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    dsimp only
    rw [e]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Or.inl ⟨i, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  intro n _ k hk
  refine ⟨?_, psum_isSymmetric _ _ _, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i k
  · rw [OMA.p286473_span k hk, finrank_span_eq_card (OMA.p286473_li (k - 1) (by omega)),
      Fintype.card_fin]
