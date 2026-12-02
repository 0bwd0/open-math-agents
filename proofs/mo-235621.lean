import OMAStatements.S_mo_235621

/-!
# Proof of `mo-235621`: When is the torsion submodule of `V_T` a direct factor?

1. **Counterexample in characteristic `0`**: Let `F = ℚ`, `V = ∀ n : ℕ, Fin (n + 1) → ℚ`, and
   `T : V →ₗ[ℚ] V` be the coordinatewise right shift `(T w) n j = w n (j - 1)` (and `0` at `j = 0`).
   Then `T^(n+1)` kills the `n`-th block. The vector `v n j = [j = n / 2]` is non-torsion
   (for any nonzero `p` of degree `r`, `(p(T) v) (2r) (2r) = p.coeff r ≠ 0`), yet for every `k`
   the vector `v - T^k u_k` (with `u_k n j = [2k ≤ n ∧ j = n/2 - k]`) is supported on `n < 2k`
   and hence killed by `X^(2k)`. If `V_T = V_T^tors ⊕ C`, writing `v = t + c` forces `c` to be
   divisible by `X^(n+1)` in `C` for every `n`, so `c n = 0` for all `n`, giving `c = 0` and
   `v ∈ V_T^tors`, a contradiction.
2. **Free quotient splits**: If `V_T ⧸ V_T^tors` is a free `F[X]`-module, it is projective, so
   the quotient map `V_T →ₗ[F[X]] V_T ⧸ V_T^tors` admits an `F[X]`-linear section `s`, and
   `LinearMap.range s` is a direct complement to `V_T^tors`.
-/

namespace MO235621

open Polynomial

private abbrev V : Type := ∀ n : ℕ, Fin (n + 1) → ℚ

private def shiftT : V →ₗ[ℚ] V where
  toFun w n j := if hj : 0 < j.val then w n ⟨j.val - 1, by omega⟩ else 0
  map_add' w₁ w₂ := by
    ext n j
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c w := by
    ext n j
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private lemma shiftT_pow : ∀ (k : ℕ) (w : V) (n : ℕ) (j : Fin (n + 1)),
    ((shiftT ^ k) w) n j = if hk : k ≤ j.val then w n ⟨j.val - k, by omega⟩ else 0
  | 0, w, n, j => by
    simp [Module.End.one_apply]
  | k + 1, w, n, j => by
    rw [pow_succ, Module.End.mul_apply, shiftT_pow k (shiftT w) n j]
    by_cases hk : k ≤ j.val
    · rw [dif_pos hk]
      change (if hj : 0 < j.val - k then w n ⟨j.val - k - 1, by omega⟩ else 0) = _
      by_cases hk1 : k + 1 ≤ j.val
      · rw [dif_pos (by omega), dif_pos hk1]
        congr 1
      · rw [dif_neg (by omega), dif_neg hk1]
    · rw [dif_neg hk, dif_neg (by omega)]

private lemma aeval_shiftT_apply (p : ℚ[X]) (w : V) (n : ℕ) (j : Fin (n + 1)) :
    ((Polynomial.aeval shiftT p) w) n j =
      ∑ d ∈ Finset.range (p.natDegree + 1), p.coeff d * ((shiftT ^ d) w) n j := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Module.End.mul_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

private def v0 : V := fun n j => if j.val = n / 2 then 1 else 0

private def uVec (k : ℕ) : V :=
  fun n j => if 2 * k ≤ n ∧ j.val = n / 2 - k then 1 else 0

private lemma v0_not_torsion :
    Module.AEval.of ℚ V shiftT v0 ∉ Submodule.torsion ℚ[X] (Module.AEval' shiftT) := by
  intro hmem
  rw [Submodule.mem_torsion_iff] at hmem
  rcases hmem with ⟨⟨p, hp⟩, hzero⟩
  have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp
  have haev : (Polynomial.aeval shiftT p) v0 = 0 := by
    have h := congrArg (Module.AEval.of ℚ V shiftT).symm hzero
    simpa [Module.AEval.of_symm_smul] using h
  set r := p.natDegree
  have heval0 : ((Polynomial.aeval shiftT p) v0) (2 * r) ⟨2 * r, by omega⟩ = 0 := by
    rw [haev]; rfl
  rw [aeval_shiftT_apply] at heval0
  have hsum : (∑ d ∈ Finset.range (r + 1),
      p.coeff d * ((shiftT ^ d) v0) (2 * r) ⟨2 * r, by omega⟩) = p.coeff r := by
    rw [Finset.sum_eq_single r]
    · rw [shiftT_pow, dif_pos (show r ≤ (⟨2 * r, by omega⟩ : Fin (2 * r + 1)).val by dsimp; omega)]
      simp only [v0]
      rw [if_pos (by omega), mul_one]
    · intro d hd hdr
      have hdl : d < r + 1 := Finset.mem_range.mp hd
      rw [shiftT_pow, dif_pos (show d ≤ (⟨2 * r, by omega⟩ : Fin (2 * r + 1)).val by dsimp; omega)]
      simp only [v0]
      rw [if_neg (by omega), mul_zero]
    · intro hr
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr
  rw [hsum] at heval0
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) heval0

private lemma sub_X_pow_mem_torsion (k : ℕ) :
    Module.AEval.of ℚ V shiftT v0 - (X ^ k : ℚ[X]) • Module.AEval.of ℚ V shiftT (uVec k) ∈
      Submodule.torsion ℚ[X] (Module.AEval' shiftT) := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨(X ^ (2 * k) : ℚ[X]), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)⟩, ?_⟩
  apply (Module.AEval.of ℚ V shiftT).symm.injective
  simp only [Submonoid.mk_smul, map_zero, Module.AEval.of_symm_smul, map_sub,
    Polynomial.aeval_X_pow, LinearEquiv.symm_apply_apply]
  change (shiftT ^ (2 * k)) (v0 - (shiftT ^ k) (uVec k)) = 0
  ext n j
  rw [shiftT_pow]
  by_cases h2k : 2 * k ≤ j.val
  · rw [dif_pos h2k]
    have h2kn : 2 * k ≤ n := by omega
    simp only [Pi.sub_apply, v0, shiftT_pow]
    change (if j.val - 2 * k = n / 2 then (1 : ℚ) else 0) -
        (if hk : k ≤ j.val - 2 * k then uVec k n ⟨j.val - 2 * k - k, by omega⟩ else 0) = 0
    have heq : (if hk : k ≤ j.val - 2 * k then uVec k n ⟨j.val - 2 * k - k, by omega⟩ else 0) =
        (if j.val - 2 * k = n / 2 then (1 : ℚ) else 0) := by
      by_cases hj : j.val - 2 * k = n / 2
      · rw [if_pos hj, dif_pos (by omega)]
        simp only [uVec]
        rw [if_pos (by omega)]
      · rw [if_neg hj]
        by_cases hk : k ≤ j.val - 2 * k
        · rw [dif_pos hk]
          simp only [uVec]
          rw [if_neg (by omega)]
        · rw [dif_neg hk]
    rw [heq, sub_self]
  · rw [dif_neg h2k]
    rfl

private lemma not_torsionIsDirectFactor_shiftT :
    ¬ OMA.S_mo_235621.TorsionIsDirectFactor shiftT := by
  rintro ⟨C, hcompl⟩
  set x0 : Module.AEval' shiftT := Module.AEval.of ℚ V shiftT v0
  have htop : x0 ∈ Submodule.torsion ℚ[X] (Module.AEval' shiftT) ⊔ C := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨t, ht, c, hc, htc⟩ := Submodule.mem_sup.mp htop
  have hc_zero : c = 0 := by
    apply (Module.AEval.of ℚ V shiftT).symm.injective
    rw [map_zero]
    funext n j
    let k : ℕ := n + 1
    let yk : Module.AEval' shiftT := Module.AEval.of ℚ V shiftT (uVec k)
    have hytop : yk ∈ Submodule.torsion ℚ[X] (Module.AEval' shiftT) ⊔ C := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨t', ht', c', hc', htc'⟩ := Submodule.mem_sup.mp hytop
    have hdiff_C : c - (X ^ k : ℚ[X]) • c' ∈ C :=
      C.sub_mem hc (C.smul_mem _ hc')
    have hdiff_eq : c - (X ^ k : ℚ[X]) • c' =
        (x0 - (X ^ k : ℚ[X]) • yk) - t + (X ^ k : ℚ[X]) • t' := by
      rw [← htc, ← htc', smul_add]
      abel
    have hdiff_T : c - (X ^ k : ℚ[X]) • c' ∈ Submodule.torsion ℚ[X] (Module.AEval' shiftT) := by
      rw [hdiff_eq]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (sub_X_pow_mem_torsion k) ht)
        (Submodule.smul_mem _ _ ht')
    have hbot : c - (X ^ k : ℚ[X]) • c' = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hdiff_T hdiff_C
    have hceq : c = (X ^ k : ℚ[X]) • c' := sub_eq_zero.mp hbot
    rw [hceq, Module.AEval.of_symm_smul, Polynomial.aeval_X_pow]
    change ((shiftT ^ k) ((Module.AEval.of ℚ V shiftT).symm c')) n j = 0
    rw [shiftT_pow, dif_neg (by omega)]
  have hx0_mem : x0 ∈ Submodule.torsion ℚ[X] (Module.AEval' shiftT) := by
    rw [← htc, hc_zero, add_zero]
    exact ht
  exact v0_not_torsion hx0_mem

private lemma torsionIsDirectFactor_of_free_quotient
    (F V : Type) [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V)
    (hfree : Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T))) :
    OMA.S_mo_235621.TorsionIsDirectFactor T := by
  let M := Module.AEval' T
  let N : Submodule F[X] M := Submodule.torsion F[X] M
  have : Module.Free F[X] (M ⧸ N) := hfree
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id (Submodule.mkQ_surjective N)
  refine ⟨LinearMap.range s, isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    intro x hxN hxC
    obtain ⟨y, rfl⟩ := hxC
    have hy0 : y = 0 := by
      have h1 : N.mkQ (s y) = y := LinearMap.congr_fun hs y
      have h2 : N.mkQ (s y) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hxN
      rw [← h1, h2]
    rw [hy0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr ⟨x - s (N.mkQ x), ?_, s (N.mkQ x), ⟨N.mkQ x, rfl⟩, sub_add_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero N]
    change N.mkQ (x - s (N.mkQ x)) = 0
    rw [map_sub, show N.mkQ (s (N.mkQ x)) = N.mkQ x from LinearMap.congr_fun hs (N.mkQ x), sub_self]

end MO235621

theorem OMA.solution : type_of% @OMA.S_mo_235621.main :=
  ⟨⟨ℚ, MO235621.V, inferInstance, inferInstance, inferInstance, inferInstance, MO235621.shiftT,
      MO235621.not_torsionIsDirectFactor_shiftT⟩,
   MO235621.torsionIsDirectFactor_of_free_quotient⟩
