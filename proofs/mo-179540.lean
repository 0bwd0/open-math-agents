import OMAStatements.S_mo_179540

open Matrix Polynomial

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_179540.main := by
  classical
  intro n p hp
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨A, hA⟩
    have horder := orderOf_eq_prime_iff.mp hA
    let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix
    have hφ : Function.Injective φ := by
      intro U V hUV
      ext i j
      have h := congrFun (congrFun hUV i) j
      change ((U i j : ℤ) : ℚ) = ((V i j : ℤ) : ℚ) at h
      exact_mod_cast h
    let T := φ (A : Matrix (Fin n) (Fin n) ℤ)
    have hpT : T ^ p = 1 := by
      change φ (A : Matrix (Fin n) (Fin n) ℤ) ^ p = 1
      rw [← map_pow, ← Units.val_pow_eq_pow_val, horder.1, Units.val_one, map_one]
    have hT : T ≠ 1 := by
      intro h
      apply horder.2
      apply Units.ext
      apply hφ
      simpa [T] using h
    have hdvd : minpoly ℚ T ∣ cyclotomic p ℚ * (X - 1) := by
      rw [cyclotomic_prime_mul_X_sub_one]
      exact minpoly.dvd ℚ T (by simp [hpT])
    have hc : cyclotomic p ℚ ∣ minpoly ℚ T := by
      by_contra hn
      have hcop := ((cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd).mpr hn
      have he := hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨q, hq⟩ := he
      have hz := congrArg (aeval T : ℚ[X] →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) hq
      simp [minpoly.aeval] at hz
      exact hT (sub_eq_zero.mp hz)
    have hdeg := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly T)
      (Matrix.charpoly_monic T).ne_zero
    have hl := natDegree_le_of_dvd hc (minpoly.ne_zero T.isIntegral)
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at hl
    exact hl.trans hdeg
  · intro hn
    let P := cyclotomic p ℤ
    let B := AdjoinRoot P
    let r : B := AdjoinRoot.root P
    have hrP : aeval r P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hrp : r ^ p = 1 := by
      apply sub_eq_zero.mp
      have he := congrArg (aeval r : ℤ[X] →ₐ[ℤ] B) (cyclotomic_prime_mul_X_sub_one ℤ p)
      change aeval r (P * (X - 1)) = aeval r (X ^ p - 1) at he
      simpa [hrP] using he.symm
    have hr1 : r ≠ 1 := by
      intro hr
      rw [hr] at hrP
      have h : aeval (1 : B) P = algebraMap ℤ B (P.eval 1) := by
        simpa only [map_one] using aeval_algebraMap_apply_eq_algebraMap_eval (A := B) (1 : ℤ) P
      have hz : algebraMap ℤ B (p : ℤ) = 0 := by
        rwa [h, show P.eval 1 = (p : ℤ) from eval_one_cyclotomic_prime] at hrP
      have hi := AdjoinRoot.of.injective_of_degree_ne_zero (f := P)
        (degree_cyclotomic_pos p ℤ hp.pos).ne'
      have hz' : AdjoinRoot.of P (p : ℤ) = AdjoinRoot.of P 0 := by
        simpa only [map_zero, ← AdjoinRoot.algebraMap_eq] using hz
      exact hp.ne_zero (by exact_mod_cast hi hz')
    have hdeg : P.natDegree = p - 1 := (natDegree_cyclotomic p ℤ).trans (Nat.totient_prime hp)
    let b : Module.Basis (Fin (p - 1)) ℤ B :=
      (AdjoinRoot.powerBasis' (cyclotomic.monic p ℤ)).basis.reindex (finCongr hdeg)
    let φ : B →ₐ[ℤ] Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
      (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℤ B)
    let T := φ r
    have hpT : T ^ p = 1 := by change φ r ^ p = 1; rw [← map_pow, hrp, map_one]
    have hT : T ≠ 1 := by
      intro he
      apply hr1
      have h : φ r = φ 1 := by simpa [T] using he
      exact Algebra.lmul_injective (R := ℤ) ((LinearMap.toMatrixAlgEquiv b).injective h)
    let m := n - (p - 1)
    let e : Fin (p - 1) ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let D : Matrix (Fin (p - 1) ⊕ Fin m) (Fin (p - 1) ⊕ Fin m) ℤ := fromBlocks T 0 0 1
    have hD : D ^ p = 1 := by
      dsimp only [D]
      rw [fromBlocks_diagonal_pow, hpT, one_pow, fromBlocks_one]
    have hD1 : D ≠ 1 := by
      intro he
      apply hT
      simpa only [D, toBlocks_fromBlocks₁₁, ← fromBlocks_one] using
        congrArg (fun M : Matrix (Fin (p - 1) ⊕ Fin m) (Fin (p - 1) ⊕ Fin m) ℤ => M.toBlocks₁₁) he
    let V := (reindexAlgEquiv ℤ ℤ e) D
    have hVp : V ^ p = 1 := by
      dsimp only [V]
      rw [← map_pow, hD, map_one]
    have hV1 : V ≠ 1 := by
      intro he
      apply hD1
      apply (reindexAlgEquiv ℤ ℤ e).injective
      simpa [V] using he
    let A : GL (Fin n) ℤ := Units.ofPowEqOne V p hVp hp.ne_zero
    refine ⟨A, orderOf_eq_prime (Units.pow_ofPowEqOne hVp hp.ne_zero) ?_⟩
    intro he
    exact hV1 (congrArg Units.val he)
