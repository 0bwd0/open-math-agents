import OMAStatements.S_mo_459972

namespace Counterexample_mo_459972

private abbrev Idx (k : ℕ) := { x : Fin k × Fin k // x.1.1 + x.2.1 < k }

private instance (k : ℕ) : Fintype (Idx k) :=
  inferInstanceAs (Fintype { x : Fin k × Fin k // x.1.1 + x.2.1 < k })

private instance (k : ℕ) : DecidableEq (Idx k) :=
  inferInstanceAs (DecidableEq { x : Fin k × Fin k // x.1.1 + x.2.1 < k })

private def mkIdx {k : ℕ} (b t : ℕ) (h : b + t < k) : Idx k :=
  ⟨(⟨b, by omega⟩, ⟨t, by omega⟩), h⟩

private lemma idx_ext {k : ℕ} {i j : Idx k}
    (hb : i.1.1.1 = j.1.1.1) (ht : i.1.2.1 = j.1.2.1) : i = j := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> assumption

private def Xmat {A : Type} [CommRing A] (k : ℕ) : Matrix (Idx k) (Idx k) A :=
  Matrix.of fun i j => if i.1.1.1 = j.1.1.1 ∧ i.1.2.1 + 1 = j.1.2.1 then 1 else 0

private def Umat {A : Type} [CommRing A] (k : ℕ) : Matrix (Idx k) (Idx k) A :=
  Matrix.of fun i j => if i.1.1.1 = j.1.1.1 + 1 ∧ i.1.2.1 + 1 = j.1.2.1 then 1 else 0

private def Lmat {A : Type} [CommRing A] (k : ℕ) : Matrix (Idx k) (Idx k) A :=
  Matrix.of fun i j => if i.1.1.1 + 1 = j.1.1.1 ∧ i.1.2.1 = j.1.2.1 then 1 else 0

private def Ymat {A : Type} [CommRing A] (p : A) (k : ℕ) : Matrix (Idx k) (Idx k) A :=
  p • (1 : Matrix (Idx k) (Idx k) A) + p • Umat k - Lmat k

private lemma commute_X_U {A : Type} [CommRing A] (k : ℕ) :
    Commute (Xmat (A := A) k) (Umat (A := A) k) := by
  ext i j
  simp only [Matrix.mul_apply, Xmat, Umat, Matrix.of_apply]
  have hi := i.2
  have hj := j.2
  by_cases hP : i.1.1.1 = j.1.1.1 + 1 ∧ i.1.2.1 + 2 = j.1.2.1
  · rcases hP with ⟨hPb, hPt⟩
    have hm1 : i.1.1.1 + (i.1.2.1 + 1) < k := by omega
    have hm2 : (i.1.1.1 - 1) + (i.1.2.1 + 1) < k := by omega
    rw [Finset.sum_eq_single (mkIdx i.1.1.1 (i.1.2.1 + 1) hm1),
        Finset.sum_eq_single (mkIdx (i.1.1.1 - 1) (i.1.2.1 + 1) hm2)]
    · have c1 : i.1.1.1 = i.1.1.1 - 1 + 1 := by omega
      have c2 : i.1.1.1 = j.1.1.1 + 1 ∧ i.1.2.1 + 1 + 1 = j.1.2.1 := ⟨hPb, by omega⟩
      have c4 : i.1.1.1 - 1 = j.1.1.1 ∧ i.1.2.1 + 1 + 1 = j.1.2.1 := ⟨by omega, by omega⟩
      simp only [mkIdx, eq_true c1, eq_true c2, eq_true c4, true_and, and_self, ↓reduceIte]
    · intro m _ hm
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hm; apply idx_ext <;> dsimp [mkIdx] <;> omega
      all_goals rfl
    · simp
    · intro m _ hm
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hm; apply idx_ext <;> dsimp [mkIdx] <;> omega
      all_goals rfl
    · simp
  · have h1 : (∑ m : Idx k, (if i.1.1.1 = m.1.1.1 ∧ i.1.2.1 + 1 = m.1.2.1 then (1 : A) else 0) *
        (if m.1.1.1 = j.1.1.1 + 1 ∧ m.1.2.1 + 1 = j.1.2.1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hP; constructor <;> omega
      all_goals rfl
    have h2 : (∑ m : Idx k, (if i.1.1.1 = m.1.1.1 + 1 ∧ i.1.2.1 + 1 = m.1.2.1 then (1 : A) else 0) *
        (if m.1.1.1 = j.1.1.1 ∧ m.1.2.1 + 1 = j.1.2.1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hP; constructor <;> omega
      all_goals rfl
    rw [h1, h2]

private lemma commute_X_L {A : Type} [CommRing A] (k : ℕ) :
    Commute (Xmat (A := A) k) (Lmat (A := A) k) := by
  ext i j
  simp only [Matrix.mul_apply, Xmat, Lmat, Matrix.of_apply]
  have hi := i.2
  have hj := j.2
  by_cases hP : i.1.1.1 + 1 = j.1.1.1 ∧ i.1.2.1 + 1 = j.1.2.1
  · have hm1 : i.1.1.1 + (i.1.2.1 + 1) < k := by omega
    have hm2 : (i.1.1.1 + 1) + i.1.2.1 < k := by omega
    rw [Finset.sum_eq_single (mkIdx i.1.1.1 (i.1.2.1 + 1) hm1),
        Finset.sum_eq_single (mkIdx (i.1.1.1 + 1) i.1.2.1 hm2)]
    · simp only [mkIdx]
      split_ifs <;> rfl
    · intro m _ hm
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hm; apply idx_ext <;> dsimp [mkIdx] <;> omega
      all_goals rfl
    · simp
    · intro m _ hm
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hm; apply idx_ext <;> dsimp [mkIdx] <;> omega
      all_goals rfl
    · simp
  · have h1 : (∑ m : Idx k, (if i.1.1.1 = m.1.1.1 ∧ i.1.2.1 + 1 = m.1.2.1 then (1 : A) else 0) *
        (if m.1.1.1 + 1 = j.1.1.1 ∧ m.1.2.1 = j.1.2.1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hP; constructor <;> omega
      all_goals rfl
    have h2 : (∑ m : Idx k, (if i.1.1.1 + 1 = m.1.1.1 ∧ i.1.2.1 = m.1.2.1 then (1 : A) else 0) *
        (if m.1.1.1 = j.1.1.1 ∧ m.1.2.1 + 1 = j.1.2.1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs
      · exfalso; apply hP; constructor <;> omega
      all_goals rfl
    rw [h1, h2]

private lemma commute_X_Y {A : Type} [CommRing A] (p : A) (k : ℕ) :
    Commute (Xmat (A := A) k) (Ymat p k) := by
  dsimp [Ymat]
  exact (((Commute.one_right _).smul_right p).add_right
    ((commute_X_U k).smul_right p)).sub_right (commute_X_L k)

private lemma Xmat_mulVec_single {A : Type} [CommRing A] (k : ℕ) (j i : Idx k) :
    (Xmat (A := A) k).mulVec (Pi.single j 1) i =
      if i.1.1.1 = j.1.1.1 ∧ i.1.2.1 + 1 = j.1.2.1 then 1 else 0 := by
  simp [Matrix.mulVec_single, Xmat]

private lemma Xmat_mulVec_single_succ {A : Type} [CommRing A] (k b t : ℕ) (h : b + (t + 1) < k) :
    (Xmat (A := A) k).mulVec (Pi.single (mkIdx b (t + 1) h) 1) =
      Pi.single (mkIdx b t (by omega)) 1 := by
  ext i
  rw [Xmat_mulVec_single]
  by_cases hi : i = mkIdx b t (by omega)
  · rw [hi, Pi.single_eq_same]; simp [mkIdx]
  · rw [Pi.single_eq_of_ne hi, if_neg]
    intro ⟨h1, h2⟩; apply hi; apply idx_ext <;> dsimp [mkIdx] at h1 h2 ⊢ <;> omega

private lemma Umat_mulVec_single_zero {A : Type} [CommRing A] (k b : ℕ) (h : b + 0 < k) :
    (Umat (A := A) k).mulVec (Pi.single (mkIdx b 0 h) 1) = 0 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Umat,
    Matrix.of_apply, Pi.zero_apply]
  rw [if_neg]
  intro ⟨_, h2⟩; dsimp [mkIdx] at h2; omega

private lemma Umat_mulVec_single_succ {A : Type} [CommRing A] (k b t : ℕ) (h : b + (t + 1) < k) :
    (Umat (A := A) k).mulVec (Pi.single (mkIdx b (t + 1) h) 1) =
      Pi.single (mkIdx (b + 1) t (by omega)) 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Umat,
    Matrix.of_apply]
  by_cases hi : i = mkIdx (b + 1) t (by omega)
  · rw [hi, Pi.single_eq_same]; simp [mkIdx]
  · rw [Pi.single_eq_of_ne hi, if_neg]
    intro ⟨h1, h2⟩; apply hi; apply idx_ext <;> dsimp [mkIdx] at h1 h2 ⊢ <;> omega

private lemma Lmat_mulVec_single_zero {A : Type} [CommRing A] (k t : ℕ) (h : 0 + t < k) :
    (Lmat (A := A) k).mulVec (Pi.single (mkIdx 0 t h) 1) = 0 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Lmat,
    Matrix.of_apply, Pi.zero_apply]
  rw [if_neg]
  intro ⟨h1, _⟩; dsimp [mkIdx] at h1; omega

private lemma Lmat_mulVec_single_succ {A : Type} [CommRing A] (k b t : ℕ) (h : (b + 1) + t < k) :
    (Lmat (A := A) k).mulVec (Pi.single (mkIdx (b + 1) t h) 1) =
      Pi.single (mkIdx b t (by omega)) 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Lmat,
    Matrix.of_apply]
  by_cases hi : i = mkIdx b t (by omega)
  · rw [hi, Pi.single_eq_same]; simp [mkIdx]
  · rw [Pi.single_eq_of_ne hi, if_neg]
    intro ⟨h1, h2⟩; apply hi; apply idx_ext <;> dsimp [mkIdx] at h1 h2 ⊢ <;> omega

private lemma Ymat_mulVec_eq {A : Type} [CommRing A] (p : A) (k : ℕ) (v : Idx k → A) :
    (Ymat p k).mulVec v = p • v + p • (Umat k).mulVec v - (Lmat k).mulVec v := by
  dsimp [Ymat]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

private lemma single_step {A : Type} [CommRing A] (p : A) (k : ℕ) (b t : ℕ) (h : b + t < k) :
    ∃ a bv : Idx k → A,
      p • Pi.single (mkIdx b t h) (1 : A) = (Xmat k).mulVec a + (Ymat p k).mulVec bv := by
  induction t generalizing b with
  | zero =>
    cases b with
    | zero =>
      refine ⟨0, Pi.single (mkIdx 0 0 h) 1, ?_⟩
      rw [Matrix.mulVec_zero, zero_add, Ymat_mulVec_eq, Umat_mulVec_single_zero,
        Lmat_mulVec_single_zero, smul_zero, add_zero, sub_zero]
    | succ b =>
      refine ⟨Pi.single (mkIdx b 1 (by omega)) 1, Pi.single (mkIdx (b + 1) 0 h) 1, ?_⟩
      rw [Xmat_mulVec_single_succ, Ymat_mulVec_eq, Umat_mulVec_single_zero,
        Lmat_mulVec_single_succ, smul_zero]
      abel
  | succ t ih =>
    obtain ⟨a', bv', hrec⟩ := ih (b + 1) (by omega)
    have hmain : ∃ a0 : Idx k → A,
        (Xmat (A := A) k).mulVec a0 + (Ymat p k).mulVec (Pi.single (mkIdx b (t + 1) h) 1) =
          p • Pi.single (mkIdx b (t + 1) h) 1 + p • Pi.single (mkIdx (b + 1) t (by omega)) 1 := by
      cases b with
      | zero =>
        refine ⟨0, ?_⟩
        rw [Matrix.mulVec_zero, zero_add, Ymat_mulVec_eq, Umat_mulVec_single_succ,
          Lmat_mulVec_single_zero, sub_zero]
      | succ b =>
        refine ⟨Pi.single (mkIdx b (t + 2) (by omega)) 1, ?_⟩
        rw [Xmat_mulVec_single_succ, Ymat_mulVec_eq, Umat_mulVec_single_succ,
          Lmat_mulVec_single_succ]
        abel
    obtain ⟨a0, ha0⟩ := hmain
    refine ⟨a0 - a', Pi.single (mkIdx b (t + 1) h) 1 - bv', ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc p • Pi.single (mkIdx b (t + 1) h) (1 : A)
        = (p • Pi.single (mkIdx b (t + 1) h) 1 + p • Pi.single (mkIdx (b + 1) t (by omega)) 1) -
            p • Pi.single (mkIdx (b + 1) t (by omega)) 1 := by abel
      _ = ((Xmat k).mulVec a0 + (Ymat p k).mulVec (Pi.single (mkIdx b (t + 1) h) 1)) -
            ((Xmat k).mulVec a' + (Ymat p k).mulVec bv') := by rw [ha0, hrec]
      _ = ((Xmat k).mulVec a0 - (Xmat k).mulVec a') +
            ((Ymat p k).mulVec (Pi.single (mkIdx b (t + 1) h) 1) - (Ymat p k).mulVec bv') := by abel

private lemma all_mulVec_p {A : Type} [CommRing A] (p : A) (k : ℕ) (v : Idx k → A) :
    ∃ a b : Idx k → A, p ^ 1 • v = (Xmat k).mulVec a + (Ymat p k).mulVec b := by
  have hsingle : ∀ idx : Idx k, ∃ a b : Idx k → A,
      p • Pi.single idx (1 : A) = (Xmat k).mulVec a + (Ymat p k).mulVec b := by
    intro idx
    convert single_step p k idx.1.1.1 idx.1.2.1 idx.2
    exact (idx_ext rfl rfl).symm
  choose a_of b_of hab using hsingle
  refine ⟨∑ idx : Idx k, v idx • a_of idx, ∑ idx : Idx k, v idx • b_of idx, ?_⟩
  rw [pow_one]
  have hv : v = ∑ idx : Idx k, v idx • Pi.single idx (1 : A) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, Finset.smul_sum]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, ← hab idx, smul_comm]

private lemma Xmat_mulVec_u {A : Type} [CommRing A] (p : A) (k : ℕ) :
    (Xmat (A := A) k).mulVec (fun i => if i.1.2.1 = 0 then p ^ i.1.1.1 else 0) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Xmat, Matrix.of_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs
  · exfalso; omega
  all_goals simp

private lemma Umat_mulVec_u {A : Type} [CommRing A] (p : A) (k : ℕ) :
    (Umat (A := A) k).mulVec (fun i => if i.1.2.1 = 0 then p ^ i.1.1.1 else 0) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Umat, Matrix.of_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs
  · exfalso; omega
  all_goals simp

private lemma Ymat_mulVec_u {A : Type} [CommRing A] (p : A) (k : ℕ) (hk : 0 < k) :
    (Ymat p k).mulVec (fun i => if i.1.2.1 = 0 then p ^ i.1.1.1 else 0) =
      p ^ k • Pi.single (mkIdx (k - 1) 0 (by omega)) (1 : A) := by
  let u : Idx k → A := fun i => if i.1.2.1 = 0 then p ^ i.1.1.1 else 0
  have hY : (Ymat p k).mulVec u = p • u + p • (Umat k).mulVec u - (Lmat k).mulVec u := by
    dsimp [Ymat]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [hY, Umat_mulVec_u, smul_zero, add_zero]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.mulVec,
    dotProduct, Lmat, Matrix.of_apply]
  have hi := i.2
  by_cases hit : i.1.2.1 = 0
  · by_cases hib : i.1.1.1 + 1 < k
    · have hi_ne : i ≠ mkIdx (k - 1) 0 (by omega) := by
        intro h; have := congrArg (fun x => x.1.1.1) h; dsimp [mkIdx] at this; omega
      rw [if_neg hi_ne, mul_zero]
      have hL : (∑ j : Idx k, (if i.1.1.1 + 1 = j.1.1.1 ∧ i.1.2.1 = j.1.2.1 then (1 : A) else 0) * u j) =
          p ^ (i.1.1.1 + 1) := by
        have hj0 : (i.1.1.1 + 1) + 0 < k := by omega
        rw [Finset.sum_eq_single (mkIdx (i.1.1.1 + 1) 0 hj0)]
        · simp [u, mkIdx, hit]
        · intro j _ hj
          split_ifs
          · exfalso; apply hj; apply idx_ext <;> dsimp [mkIdx] <;> omega
          · simp
        · simp
      rw [hL]
      dsimp [u]
      rw [if_pos hit, ← pow_succ', sub_self]
    · have hi_eq : i = mkIdx (k - 1) 0 (by omega) := by
        apply idx_ext <;> dsimp [mkIdx] <;> omega
      rw [if_pos hi_eq, mul_one]
      have hL : (∑ j : Idx k, (if i.1.1.1 + 1 = j.1.1.1 ∧ i.1.2.1 = j.1.2.1 then (1 : A) else 0) * u j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj := j.2
        split_ifs
        · exfalso; omega
        · simp
      rw [hL, sub_zero]
      dsimp [u]
      rw [if_pos hit, ← pow_succ']
      congr 1
      omega
  · have hi_ne : i ≠ mkIdx (k - 1) 0 (by omega) := by
      intro h; have := congrArg (fun x => x.1.2.1) h; dsimp [mkIdx] at this; omega
    rw [if_neg hi_ne, mul_zero]
    have hL : (∑ j : Idx k, (if i.1.1.1 + 1 = j.1.1.1 ∧ i.1.2.1 = j.1.2.1 then (1 : A) else 0) * u j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      dsimp [u]
      split_ifs
      · exfalso; omega
      all_goals simp
    rw [hL]
    dsimp [u]
    rw [if_neg hit, mul_zero, sub_zero]

end Counterexample_mo_459972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  obtain ⟨f, hf⟩ := h (PowerSeries ℚ) PowerSeries.X PowerSeries.X_irreducible
  let k := f 1 + 1
  have hk : 0 < k := Nat.succ_pos _
  have h1 : ∀ v : Counterexample_mo_459972.Idx k → PowerSeries ℚ,
      ∃ a b, (PowerSeries.X : PowerSeries ℚ) ^ 1 • v =
        (Counterexample_mo_459972.Xmat k).mulVec a +
          (Counterexample_mo_459972.Ymat PowerSeries.X k).mulVec b :=
    Counterexample_mo_459972.all_mulVec_p PowerSeries.X k
  obtain ⟨a, b, hab⟩ := hf 1 (Counterexample_mo_459972.Idx k)
    (Counterexample_mo_459972.Xmat k) (Counterexample_mo_459972.Ymat PowerSeries.X k)
    (Counterexample_mo_459972.commute_X_Y PowerSeries.X k) h1
    (Pi.single (Counterexample_mo_459972.mkIdx 0 0 hk) 1)
  let u : Counterexample_mo_459972.Idx k → PowerSeries ℚ :=
    fun i => if i.1.2.1 = 0 then (PowerSeries.X : PowerSeries ℚ) ^ i.1.1.1 else 0
  have hdot := congrArg (dotProduct u) hab
  have hlhs : dotProduct u ((PowerSeries.X : PowerSeries ℚ) ^ f 1 •
      Pi.single (Counterexample_mo_459972.mkIdx 0 0 hk) 1) =
      (PowerSeries.X : PowerSeries ℚ) ^ f 1 := by
    rw [dotProduct_smul, dotProduct_single, mul_one]
    simp [u, Counterexample_mo_459972.mkIdx]
  have hrhs : dotProduct u ((Counterexample_mo_459972.Xmat k).transpose.mulVec a +
      (Counterexample_mo_459972.Ymat PowerSeries.X k).transpose.mulVec b) =
      (PowerSeries.X : PowerSeries ℚ) ^ k * b (Counterexample_mo_459972.mkIdx (k - 1) 0 (by omega)) := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.vecMul_transpose,
      Counterexample_mo_459972.Xmat_mulVec_u, Counterexample_mo_459972.Ymat_mulVec_u _ _ hk,
      zero_dotProduct, zero_add, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
  rw [hlhs, hrhs] at hdot
  have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ k ∣ (PowerSeries.X : PowerSeries ℚ) ^ f 1 :=
    ⟨b (Counterexample_mo_459972.mkIdx (k - 1) 0 (by omega)), hdot⟩
  have hlt : f 1 < k := Nat.lt_succ_self _
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
  rw [hr, add_assoc, pow_add] at hdvd
  have hp : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_irreducible.ne_zero
  have hdvd1 : (PowerSeries.X : PowerSeries ℚ) ^ (r + 1) ∣ 1 := by
    have := hdvd
    conv_rhs at this => rw [← mul_one ((PowerSeries.X : PowerSeries ℚ) ^ f 1)]
    exact (mul_dvd_mul_iff_left (pow_ne_zero (f 1) hp)).mp this
  have hunit : IsUnit (PowerSeries.X : PowerSeries ℚ) :=
    isUnit_of_dvd_one ((dvd_pow_self _ (Nat.succ_ne_zero r)).trans hdvd1)
  exact PowerSeries.X_irreducible.not_isUnit hunit
