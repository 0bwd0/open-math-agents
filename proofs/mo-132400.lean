import OMAStatements.S_mo_132400
import Mathlib

open Polynomial Matrix

section Helpers

private lemma pow_add_taylor {A : Type*} [CommRing A] (a h : A) :
    ∀ k : ℕ, ∃ g : A, (a + h) ^ k = a ^ k + (k : A) * a ^ (k - 1) * h + h ^ 2 * g := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨g, hg⟩
    cases k with
    | zero =>
      exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨((m + 1 : ℕ) : A) * a ^ m + (a + h) * g, ?_⟩
      calc
        (a + h) ^ (m + 1 + 1) = (a + h) * (a + h) ^ (m + 1) := by ring
        _ = (a + h) * (a ^ (m + 1) + ((m + 1 : ℕ) : A) * a ^ m * h + h ^ 2 * g) := by
          rw [hg]; simp
        _ = a ^ (m + 1 + 1) + ((m + 1 + 1 : ℕ) : A) * a ^ (m + 1) * h +
            h ^ 2 * (((m + 1 : ℕ) : A) * a ^ m + (a + h) * g) := by
          push_cast
          ring

private lemma poly_eval_add_taylor {A : Type*} [CommRing A] (f : A[X]) (a h : A) :
    ∃ g : A, f.eval (a + h) = f.eval a + f.derivative.eval a * h + h ^ 2 * g := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨gp, hgp⟩
    rcases ihq with ⟨gq, hgq⟩
    refine ⟨gp + gq, ?_⟩
    simp only [eval_add, derivative_add, hgp, hgq]
    ring
  | monomial k c =>
    rcases pow_add_taylor a h k with ⟨g, hg⟩
    refine ⟨c * g, ?_⟩
    simp only [eval_monomial, derivative_monomial, hg]
    cases k with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma poly_eval_sub_eq_mul {A : Type*} [CommRing A] (f : A[X]) (a b : A) :
    ∃ g : A, f.eval b - f.eval a = (b - a) * g := by
  rcases poly_eval_add_taylor f a (b - a) with ⟨g, hg⟩
  refine ⟨f.derivative.eval a + (b - a) * g, ?_⟩
  have hba : a + (b - a) = b := by ring
  rw [hba] at hg
  linear_combination hg

private lemma mem_smul_top_iff {A : Type*} [CommRing A] (I : Ideal A) (x : A) :
    x ∈ (I • ⊤ : Submodule A A) ↔ x ∈ I := by
  simp

private lemma hensel_lift_complete {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (f : A[X]) (a₀ : A) (hf : f.eval a₀ ∈ IsLocalRing.maximalIdeal A)
    (hd : IsUnit (f.derivative.eval a₀)) :
    ∃ a : A, f.eval a = 0 ∧ a - a₀ ∈ IsLocalRing.maximalIdeal A := by
  classical
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let step : A → A := fun x =>
    if hx : IsUnit (f.derivative.eval x) then x - f.eval x * ↑(hx.unit⁻¹) else x
  let seq : ℕ → A := fun k => Nat.rec a₀ (fun _ x => step x) k
  have hseq : ∀ k : ℕ, f.eval (seq k) ∈ m ^ (k + 1) ∧ IsUnit (f.derivative.eval (seq k)) := by
    intro k
    induction k with
    | zero =>
      simpa [seq, m, pow_one] using And.intro hf hd
    | succ k ih =>
      rcases ih with ⟨hfk, huk⟩
      have hstep : seq (k + 1) = seq k + (-(f.eval (seq k) * ↑(huk.unit⁻¹))) := by
        show step (seq k) = _
        simp only [step, dif_pos huk]
        ring
      set h : A := -(f.eval (seq k) * ↑(huk.unit⁻¹))
      have hh_mem : h ∈ m ^ (k + 1) := by
        apply Submodule.neg_mem
        exact Ideal.mul_mem_right _ _ hfk
      have hlin : f.eval (seq k) + f.derivative.eval (seq k) * h = 0 := by
        have hmul : f.derivative.eval (seq k) * ↑(huk.unit⁻¹) = 1 := by
          simp
        calc
          f.eval (seq k) + f.derivative.eval (seq k) * h
              = f.eval (seq k) - (f.derivative.eval (seq k) * ↑(huk.unit⁻¹)) * f.eval (seq k) := by
                simp only [h]; ring
          _ = f.eval (seq k) - 1 * f.eval (seq k) := by rw [hmul]
          _ = 0 := by ring
      rcases poly_eval_add_taylor f (seq k) h with ⟨g, hg⟩
      have hfk1 : f.eval (seq (k + 1)) ∈ m ^ (k + 2) := by
        rw [hstep, hg, hlin, zero_add]
        have hh2 : h ^ 2 ∈ m ^ (2 * (k + 1)) := by
          rw [mul_comm, pow_mul]
          exact Ideal.pow_mem_pow hh_mem 2
        have hle : m ^ (2 * (k + 1)) ≤ m ^ (k + 2) := Ideal.pow_le_pow_right (by omega)
        exact Ideal.mul_mem_right g _ (hle hh2)
      have huk1 : IsUnit (f.derivative.eval (seq (k + 1))) := by
        rcases poly_eval_sub_eq_mul f.derivative (seq k) (seq (k + 1)) with ⟨gd, hgd⟩
        have hdiff_mem : f.derivative.eval (seq (k + 1)) - f.derivative.eval (seq k) ∈ m := by
          rw [hgd, hstep]
          have hsub : seq k + h - seq k = h := by ring
          rw [hsub]
          have hle : m ^ (k + 1) ≤ m := by
            simpa [pow_one] using (Ideal.pow_le_pow_right (I := m) (by omega : 1 ≤ k + 1))
          exact Ideal.mul_mem_right gd _ (hle hh_mem)
        have hres_eq : IsLocalRing.residue A (f.derivative.eval (seq (k + 1))) =
            IsLocalRing.residue A (f.derivative.eval (seq k)) := by
          rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
          exact hdiff_mem
        rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres_eq,
            IsLocalRing.residue_ne_zero_iff_isUnit]
        exact huk
      exact ⟨hfk1, huk1⟩
  have hstep_sub : ∀ k : ℕ, seq (k + 1) - seq k ∈ m ^ (k + 1) := by
    intro k
    have huk := (hseq k).2
    have hfk := (hseq k).1
    have hstep : seq (k + 1) - seq k = -(f.eval (seq k) * ↑(huk.unit⁻¹)) := by
      show step (seq k) - seq k = _
      simp only [step, dif_pos huk]
      ring
    rw [hstep]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hfk)
  have hcauchy : ∀ {i j : ℕ}, i ≤ j →
      seq i ≡ seq j [SMOD (m ^ i • ⊤ : Submodule A A)] := by
    intro i j hij
    rw [SModEq.sub_mem, mem_smul_top_iff]
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hsplit : seq i - seq (j + 1) = (seq i - seq j) - (seq (j + 1) - seq j) := by ring
      rw [hsplit]
      apply Ideal.sub_mem _ ih
      exact Ideal.pow_le_pow_right (by omega) (hstep_sub j)
  rcases IsPrecomplete.prec (I := m) (M := A) inferInstance hcauchy with ⟨a, ha⟩
  have ha_mem : ∀ k : ℕ, a - seq k ∈ m ^ k := by
    intro k
    have h1 := (SModEq.sub_mem.mp (ha k))
    rw [mem_smul_top_iff] at h1
    simpa [neg_sub] using Submodule.neg_mem _ h1
  refine ⟨a, ?_, ?_⟩
  · apply IsHausdorff.haus (I := m) (M := A) inferInstance
    intro k
    rw [SModEq.sub_mem, sub_zero, mem_smul_top_iff]
    rcases poly_eval_sub_eq_mul f (seq k) a with ⟨g, hg⟩
    have hfa : f.eval a = f.eval (seq k) + (a - seq k) * g := by linear_combination hg
    rw [hfa]
    apply Ideal.add_mem
    · exact Ideal.pow_le_pow_right (by omega) (hseq k).1
    · exact Ideal.mul_mem_right g _ (ha_mem k)
  · have hsplit : a - a₀ = (a - seq 1) + (seq 1 - seq 0) := by
      show a - seq 0 = _
      ring
    rw [hsplit]
    have h1 : a - seq 1 ∈ m := by simpa [pow_one] using ha_mem 1
    have h2 : seq 1 - seq 0 ∈ m := by simpa [pow_one] using hstep_sub 0
    exact Ideal.add_mem _ h1 h2

private lemma prod_X_sub_C_dvd_of_isUnit_sub {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]
    (f : A[X]) (r : ι → A) (s : Finset ι)
    (hroot : ∀ i ∈ s, f.eval (r i) = 0)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (r i - r j)) :
    (∏ i ∈ s, (X - C (r i))) ∣ f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdvd : (∏ i ∈ s, (X - C (r i))) ∣ f := ih
      (fun i hi => hroot i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hunit i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    rcases hdvd with ⟨q, hq⟩
    have hq_root : q.eval (r a) = 0 := by
      have h0 : f.eval (r a) = 0 := hroot a (Finset.mem_insert_self a s)
      rw [hq, eval_mul, eval_prod] at h0
      have hu : IsUnit (∏ i ∈ s, (X - C (r i)).eval (r a)) := by
        rw [IsUnit.prod_iff]
        intro i hi
        simp only [eval_sub, eval_X, eval_C]
        exact hunit a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      exact hu.mul_right_eq_zero.mp h0
    have hdvdq : X - C (r a) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq_root
    rcases hdvdq with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [Finset.prod_insert ha, hq, hq']
    ring

private lemma aeval_mulVec_of_eigenvector {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (μ : R)
    (hv : B *ᵥ v = μ • v) (p : R[X]) :
    (Polynomial.aeval B p) *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_mulVec, ihp, ihq, eval_add, add_smul]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, eval_monomial]
    have hpow : ∀ m : ℕ, (B ^ m) *ᵥ v = (μ ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← mulVec_mulVec, ihm, mulVec_smul, hv, smul_smul, pow_succ', mul_comm]
    rw [smul_mul_assoc, one_mul, smul_mulVec, hpow k, smul_smul]

private lemma map_aeval_matrix {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}
    (φ : A →+* B) (M : Matrix (Fin n) (Fin n) A) (p : A[X]) :
    (Polynomial.aeval M p).map φ = Polynomial.aeval (M.map φ) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.map_add, map_add, ← ihp, ← ihq]
    ext i j
    simp [Matrix.map_apply]
  | monomial k c =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hmap_pow : ∀ m : ℕ, (M ^ m).map φ = (M.map φ) ^ m := by
      intro m
      induction m with
      | zero =>
        ext i j
        by_cases h : i = j <;> simp [h]
      | succ m ihm =>
        rw [pow_succ, pow_succ, Matrix.map_mul, ihm]
    rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    ext i j
    have hEntry := congr_fun (congr_fun (hmap_pow k) i) j
    simp only [Matrix.map_apply] at hEntry
    simp [Matrix.map_apply, hEntry]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  intro A _ _ _ n M μ hμ hchar
  classical
  let φ : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  let Mbar : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A) := M.1.map φ
  have hchar_map : M.1.charpoly.map φ = ∏ i : Fin n, (X - C (μ i)) := by
    rw [← Matrix.charpoly_map M.1 φ]
    exact hchar
  -- Step 1: Lift each simple root μ i to a root lam i of M.1.charpoly in A
  have hlift : ∀ i : Fin n, ∃ r : A, M.1.charpoly.eval r = 0 ∧ φ r = μ i := by
    intro i
    rcases IsLocalRing.residue_surjective (μ i) with ⟨a₀, ha₀⟩
    have hf0 : M.1.charpoly.eval a₀ ∈ IsLocalRing.maximalIdeal A := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      change φ (M.1.charpoly.eval a₀) = 0
      rw [← Polynomial.eval_map_apply, hchar_map, ha₀, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hd0 : IsUnit (M.1.charpoly.derivative.eval a₀) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      change φ (M.1.charpoly.derivative.eval a₀) ≠ 0
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hchar_map, ha₀,
        Polynomial.derivative_prod_finset, eval_finsetSum]
      have hsum :
          ∑ k : Fin n,
            ((∏ j ∈ Finset.univ.erase k, (X - C (μ j))) * (X - C (μ k)).derivative).eval (μ i) =
          ∏ j ∈ Finset.univ.erase i, (μ i - μ j) := by
        rw [Finset.sum_eq_single i]
        · simp [eval_prod]
        · intro k _ hki
          simp only [eval_prod, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [hsum]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hμ h).symm)
    rcases hensel_lift_complete M.1.charpoly a₀ hf0 hd0 with ⟨r, hr, hrm⟩
    refine ⟨r, hr, ?_⟩
    rw [← sub_eq_zero, ← ha₀, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hrm
  choose lam hlam_root hlam_res using hlift
  have hlam_unit : ∀ i j : Fin n, i ≠ j → IsUnit (lam i - lam j) := by
    intro i j hij
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    change φ (lam i - lam j) ≠ 0
    rw [map_sub, hlam_res i, hlam_res j]
    exact sub_ne_zero.mpr (fun h => hij (hμ h))
  -- Step 2: Factor M.1.charpoly = ∏ i, (X - C (lam i)) in A[X]
  have hchar_A : M.1.charpoly = ∏ i : Fin n, (X - C (lam i)) := by
    have hdvd : (∏ i : Fin n, (X - C (lam i))) ∣ M.1.charpoly :=
      prod_X_sub_C_dvd_of_isUnit_sub M.1.charpoly lam Finset.univ
        (fun i _ => hlam_root i) (fun i _ j _ hij => hlam_unit i j hij)
    have hprod_monic : (∏ i : Fin n, (X - C (lam i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (lam i)
    have hprod_deg : (∏ i : Fin n, (X - C (lam i))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (lam i))]
      simp
    have hdeg_le : M.1.charpoly.natDegree ≤ (∏ i : Fin n, (X - C (lam i))).natDegree := by
      rw [hprod_deg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have heq := Polynomial.eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hprod_monic hdvd hdeg_le
    rw [M.1.charpoly_monic.leadingCoeff, map_one, mul_one] at heq
    exact heq
  -- Step 3: Construct Lagrange interpolation polynomials e i and projectors E i = aeval M.1 (e i)
  have hdenom_unit : ∀ i : Fin n, IsUnit (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) := by
    intro i
    rw [IsUnit.prod_iff]
    intro j hj
    exact hlam_unit i j (Finset.mem_erase.mp hj).1.symm
  let c : Fin n → A := fun i => ↑((hdenom_unit i).unit⁻¹)
  let e : Fin n → A[X] := fun i => C (c i) * ∏ j ∈ Finset.univ.erase i, (X - C (lam j))
  have he_eval : ∀ i : Fin n, (e i).eval (lam i) = 1 := by
    intro i
    simp [e, c, eval_prod]
  have he_mul_char : ∀ i : Fin n, (X - C (lam i)) * e i = C (c i) * M.1.charpoly := by
    intro i
    simp only [e, hchar_A]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (lam j)) (Finset.mem_univ i)]
    ring
  have hE_eigen : ∀ (i : Fin n) (w : Fin n → A),
      M.1 *ᵥ ((Polynomial.aeval M.1 (e i)) *ᵥ w) = lam i • ((Polynomial.aeval M.1 (e i)) *ᵥ w) := by
    intro i w
    have h0 : Polynomial.aeval M.1 ((X - C (lam i)) * e i) = 0 := by
      rw [he_mul_char i, map_mul, Matrix.aeval_self_charpoly, mul_zero]
    rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h0
    have h1 : (M.1 - lam i • (1 : Matrix (Fin n) (Fin n) A)) *ᵥ ((Polynomial.aeval M.1 (e i)) *ᵥ w) = 0 := by
      rw [mulVec_mulVec, h0, zero_mulVec]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h1
    exact h1
  -- Step 4: Find nonzero eigenvectors vbar i of Mbar over ResidueField A
  have hvbar_exists : ∀ i : Fin n,
      ∃ v : Fin n → IsLocalRing.ResidueField A, v ≠ 0 ∧ Mbar *ᵥ v = μ i • v := by
    intro i
    have hdet0 : (μ i • (1 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A)) - Mbar).det = 0 := by
      have hroot : Mbar.charpoly.eval (μ i) = 0 := by
        rw [hchar, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have heval_det : Mbar.charpoly.eval (μ i) =
          (μ i • (1 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A)) - Mbar).det := by
        change (Polynomial.evalRingHom (μ i)) (Matrix.charmatrix Mbar).det = _
        rw [RingHom.map_det]
        congr 1
        ext r s
        by_cases hrs : r = s
        · subst hrs
          simp [Matrix.charmatrix_apply_eq]
        · simp [hrs]
      rw [← heval_det]
      exact hroot
    rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0 with ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  choose vbar hvbar_ne hvbar_eq using hvbar_exists
  -- Step 5: Lift vbar i to w i in A^n and project to eigenvectors v i = E i *ᵥ w i
  have hw_exists : ∀ i : Fin n, ∃ w : Fin n → A, ∀ r : Fin n, φ (w r) = vbar i r := by
    intro i
    choose w hw using fun r => IsLocalRing.residue_surjective (vbar i r)
    exact ⟨w, hw⟩
  choose w hw using hw_exists
  let v : Fin n → Fin n → A := fun i => (Polynomial.aeval M.1 (e i)) *ᵥ (w i)
  have hv_eigen : ∀ i : Fin n, M.1 *ᵥ (v i) = lam i • v i := fun i => hE_eigen i (w i)
  have hv_res : ∀ i r : Fin n, φ (v i r) = vbar i r := by
    intro i r
    have hmap_mulVec : (fun s => φ (v i s)) =
        ((Polynomial.aeval M.1 (e i)).map φ) *ᵥ (vbar i) := by
      ext s
      simp only [v, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hw i]
    rw [show φ (v i r) = (fun s => φ (v i s)) r from rfl, hmap_mulVec, map_aeval_matrix]
    rw [aeval_mulVec_of_eigenvector Mbar (vbar i) (μ i) (hvbar_eq i) ((e i).map φ)]
    have he_bar : ((e i).map φ).eval (μ i) = 1 := by
      rw [← hlam_res i, Polynomial.eval_map_apply, he_eval i, map_one]
    rw [he_bar, one_smul]
  -- Step 6: Assemble Q with columns v i, prove Q is invertible, and conjugate M to diagonal lam
  let Q : Matrix (Fin n) (Fin n) A := Matrix.of (fun r c => v c r)
  have hMQ : M.1 * Q = Q * Matrix.diagonal lam := by
    ext r c
    calc
      (M.1 * Q) r c = (M.1 *ᵥ v c) r := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      _ = (lam c • v c) r := by rw [hv_eigen c]
      _ = (Q * Matrix.diagonal lam) r c := by
        simp [Matrix.mul_diagonal, Q, mul_comm]
  have hQbar_det : (Q.map φ).det ≠ 0 := by
    have hli : LinearIndependent (IsLocalRing.ResidueField A) vbar := by
      apply Module.End.eigenvectors_linearIndependent' Mbar.mulVecLin μ hμ vbar
      intro i
      refine ⟨?_, hvbar_ne i⟩
      rw [Module.End.mem_eigenspace_iff]
      exact hvbar_eq i
    intro hdet0
    rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0 with ⟨x, hx0, hx⟩
    have hcomb : ∑ j : Fin n, x j • vbar j = 0 := by
      ext r
      have hxr := congr_fun hx r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Q,
        Matrix.of_apply, hv_res] at hxr
      simpa [Finset.sum_apply, mul_comm] using hxr
    have hx_zero : ∀ j : Fin n, x j = 0 := Fintype.linearIndependent_iff.mp hli x hcomb
    exact hx0 (funext hx_zero)
  have hQ_det_unit : IsUnit Q.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    change φ Q.det ≠ 0
    rw [RingHom.map_det]
    exact hQbar_det
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ_det_unit
  let Qgl : Matrix.GeneralLinearGroup (Fin n) A := hQ_unit.unit
  refine ⟨Qgl⁻¹, ?_⟩
  have hconj : (Qgl⁻¹ * M * (Qgl⁻¹)⁻¹).1 = Matrix.diagonal lam := by
    have hQgl_val : Qgl.1 = Q := rfl
    calc
      (Qgl⁻¹ * M * (Qgl⁻¹)⁻¹).1 = (Qgl⁻¹).1 * (M.1 * Q) := by
        simp [inv_inv, Matrix.mul_assoc, hQgl_val]
      _ = (Qgl⁻¹).1 * (Q * Matrix.diagonal lam) := by rw [hMQ]
      _ = ((Qgl⁻¹).1 * Qgl.1) * Matrix.diagonal lam := by
        simp [Matrix.mul_assoc, hQgl_val]
      _ = Matrix.diagonal lam := by
        have hinv : (Qgl⁻¹).1 * Qgl.1 = 1 := by
          simp
        rw [hinv, one_mul]
  rw [hconj]
  exact Matrix.blockTriangular_diagonal lam
