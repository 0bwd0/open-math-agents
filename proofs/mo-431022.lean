import OMAStatements.S_mo_431022

namespace OMA.S_mo_431022_proof

private lemma pow_lt_one_of_nonneg_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (m : ℕ) (hm : 1 ≤ m) : x ^ m < 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hx1
    | succ j =>
      have hlt : x ^ (j + 1) < 1 := ih (by omega)
      rw [pow_succ]
      have h1 : x ^ (j + 1) * x ≤ x ^ (j + 1) * 1 :=
        mul_le_mul_of_nonneg_left hx1.le (pow_nonneg hx0 (j + 1))
      linarith

private lemma one_lt_pow_of_one_lt {x : ℝ} (hx1 : 1 < x)
    (m : ℕ) (hm : 1 ≤ m) : 1 < x ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hx1
    | succ j =>
      have hgt : 1 < x ^ (j + 1) := ih (by omega)
      rw [pow_succ]
      have h1 : 1 * x ≤ x ^ (j + 1) * x :=
        mul_le_mul_of_nonneg_right hgt.le (by linarith)
      linarith

private lemma real_mul_self_of_nonneg_of_pow {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (hpow : x ^ (2 * m) = x ^ m) : x * x = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have h1 : x ^ m * x ^ m = x ^ m * 1 := by
      rw [mul_one, ← pow_add, ← two_mul, hpow]
    have hxm : x ^ m = 1 := mul_left_cancel₀ (pow_ne_zero m hxpos.ne') h1
    have hxeq : x = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [pow_lt_one_of_nonneg_of_lt_one hx hlt m hm]
      · linarith [one_lt_pow_of_one_lt hgt m hm]
    rw [hxeq, mul_one]

private lemma diagonal_pow_eq {n : ℕ} (d : Fin n → ℂ) (k : ℕ) :
    Matrix.diagonal d ^ k = Matrix.diagonal (fun i => d i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, pow_succ]

private lemma idempotent_of_isHermitian_nonneg_eigenvalues_periodic {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (heig : ∀ i : Fin n, 0 ≤ hH.eigenvalues i)
    {m : ℕ} (hm : 1 ≤ m) (hpow : H ^ (2 * m) = H ^ m) :
    H * H = H := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hH.eigenvectorUnitary
  let d : Fin n → ℂ := RCLike.ofReal ∘ hH.eigenvalues
  have hspec : H = U (Matrix.diagonal d) := hH.spectral_theorem
  have hdiag_pow : Matrix.diagonal d ^ (2 * m) = Matrix.diagonal d ^ m := by
    apply EquivLike.injective U
    rw [map_pow, map_pow, ← hspec, hpow]
  have hdiag_sq : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hi : (Matrix.diagonal d ^ (2 * m)) i i = (Matrix.diagonal d ^ m) i i := by
      rw [hdiag_pow]
    rw [diagonal_pow_eq, diagonal_pow_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hi
    have hi' : hH.eigenvalues i ^ (2 * m) = hH.eigenvalues i ^ m := by
      apply RCLike.ofReal_injective (K := ℂ)
      rw [RCLike.ofReal_pow (K := ℂ), RCLike.ofReal_pow (K := ℂ)]
      exact hi
    have hmul : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i :=
      real_mul_self_of_nonneg_of_pow (heig i) hm hi'
    show RCLike.ofReal (K := ℂ) (hH.eigenvalues i) * RCLike.ofReal (K := ℂ) (hH.eigenvalues i) =
      RCLike.ofReal (K := ℂ) (hH.eigenvalues i)
    rw [← RCLike.ofReal_mul (K := ℂ), hmul]
  rw [hspec, ← map_mul, hdiag_sq]

open scoped ComplexOrder in
private lemma eq_zero_of_trace_conjTranspose_mul_self_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.trace (M.conjTranspose * M) = 0) : M = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h

end OMA.S_mo_431022_proof

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hper
  have h_idemp_star_mul :
      ∀ A ∈ S, (A.conjTranspose * A) * (A.conjTranspose * A) = A.conjTranspose * A := by
    intro A hA
    have hH_mem : A.conjTranspose * A ∈ S := hmul _ (hstar _ hA) _ hA
    obtain ⟨m, hm, hpow⟩ := hper _ hH_mem
    exact OMA.S_mo_431022_proof.idempotent_of_isHermitian_nonneg_eigenvalues_periodic
      (Matrix.isHermitian_conjTranspose_mul_self A)
      (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A) hm hpow
  have h_idemp_mul_star :
      ∀ A ∈ S, (A * A.conjTranspose) * (A * A.conjTranspose) = A * A.conjTranspose := by
    intro A hA
    have hP_mem : A * A.conjTranspose ∈ S := hmul _ hA _ (hstar _ hA)
    obtain ⟨m, hm, hpow⟩ := hper _ hP_mem
    exact OMA.S_mo_431022_proof.idempotent_of_isHermitian_nonneg_eigenvalues_periodic
      (Matrix.isHermitian_mul_conjTranspose_self A)
      (Matrix.eigenvalues_self_mul_conjTranspose_nonneg A) hm hpow
  have hpart1 : ∀ A ∈ S, A * A.conjTranspose * A = A := by
    intro A hA
    let H := A.conjTranspose * A
    have hH2 : H * H = H := h_idemp_star_mul A hA
    let D := A * A.conjTranspose * A - A
    have hD : D = A * H - A := by
      simp only [D, H, Matrix.mul_assoc]
    have hDh : D.conjTranspose = H * A.conjTranspose - A.conjTranspose := by
      simp only [D, H, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hDhD : D.conjTranspose * D = 0 := by
      rw [hDh, hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : H * A.conjTranspose * (A * H) = H := by
        calc H * A.conjTranspose * (A * H)
            = H * (A.conjTranspose * A) * H := by simp only [Matrix.mul_assoc]
          _ = H * H * H := rfl
          _ = H := by rw [hH2, hH2]
      have h2 : H * A.conjTranspose * A = H := by
        rw [Matrix.mul_assoc]
        exact hH2
      have h3 : A.conjTranspose * (A * H) = H := by
        rw [← Matrix.mul_assoc]
        exact hH2
      have h4 : A.conjTranspose * A = H := rfl
      rw [h1, h2, h3, h4]
      simp
    have hD0 : D = 0 :=
      OMA.S_mo_431022_proof.eq_zero_of_trace_conjTranspose_mul_self_eq_zero
        (by rw [hDhD]; exact Matrix.trace_zero (Fin n) ℂ)
    exact sub_eq_zero.mp hD0
  refine ⟨hpart1, ?_⟩
  intro A hA B hB
  let P := A * A.conjTranspose
  let Q := B * B.conjTranspose
  have hP_mem : P ∈ S := hmul _ hA _ (hstar _ hA)
  have hQ_mem : Q ∈ S := hmul _ hB _ (hstar _ hB)
  have hP_herm : P.conjTranspose = P := (Matrix.isHermitian_mul_conjTranspose_self A).eq
  have hQ_herm : Q.conjTranspose = Q := (Matrix.isHermitian_mul_conjTranspose_self B).eq
  have hP2 : P * P = P := h_idemp_mul_star A hA
  have hQ2 : Q * Q = Q := h_idemp_mul_star B hB
  have hPQ_mem : P * Q ∈ S := hmul _ hP_mem _ hQ_mem
  have hPQ_star : (P * Q).conjTranspose = Q * P := by
    rw [Matrix.conjTranspose_mul, hP_herm, hQ_herm]
  have hPQ1 : (P * Q) * (P * Q).conjTranspose * (P * Q) = P * Q := hpart1 _ hPQ_mem
  have hPQPQ : P * Q * P * Q = P * Q := by
    calc P * Q * P * Q
        = P * (Q * Q) * (P * P) * Q := by rw [hQ2, hP2]
      _ = (P * Q) * (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = (P * Q) * (P * Q).conjTranspose * (P * Q) := by rw [hPQ_star]
      _ = P * Q := hPQ1
  let M := P * Q - P * Q * P
  have hMh : M.conjTranspose = Q * P - P * Q * P := by
    simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP_herm, hQ_herm,
      Matrix.mul_assoc]
  have hMhM : M.conjTranspose * M =
      Q * P * Q - Q * P * Q * P - P * Q * P * Q + P * Q * P * Q * P := by
    rw [hMh]
    change (Q * P - P * Q * P) * (P * Q - P * Q * P) = _
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have t1 : Q * P * (P * Q) = Q * P * Q := by
      calc Q * P * (P * Q) = Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hP2]
    have t2 : Q * P * (P * Q * P) = Q * P * Q * P := by
      calc Q * P * (P * Q * P) = Q * (P * P) * Q * P := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q * P := by rw [hP2]
    have t3 : P * Q * P * (P * Q) = P * Q * P * Q := by
      calc P * Q * P * (P * Q) = P * Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
        _ = P * Q * P * Q := by rw [hP2]
    have t4 : P * Q * P * (P * Q * P) = P * Q * P * Q * P := by
      calc P * Q * P * (P * Q * P) = P * Q * (P * P) * Q * P := by simp only [Matrix.mul_assoc]
        _ = P * Q * P * Q * P := by rw [hP2]
    rw [t1, t2, t3, t4]
    abel
  have tr1 : Matrix.trace (Q * P * Q) = Matrix.trace (P * Q) := by
    calc Matrix.trace (Q * P * Q)
        = Matrix.trace (Q * (Q * P)) := Matrix.trace_mul_comm (Q * P) Q
      _ = Matrix.trace ((Q * Q) * P) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Q * P) := by rw [hQ2]
      _ = Matrix.trace (P * Q) := Matrix.trace_mul_comm Q P
  have tr2 : Matrix.trace (Q * P * Q * P) = Matrix.trace (P * Q) := by
    calc Matrix.trace (Q * P * Q * P)
        = Matrix.trace (P * (Q * P * Q)) := Matrix.trace_mul_comm (Q * P * Q) P
      _ = Matrix.trace (P * Q * P * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * Q) := by rw [hPQPQ]
  have tr3 : Matrix.trace (P * Q * P * Q) = Matrix.trace (P * Q) := by
    rw [hPQPQ]
  have tr4 : Matrix.trace (P * Q * P * Q * P) = Matrix.trace (P * Q) := by
    calc Matrix.trace (P * Q * P * Q * P)
        = Matrix.trace (P * (P * Q * P * Q)) := Matrix.trace_mul_comm (P * Q * P * Q) P
      _ = Matrix.trace ((P * P) * Q * P * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * Q * P * Q) := by rw [hP2]
      _ = Matrix.trace (P * Q) := by rw [hPQPQ]
  have htr : Matrix.trace (M.conjTranspose * M) = 0 := by
    rw [hMhM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, tr1, tr2, tr3, tr4]
    ring
  have hM0 : M = 0 := OMA.S_mo_431022_proof.eq_zero_of_trace_conjTranspose_mul_self_eq_zero htr
  have hPQ_eq : P * Q = P * Q * P := sub_eq_zero.mp hM0
  have hQP_eq : Q * P = P * Q * P := by
    calc Q * P
        = (P * Q).conjTranspose := hPQ_star.symm
      _ = (P * Q * P).conjTranspose := congrArg Matrix.conjTranspose hPQ_eq
      _ = P * Q * P := by
          simp only [Matrix.conjTranspose_mul, hP_herm, hQ_herm, Matrix.mul_assoc]
  exact hPQ_eq.trans hQP_eq.symm
