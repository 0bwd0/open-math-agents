import OMAStatements.S_mo_251568
import Mathlib

noncomputable section

namespace OMA.P_mo_251568

open scoped BigOperators Matrix

private lemma sum_rank1_quad {p q : ℕ} (σ : Fin q → ℝ) (w : Fin q → Fin p → ℝ) (x : Fin p → ℝ) :
    (∑ i : Fin p, ∑ i' : Fin p, x i * (∑ k : Fin q, σ k * w k i * w k i') * x i') =
      ∑ k : Fin q, σ k * (∑ i : Fin p, x i * w k i) ^ 2 := by
  symm
  calc (∑ k : Fin q, σ k * (∑ i : Fin p, x i * w k i) ^ 2)
      = ∑ k : Fin q, ∑ i : Fin p, ∑ i' : Fin p, x i * (σ k * w k i * w k i') * x i' := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    _ = ∑ i : Fin p, ∑ k : Fin q, ∑ i' : Fin p, x i * (σ k * w k i * w k i') * x i' :=
          Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p, ∑ k : Fin q, x i * (σ k * w k i * w k i') * x i' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin p, ∑ i' : Fin p, x i * (∑ k : Fin q, σ k * w k i * w k i') * x i' := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_eq_dot {k : ℕ} (u v : Fin k → ℝ) :
    (∑ i : Fin k, u i * v i) = dotProduct u v := rfl

private lemma orthonormalBasis_coords {k : ℕ}
    (e : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    (∀ r s : Fin k, (∑ i : Fin k, (e r).ofLp i * (e s).ofLp i) = if r = s then 1 else 0) ∧
    (∀ z : Fin k → ℝ, ∀ i : Fin k,
      (∑ r : Fin k, (∑ j : Fin k, (e r).ofLp j * z j) * (e r).ofLp i) = z i) := by
  constructor
  · intro r s
    have horth := (orthonormal_iff_ite.mp e.orthonormal) r s
    have hinner : inner ℝ (e r) (e s) = ∑ i : Fin k, (e r).ofLp i * (e s).ofLp i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [← hinner]
    exact horth
  · intro z i
    let zLp : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm z
    have hrepr : (∑ r : Fin k, inner ℝ (e r) zLp • e r) = zLp := e.sum_repr' zLp
    let φ := EuclideanSpace.equiv (Fin k) ℝ
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin k) => (φ v) i) hrepr
    have hinner : ∀ r : Fin k, inner ℝ (e r) zLp = ∑ j : Fin k, (e r).ofLp j * z j := by
      intro r
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : zLp.ofLp j = z j := rfl
      simp [hj, RCLike.inner_apply, mul_comm]
    have hsum : (φ (∑ r : Fin k, inner ℝ (e r) zLp • e r)) i =
        ∑ r : Fin k, (∑ j : Fin k, (e r).ofLp j * z j) * (e r).ofLp i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hinner]
      rfl
    have hz : (φ zLp) i = z i := rfl
    rw [hsum, hz] at hcoord
    exact hcoord

private lemma symm_quadratic_decomp {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M.IsHermitian) (z : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, z i * M i j * z j) =
      ∑ r : Fin k, hM.eigenvalues r * (∑ i : Fin k, (hM.eigenvectorBasis r).ofLp i * z i) ^ 2 := by
  let e := hM.eigenvectorBasis
  let w : Fin k → Fin k → ℝ := fun r i => (e r).ofLp i
  have hbasis := orthonormalBasis_coords e
  let d : Fin k → ℝ := fun r => ∑ j : Fin k, w r j * z j
  have hz : ∀ j : Fin k, z j = ∑ r : Fin k, d r * w r j :=
    fun j => (hbasis.2 z j).symm
  have hMz : ∀ i : Fin k, (∑ j : Fin k, M i j * z j) =
      ∑ r : Fin k, d r * hM.eigenvalues r * w r i := by
    intro i
    calc (∑ j : Fin k, M i j * z j)
        = ∑ j : Fin k, M i j * (∑ r : Fin k, d r * w r j) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hz j]
      _ = ∑ r : Fin k, d r * (∑ j : Fin k, M i j * w r j) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin k, d r * hM.eigenvalues r * w r i := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have heig := congrFun (hM.mulVec_eigenvectorBasis r) i
            change (∑ j : Fin k, M i j * w r j) = hM.eigenvalues r * w r i at heig
            rw [heig]
            ring
  calc (∑ i : Fin k, ∑ j : Fin k, z i * M i j * z j)
      = ∑ i : Fin k, z i * (∑ j : Fin k, M i j * z j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin k, z i * (∑ r : Fin k, d r * hM.eigenvalues r * w r i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hMz i]
    _ = ∑ r : Fin k, hM.eigenvalues r * d r * (∑ i : Fin k, w r i * z i) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ r : Fin k, hM.eigenvalues r * d r ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          change hM.eigenvalues r * d r * d r = hM.eigenvalues r * d r ^ 2
          ring

private lemma contraction_transpose {n m : ℕ} (B : OMA.S_mo_251568.Mat n m)
    (hB : OMA.S_mo_251568.contraction n m B) (u : Fin n → ℝ) :
    (∑ j : Fin m, (∑ i : Fin n, u i * B i j) ^ 2) ≤ ∑ i : Fin n, u i ^ 2 := by
  let z : Fin m → ℝ := fun j => ∑ i : Fin n, u i * B i j
  have hBz : (∑ i : Fin n, (∑ j : Fin m, B i j * z j) ^ 2) ≤ ∑ j : Fin m, z j ^ 2 := hB z
  have hcs : (∑ i : Fin n, u i * (∑ j : Fin m, B i j * z j)) ^ 2 ≤
      (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, (∑ j : Fin m, B i j * z j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => ∑ j : Fin m, B i j * z j)
  have hid : (∑ i : Fin n, u i * (∑ j : Fin m, B i j * z j)) = ∑ j : Fin m, z j ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (∑ i : Fin n, u i * (B i j * z j))
        = (∑ i : Fin n, u i * B i j) * z j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = z j ^ 2 := by change z j * z j = z j ^ 2; ring
  have hS0 : 0 ≤ ∑ j : Fin m, z j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (z j)
  by_cases hzero : (∑ j : Fin m, z j ^ 2) = 0
  · rw [hzero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  · have hpos : 0 < ∑ j : Fin m, z j ^ 2 := lt_of_le_of_ne hS0 (Ne.symm hzero)
    rw [hid] at hcs
    have hmul : (∑ j : Fin m, z j ^ 2) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ j : Fin m, z j ^ 2) := by
      refine hcs.trans ?_
      exact mul_le_mul_of_nonneg_left hBz (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
    have hsq : (∑ j : Fin m, z j ^ 2) * (∑ j : Fin m, z j ^ 2) ≤
        (∑ i : Fin n, u i ^ 2) * (∑ j : Fin m, z j ^ 2) := by
      simpa [sq] using hmul
    exact le_of_mul_le_mul_right hsq hpos

private lemma psd_symm_decomp {n : ℕ} (U : OMA.S_mo_251568.Mat n n)
    (hUsymm : ∀ i j, U i j = U j i)
    (hUpsd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * U i j * x j) :
    ∃ (lam : Fin n → ℝ) (w : Fin n → Fin n → ℝ),
      (∀ r, 0 ≤ lam r) ∧
      (∀ r, (∑ i : Fin n, w r i ^ 2) = 1) ∧
      (∑ i : Fin n, U i i) = (∑ r : Fin n, lam r) ∧
      (∀ z : Fin n → ℝ, (∑ i : Fin n, ∑ j : Fin n, z i * U i j * z j) =
        ∑ r : Fin n, lam r * (∑ i : Fin n, w r i * z i) ^ 2) := by
  let UM : Matrix (Fin n) (Fin n) ℝ := Matrix.of U
  have hUherm : UM.IsHermitian := by
    ext i j
    exact hUsymm j i
  let e := hUherm.eigenvectorBasis
  let lam := hUherm.eigenvalues
  let w : Fin n → Fin n → ℝ := fun r i => (e r).ofLp i
  have hbasis := orthonormalBasis_coords e
  refine ⟨lam, w, ?_, ?_, ?_, ?_⟩
  · intro r
    have hq := hUpsd (w r)
    have hdecomp := symm_quadratic_decomp UM hUherm (w r)
    have hdiag : ∀ s : Fin n, (∑ i : Fin n, (hUherm.eigenvectorBasis s).ofLp i * w r i) =
        if s = r then 1 else 0 := fun s => hbasis.1 s r
    have heq : (∑ i : Fin n, ∑ j : Fin n, w r i * UM i j * w r j) = lam r := by
      rw [hdecomp]
      simp_rw [hdiag]
      simp [lam]
    change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, w r i * UM i j * w r j at hq
    rw [heq] at hq
    exact hq
  · intro r
    have hb := hbasis.1 r r
    simp only [if_true] at hb
    calc (∑ i : Fin n, w r i ^ 2) = ∑ i : Fin n, w r i * w r i := by
          refine Finset.sum_congr rfl fun i _ => sq (w r i)
      _ = 1 := hb
  · have ht := hUherm.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, UM] using ht
  · intro z
    exact symm_quadratic_decomp UM hUherm z

private lemma sdp_to_nuclear {n m : ℕ} (X : OMA.S_mo_251568.Mat n m) (t : ℝ)
    (U : OMA.S_mo_251568.Mat n n) (V : OMA.S_mo_251568.Mat m m)
    (hpsd : OMA.S_mo_251568.blockPSD n m X U V)
    (htr : (∑ i : Fin n, U i i) + (∑ j : Fin m, V j j) ≤ 2 * t) :
    OMA.S_mo_251568.nuclearLe n m X t := by
  rcases hpsd with ⟨hUsymm, _, hquad⟩
  have hUpsd : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * U i j * x j := by
    intro x
    have hq := hquad x 0
    have hX0 : (∑ i : Fin n, ∑ j : Fin m, x i * X i j * (0 : Fin m → ℝ) j) = 0 := by simp
    have hV0 : (∑ j : Fin m, ∑ j' : Fin m, (0 : Fin m → ℝ) j * V j j' * (0 : Fin m → ℝ) j') = 0 := by simp
    rw [hX0, mul_zero, add_zero, hV0, add_zero] at hq
    exact hq
  rcases psd_symm_decomp U hUsymm hUpsd with ⟨lam, w, hlam_nonneg, hw_unit, hUtrace, hUdecomp⟩
  intro B hB
  let delta : Fin m → Fin m → ℝ := fun k j => if j = k then 1 else 0
  have hpoint : ∀ k : Fin m,
      0 ≤ (∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k)) +
          2 * (∑ i : Fin n, ∑ j : Fin m, (-B i k) * X i j * delta k j) +
          (∑ j : Fin m, ∑ j' : Fin m, delta k j * V j j' * delta k j') :=
    fun k => hquad (fun i => -B i k) (delta k)
  have hsum : 0 ≤
      (∑ k : Fin m, ∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k)) +
      (∑ k : Fin m, 2 * ∑ i : Fin n, ∑ j : Fin m, (-B i k) * X i j * delta k j) +
      (∑ k : Fin m, ∑ j : Fin m, ∑ j' : Fin m, delta k j * V j j' * delta k j') := by
    have h := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hpoint k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    exact h
  have hU_term : (∑ k : Fin m, ∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k)) ≤
      ∑ i : Fin n, U i i := by
    have hterm_k : ∀ k : Fin m,
        (∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k)) =
          ∑ r : Fin n, lam r * (∑ i : Fin n, w r i * B i k) ^ 2 := by
      intro k
      calc (∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k))
          = ∑ i : Fin n, ∑ i' : Fin n, B i k * U i i' * B i' k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
        _ = ∑ r : Fin n, lam r * (∑ i : Fin n, w r i * B i k) ^ 2 :=
              hUdecomp (fun i => B i k)
    calc (∑ k : Fin m, ∑ i : Fin n, ∑ i' : Fin n, (-B i k) * U i i' * (-B i' k))
        = ∑ k : Fin m, ∑ r : Fin n, lam r * (∑ i : Fin n, w r i * B i k) ^ 2 :=
            Finset.sum_congr rfl fun k _ => hterm_k k
      _ = ∑ r : Fin n, ∑ k : Fin m, lam r * (∑ i : Fin n, w r i * B i k) ^ 2 :=
            Finset.sum_comm
      _ = ∑ r : Fin n, lam r * (∑ k : Fin m, (∑ i : Fin n, w r i * B i k) ^ 2) := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r : Fin n, lam r * (∑ i : Fin n, w r i ^ 2) := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact mul_le_mul_of_nonneg_left (contraction_transpose B hB (w r)) (hlam_nonneg r)
      _ = ∑ r : Fin n, lam r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hw_unit r, mul_one]
      _ = ∑ i : Fin n, U i i := hUtrace.symm
  have hX_term : (∑ k : Fin m, 2 * ∑ i : Fin n, ∑ j : Fin m, (-B i k) * X i j * delta k j) =
      -2 * ∑ i : Fin n, ∑ k : Fin m, X i k * B i k := by
    have hinner_k : ∀ k : Fin m,
        (∑ i : Fin n, ∑ j : Fin m, (-B i k) * X i j * delta k j) =
          -∑ i : Fin n, X i k * B i k := by
      intro k
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsingle : (∑ j : Fin m, (-B i k) * X i j * delta k j) = (-B i k) * X i k := by
        rw [Finset.sum_eq_single k]
        · dsimp [delta]; simp
        · intro j _ hjk; dsimp [delta]; simp [hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsingle]
      ring
    calc (∑ k : Fin m, 2 * ∑ i : Fin n, ∑ j : Fin m, (-B i k) * X i j * delta k j)
        = ∑ k : Fin m, 2 * (-∑ i : Fin n, X i k * B i k) :=
            Finset.sum_congr rfl fun k _ => by rw [hinner_k k]
      _ = ∑ k : Fin m, ∑ i : Fin n, (-2) * (X i k * B i k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, ∑ k : Fin m, (-2) * (X i k * B i k) := Finset.sum_comm
      _ = -2 * ∑ i : Fin n, ∑ k : Fin m, X i k * B i k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hV_term : (∑ k : Fin m, ∑ j : Fin m, ∑ j' : Fin m,
      delta k j * V j j' * delta k j') = ∑ k : Fin m, V k k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · dsimp [delta]; simp
      · intro j' _ hj'; dsimp [delta]; simp [hj']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro j _ hj
      refine Finset.sum_eq_zero fun j' _ => ?_
      dsimp [delta]; simp [hj]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hX_term, hV_term] at hsum
  linarith only [htr, hsum, hU_term]

private lemma nuclear_to_sdp {n m : ℕ} (X : OMA.S_mo_251568.Mat n m) (t : ℝ)
    (hX : OMA.S_mo_251568.nuclearLe n m X t) :
    ∃ (U : OMA.S_mo_251568.Mat n n) (V : OMA.S_mo_251568.Mat m m),
      OMA.S_mo_251568.blockPSD n m X U V ∧
      (∑ i : Fin n, U i i) + (∑ j : Fin m, V j j) ≤ 2 * t := by
  let A : Matrix (Fin m) (Fin m) ℝ := fun j₁ j₂ => ∑ i : Fin n, X i j₁ * X i j₂
  have hA : A.IsHermitian := by
    ext j₁ j₂
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm (X i j₂) (X i j₁)
  let e := hA.eigenvectorBasis
  let lam := hA.eigenvalues
  let v : Fin m → Fin m → ℝ := fun k j => (e k).ofLp j
  have hbasis := orthonormalBasis_coords e
  have hXv_norm : ∀ k : Fin m, (∑ i : Fin n, (∑ j : Fin m, X i j * v k j) ^ 2) = lam k := by
    intro k
    have hdecomp := symm_quadratic_decomp A hA (v k)
    have hdiag : ∀ s : Fin m, (∑ j : Fin m, (hA.eigenvectorBasis s).ofLp j * v k j) =
        if s = k then 1 else 0 := fun s => hbasis.1 s k
    have h1 : (∑ j₁ : Fin m, ∑ j₂ : Fin m, v k j₁ * A j₁ j₂ * v k j₂) = lam k := by
      rw [hdecomp]
      simp_rw [hdiag]
      simp [lam]
    have h2 : (∑ j₁ : Fin m, ∑ j₂ : Fin m, v k j₁ * A j₁ j₂ * v k j₂) =
        ∑ i : Fin n, (∑ j : Fin m, X i j * v k j) ^ 2 := by
      symm
      calc (∑ i : Fin n, (∑ j : Fin m, X i j * v k j) ^ 2)
          = ∑ i : Fin n, ∑ j₁ : Fin m, ∑ j₂ : Fin m, v k j₁ * (X i j₁ * X i j₂) * v k j₂ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
        _ = ∑ j₁ : Fin m, ∑ i : Fin n, ∑ j₂ : Fin m, v k j₁ * (X i j₁ * X i j₂) * v k j₂ :=
              Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i : Fin n, v k j₁ * (X i j₁ * X i j₂) * v k j₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, v k j₁ * (∑ i : Fin n, X i j₁ * X i j₂) * v k j₂ := by
              refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
    change (∑ i : Fin n, (∑ j : Fin m, X i j * v k j) ^ 2) = lam k
    rw [← h2, h1]
  have hlam_nonneg : ∀ k : Fin m, 0 ≤ lam k := by
    intro k
    rw [← hXv_norm k]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  let σ : Fin m → ℝ := fun k => Real.sqrt (lam k)
  have hσ_nonneg : ∀ k : Fin m, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k : Fin m, σ k ^ 2 = lam k := fun k => Real.sq_sqrt (hlam_nonneg k)
  let u : Fin m → Fin n → ℝ :=
    fun k i => if σ k = 0 then 0 else (σ k)⁻¹ * (∑ j : Fin m, X i j * v k j)
  have hXv_eq : ∀ k i, (∑ j : Fin m, X i j * v k j) = σ k * u k i := by
    intro k i
    dsimp [u]
    split_ifs with hk
    · have hlam0 : lam k = 0 := by rw [← hσ_sq k, hk]; norm_num
      have hsum0 : (∑ i' : Fin n, (∑ j : Fin m, X i' j * v k j) ^ 2) = 0 := by
        rw [hXv_norm k, hlam0]
      have hterm0 : (∑ j : Fin m, X i j * v k j) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg _) |>.mp hsum0 i (Finset.mem_univ i)
      rw [sq_eq_zero_iff.mp hterm0, hk, zero_mul]
    · field_simp
  have hu_ortho : ∀ k l : Fin m, σ k ≠ 0 → σ l ≠ 0 →
      (∑ i : Fin n, u k i * u l i) = if k = l then 1 else 0 := by
    intro k l hk hl
    have hu_eq : ∀ r i, u r i = (if σ r = 0 then 0 else (σ r)⁻¹ * (∑ j : Fin m, X i j * v r j)) :=
      fun _ _ => rfl
    have hkl_sum : (∑ i : Fin n, u k i * u l i) =
        (σ k)⁻¹ * (σ l)⁻¹ * (∑ j₁ : Fin m, v k j₁ * (∑ j₂ : Fin m, A j₁ j₂ * v l j₂)) := by
      have hk1 : ∀ i, u k i = (σ k)⁻¹ * (∑ j₁ : Fin m, X i j₁ * v k j₁) := fun i => by
        dsimp [u]; rw [if_neg hk]
      have hl1 : ∀ i, u l i = (σ l)⁻¹ * (∑ j₂ : Fin m, X i j₂ * v l j₂) := fun i => by
        dsimp [u]; rw [if_neg hl]
      simp_rw [hk1, hl1]
      symm
      calc (σ k)⁻¹ * (σ l)⁻¹ * (∑ j₁ : Fin m, v k j₁ * (∑ j₂ : Fin m, A j₁ j₂ * v l j₂))
          = (σ k)⁻¹ * (σ l)⁻¹ * (∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i : Fin n,
              v k j₁ * (X i j₁ * X i j₂) * v l j₂) := by
              congr 1
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              dsimp [A]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (σ k)⁻¹ * (σ l)⁻¹ * (∑ j₁ : Fin m, ∑ i : Fin n, ∑ j₂ : Fin m,
              v k j₁ * (X i j₁ * X i j₂) * v l j₂) := by
              congr 1
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = (σ k)⁻¹ * (σ l)⁻¹ * (∑ i : Fin n, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
              v k j₁ * (X i j₁ * X i j₂) * v l j₂) := by
              congr 1
              exact Finset.sum_comm
        _ = ∑ i : Fin n, ((σ k)⁻¹ * ∑ j₁ : Fin m, X i j₁ * v k j₁) *
              ((σ l)⁻¹ * ∑ j₂ : Fin m, X i j₂ * v l j₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              calc (σ k)⁻¹ * (σ l)⁻¹ * ∑ j₁ : Fin m, ∑ j₂ : Fin m, v k j₁ * (X i j₁ * X i j₂) * v l j₂
                  = (σ k)⁻¹ * (σ l)⁻¹ * ((∑ j₁ : Fin m, X i j₁ * v k j₁) * (∑ j₂ : Fin m, X i j₂ * v l j₂)) := by
                      congr 1
                      symm
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun j₁ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j₂ _ => by ring
                _ = ((σ k)⁻¹ * ∑ j₁ : Fin m, X i j₁ * v k j₁) *
                      ((σ l)⁻¹ * ∑ j₂ : Fin m, X i j₂ * v l j₂) := by ring
    have heig : ∀ j₁, (∑ j₂ : Fin m, A j₁ j₂ * v l j₂) = lam l * v l j₁ := by
      intro j₁
      have h := congrFun (hA.mulVec_eigenvectorBasis l) j₁
      exact h
    rw [hkl_sum]
    simp_rw [heig]
    have hdot : (∑ j₁ : Fin m, v k j₁ * (lam l * v l j₁)) = lam l * (if k = l then 1 else 0) := by
      calc (∑ j₁ : Fin m, v k j₁ * (lam l * v l j₁))
          = lam l * (∑ j₁ : Fin m, v k j₁ * v l j₁) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₁ _ => by ring
        _ = lam l * (if k = l then 1 else 0) := by rw [hbasis.1 k l]
    rw [hdot, ← hσ_sq l]
    split_ifs with hkl
    · subst hkl; field_simp
    · ring
  let U : OMA.S_mo_251568.Mat n n := fun i₁ i₂ => ∑ k : Fin m, σ k * u k i₁ * u k i₂
  let V : OMA.S_mo_251568.Mat m m := fun j₁ j₂ => ∑ k : Fin m, σ k * v k j₁ * v k j₂
  let B : OMA.S_mo_251568.Mat n m := fun i j => ∑ k : Fin m, u k i * v k j
  refine ⟨U, V, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i₁ i₂
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro j₁ j₂
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro x y
    let a : Fin m → ℝ := fun k => ∑ i : Fin n, x i * u k i
    let c : Fin m → ℝ := fun k => ∑ j : Fin m, v k j * y j
    have hUx : (∑ i : Fin n, ∑ i' : Fin n, x i * U i i' * x i') = ∑ k : Fin m, σ k * a k ^ 2 :=
      sum_rank1_quad σ u x
    have hVy : (∑ j : Fin m, ∑ j' : Fin m, y j * V j j' * y j') = ∑ k : Fin m, σ k * c k ^ 2 := by
      simpa [V, c, mul_comm] using sum_rank1_quad σ v y
    have hXy : (∑ i : Fin n, ∑ j : Fin m, x i * X i j * y j) = ∑ k : Fin m, σ k * a k * c k := by
      have hy : ∀ j : Fin m, y j = ∑ k : Fin m, c k * v k j := fun j => (hbasis.2 y j).symm
      calc (∑ i : Fin n, ∑ j : Fin m, x i * X i j * y j)
          = ∑ i : Fin n, x i * (∑ j : Fin m, X i j * (∑ k : Fin m, c k * v k j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hy j]; ring
        _ = ∑ i : Fin n, x i * (∑ k : Fin m, c k * (∑ j : Fin m, X i j * v k j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ k : Fin m, x i * (c k * (σ k * u k i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hXv_eq k i]
        _ = ∑ k : Fin m, σ k * a k * c k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              change ∑ i : Fin n, x i * (c k * (σ k * u k i)) = σ k * a k * c k
              calc (∑ i : Fin n, x i * (c k * (σ k * u k i)))
                  = (σ k * c k) * (∑ i : Fin n, x i * u k i) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => by ring
                _ = σ k * a k * c k := by dsimp [a]; ring
    rw [hUx, hVy, hXy]
    have hcomb : (∑ k : Fin m, σ k * a k ^ 2) + 2 * (∑ k : Fin m, σ k * a k * c k) +
        (∑ k : Fin m, σ k * c k ^ 2) = ∑ k : Fin m, σ k * (a k + c k) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcomb]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hσ_nonneg k) (sq_nonneg _)
  · have hB_contr : OMA.S_mo_251568.contraction n m B := by
      intro y
      let c : Fin m → ℝ := fun k => ∑ j : Fin m, v k j * y j
      have hBy : ∀ i : Fin n, (∑ j : Fin m, B i j * y j) = ∑ k : Fin m, u k i * c k := by
        intro i
        dsimp [B]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [c]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hy_norm : (∑ j : Fin m, y j ^ 2) = ∑ k : Fin m, c k ^ 2 := by
        have hy : ∀ j : Fin m, y j = ∑ k : Fin m, c k * v k j := fun j => (hbasis.2 y j).symm
        calc (∑ j : Fin m, y j ^ 2)
            = ∑ j : Fin m, y j * (∑ k : Fin m, c k * v k j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [sq]
                conv_lhs => rhs; rw [hy j]
          _ = ∑ k : Fin m, c k * (∑ j : Fin m, v k j * y j) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ k : Fin m, c k ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                change c k * c k = c k ^ 2
                ring
      simp_rw [hBy, hy_norm]
      calc (∑ i : Fin n, (∑ k : Fin m, u k i * c k) ^ 2)
          = ∑ k : Fin m, ∑ l : Fin m, c k * c l * (∑ i : Fin n, u k i * u l i) := by
              calc (∑ i : Fin n, (∑ k : Fin m, u k i * c k) ^ 2)
                  = ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, c k * c l * (u k i * u l i) := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [sq, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun l _ => by ring
                _ = ∑ k : Fin m, ∑ l : Fin m, c k * c l * (∑ i : Fin n, u k i * u l i) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k : Fin m, (if σ k = 0 then 0 else c k ^ 2) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : σ k = 0
              · rw [if_pos hk]
                refine Finset.sum_eq_zero fun l _ => ?_
                have hu0 : ∀ i, u k i = 0 := fun i => by dsimp [u]; rw [if_pos hk]
                simp [hu0]
              · rw [if_neg hk]
                have hinner : ∀ l : Fin m, c k * c l * (∑ i : Fin n, u k i * u l i) =
                    if l = k then c k ^ 2 else 0 := by
                  intro l
                  by_cases hl : σ l = 0
                  · have hu0 : ∀ i, u l i = 0 := fun i => by dsimp [u]; rw [if_pos hl]
                    have hne : l ≠ k := fun h => hk (h ▸ hl)
                    simp [hu0, hne]
                  · rw [hu_ortho k l hk hl]
                    by_cases hkl : l = k
                    · subst hkl; simp; ring
                    · simp [hkl, Ne.symm hkl]
                simp_rw [hinner]
                simp
        _ ≤ ∑ k : Fin m, c k ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact sq_nonneg _
              · exact le_rfl
    have hXB : (∑ i : Fin n, ∑ j : Fin m, X i j * B i j) = ∑ k : Fin m, σ k := by
      dsimp [B]
      calc (∑ i : Fin n, ∑ j : Fin m, X i j * ∑ k : Fin m, u k i * v k j)
          = ∑ i : Fin n, ∑ k : Fin m, u k i * (∑ j : Fin m, X i j * v k j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k : Fin m, σ k * (∑ i : Fin n, u k i * u k i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [hXv_eq k]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ k : Fin m, σ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : σ k = 0
              · simp [hk]
              · have hu1 := hu_ortho k k hk hk
                simp only [if_true] at hu1
                rw [hu1, mul_one]
    have htrU : (∑ i : Fin n, U i i) ≤ ∑ k : Fin m, σ k := by
      dsimp [U]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      have hfactor : (∑ i : Fin n, σ k * u k i * u k i) = σ k * (∑ i : Fin n, u k i * u k i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor]
      by_cases hk : σ k = 0
      · simp [hk]
      · have hu1 := hu_ortho k k hk hk
        simp only [if_true] at hu1
        rw [hu1, mul_one]
    have htrV : (∑ j : Fin m, V j j) = ∑ k : Fin m, σ k := by
      dsimp [V]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfactor : (∑ j : Fin m, σ k * v k j * v k j) = σ k * (∑ j : Fin m, v k j * v k j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      have hv1 := hbasis.1 k k
      simp only [if_true] at hv1
      change σ k * (∑ j : Fin m, v k j * v k j) = σ k
      rw [hv1, mul_one]
    have hσ_le : (∑ k : Fin m, σ k) ≤ t := by
      rw [← hXB]
      exact hX B hB_contr
    linarith

end OMA.P_mo_251568

theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  intro n m s t _hs
  constructor
  · rintro ⟨X, hmarg, hnuc⟩
    rcases OMA.P_mo_251568.nuclear_to_sdp X t hnuc with ⟨U, V, hpsd, htr⟩
    exact ⟨X, U, V, hmarg, hpsd, htr⟩
  · rintro ⟨X, U, V, hmarg, hpsd, htr⟩
    exact ⟨X, hmarg, OMA.P_mo_251568.sdp_to_nuclear X t U V hpsd htr⟩
