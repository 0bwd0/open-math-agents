import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2
import Mathlib

/-!
Proof of `TarskiExponentialFunctionProblem...R2.H2`

Every nonempty real zero set of an exponential polynomial contains a point that extends to a
nonsingular square exponential-polynomial system. We induct on the number of independent equations
`r` from `0` to `n`: if the vanishing ideal at `x` is not closed under the Schur-complement tangent
operators `L_k`, we adjoin an equation increasing the rank to `r + 1`; otherwise, 1-variable complex
analyticity along the complexified implicit manifold forces `p` to vanish identically on a real
neighborhood in the manifold, allowing us to adjoin a rational hyperplane `b * x_k - a = 0`.
-/

namespace TarskiR2H2

open Filter Metric Set Matrix
open scoped Topology BigOperators

abbrev P := List (ℤ × List (Bool × ℕ))

/-- Real evaluation matching the target statement. -/
noncomputable def valR (p : P) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
    let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
    if v.1 then Real.exp u else u).prod).sum

/-- Complex evaluation extending `valR`. -/
noncomputable def valC (p : P) {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (p.map fun t => (t.1 : ℂ) * (t.2.map fun v =>
    let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
    if v.1 then Complex.exp u else u).prod).sum

/-- Real vector embedded into complex space. -/
def ofRealVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

lemma valC_ofReal (p : P) {n : ℕ} (x : Fin n → ℝ) :
    valC p (ofRealVec x) = (valR p x : ℂ) := by
  unfold valC valR ofRealVec
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    rw [ih]
    congr 2
    induction t.2 with
    | nil => simp
    | cons v vs ihv =>
      simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul]
      rw [ihv]
      congr 1
      split_ifs with h1 h2 h2
      · simp [Complex.ofReal_exp]
      · simp
      · rfl
      · simp

/-- Algebraic operations on exponential polynomials. -/
def pZero : P := []
def pConst (c : ℤ) : P := [(c, [])]
def pVar (k : ℕ) : P := [(1, [(false, k)])]
def pAdd (p q : P) : P := p ++ q
def pNeg (p : P) : P := p.map fun t => (-t.1, t.2)
def pSub (p q : P) : P := pAdd p (pNeg q)
def pMul (p q : P) : P :=
  p.flatMap fun t₁ => q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)
def pScale (c : ℤ) (p : P) : P := p.map fun t => (c * t.1, t.2)
def pSum (l : List P) : P := l.foldr pAdd pZero
def pFinSum {m : ℕ} (f : Fin m → P) : P := pSum (List.ofFn f)

/-- Symbolic determinant via Laplace expansion along row 0. -/
def pDet : {m : ℕ} → Matrix (Fin m) (Fin m) P → P
  | 0, _ => pConst 1
  | _ + 1, M =>
    pFinSum fun j =>
      pScale ((-1 : ℤ) ^ j.val) (pMul (M 0 j) (pDet (M.submatrix Fin.succ j.succAbove)))

lemma valC_pZero {n : ℕ} (z : Fin n → ℂ) : valC pZero z = 0 := by
  simp [valC, pZero]

lemma valC_pConst (c : ℤ) {n : ℕ} (z : Fin n → ℂ) : valC (pConst c) z = (c : ℂ) := by
  simp [valC, pConst]

lemma valC_pVar (k : ℕ) {n : ℕ} (z : Fin n → ℂ) :
    valC (pVar k) z = if h : k < n then z ⟨k, h⟩ else 0 := by
  simp [valC, pVar]

lemma valC_pAdd (p q : P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pAdd p q) z = valC p z + valC q z := by
  simp [valC, pAdd, List.map_append, List.sum_append]

lemma valC_pNeg (p : P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pNeg p) z = -valC p z := by
  induction p with
  | nil => simp [valC, pNeg]
  | cons t ts ih =>
    simp only [pNeg, List.map_cons, valC, List.sum_cons] at ih ⊢
    push_cast
    rw [ih]
    ring

lemma valC_pSub (p q : P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pSub p q) z = valC p z - valC q z := by
  rw [pSub, valC_pAdd, valC_pNeg, sub_eq_add_neg]

lemma valC_pScale (c : ℤ) (p : P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pScale c p) z = (c : ℂ) * valC p z := by
  induction p with
  | nil => simp [valC, pScale]
  | cons t ts ih =>
    simp only [pScale, List.map_cons, valC, List.sum_cons] at ih ⊢
    push_cast
    rw [ih]
    ring

lemma valC_pMul (p q : P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pMul p q) z = valC p z * valC q z := by
  induction p with
  | nil => simp [valC, pMul]
  | cons t ts ih =>
    simp only [pMul, List.flatMap_cons, valC, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hterm :
        ((q.map fun t₂ => (t.1 * t₂.1, t.2 ++ t₂.2)).map fun s =>
          (s.1 : ℂ) * (s.2.map fun v =>
            let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
            if v.1 then Complex.exp u else u).prod).sum =
        ((t.1 : ℂ) * (t.2.map fun v =>
          let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
          if v.1 then Complex.exp u else u).prod) *
        (q.map fun t₂ => (t₂.1 : ℂ) * (t₂.2.map fun v =>
          let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
          if v.1 then Complex.exp u else u).prod).sum := by
      clear ih
      induction q with
      | nil => simp
      | cons s ss ihq =>
        simp only [List.map_cons, List.sum_cons, List.map_append, List.prod_append] at ihq ⊢
        push_cast
        rw [ihq]
        ring
    rw [hterm]
    ring

lemma valC_pSum (l : List P) {n : ℕ} (z : Fin n → ℂ) :
    valC (pSum l) z = (l.map fun p => valC p z).sum := by
  induction l with
  | nil => exact valC_pZero z
  | cons p ps ih =>
    change valC (pAdd p (pSum ps)) z = valC p z + (ps.map fun p => valC p z).sum
    rw [valC_pAdd, ih]

lemma valC_pFinSum {m n : ℕ} (f : Fin m → P) (z : Fin n → ℂ) :
    valC (pFinSum f) z = ∑ i : Fin m, valC (f i) z := by
  rw [pFinSum, valC_pSum, List.map_ofFn, List.sum_ofFn]
  rfl

lemma valC_pDet {m n : ℕ} (M : Matrix (Fin m) (Fin m) P) (z : Fin n → ℂ) :
    valC (pDet M) z = (Matrix.of fun i j => valC (M i j) z).det := by
  induction m with
  | zero =>
    simp [pDet, valC_pConst]
  | succ m ih =>
    rw [pDet, valC_pFinSum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [valC_pScale, valC_pMul, ih]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
    rfl

lemma valR_pConst (c : ℤ) {n : ℕ} (x : Fin n → ℝ) : valR (pConst c) x = (c : ℝ) := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pConst]
  simp

lemma valR_pVar (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    valR (pVar k) x = if h : k < n then x ⟨k, h⟩ else 0 := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pVar]
  split_ifs <;> simp [ofRealVec]

lemma valR_pAdd (p q : P) {n : ℕ} (x : Fin n → ℝ) :
    valR (pAdd p q) x = valR p x + valR q x := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pAdd, valC_ofReal, valC_ofReal, Complex.ofReal_add]

lemma valR_pSub (p q : P) {n : ℕ} (x : Fin n → ℝ) :
    valR (pSub p q) x = valR p x - valR q x := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pSub, valC_ofReal, valC_ofReal, Complex.ofReal_sub]

lemma valR_pMul (p q : P) {n : ℕ} (x : Fin n → ℝ) :
    valR (pMul p q) x = valR p x * valR q x := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pMul, valC_ofReal, valC_ofReal, Complex.ofReal_mul]

lemma valR_pScale (c : ℤ) (p : P) {n : ℕ} (x : Fin n → ℝ) :
    valR (pScale c p) x = (c : ℝ) * valR p x := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pScale, valC_ofReal]
  simp

lemma valR_pDet {m n : ℕ} (M : Matrix (Fin m) (Fin m) P) (x : Fin n → ℝ) :
    valR (pDet M) x = (Matrix.of fun i j => valR (M i j) x).det := by
  apply Complex.ofReal_injective
  rw [← valC_ofReal, valC_pDet]
  have hmap : (Matrix.of fun i j => valC (M i j) (ofRealVec x)) =
      (algebraMap ℝ ℂ).mapMatrix (Matrix.of fun i j => valR (M i j) x) := by
    ext i j
    simp [valC_ofReal]
  rw [hmap]
  exact (RingHom.map_det (algebraMap ℝ ℂ) (Matrix.of fun i j => valR (M i j) x)).symm

/-- Symbolic partial derivative of a factor list with respect to coordinate `k`. -/
def pDerivList (k : ℕ) : List (Bool × ℕ) → List (List (Bool × ℕ))
  | [] => []
  | v :: vs =>
    (if v.2 = k then [if v.1 then v :: vs else vs] else []) ++
    (pDerivList k vs).map (fun r => v :: r)

/-- Symbolic partial derivative of an exponential polynomial with respect to coordinate `k`. -/
def pDeriv (k : ℕ) (p : P) : P :=
  p.flatMap fun t => (pDerivList k t.2).map fun L => (t.1, L)

/-- Unified evaluation over `𝕜 = ℝ` or `𝕜 = ℂ` parameterized by an exponential map. -/
def valK {𝕜 : Type*} [CommRing 𝕜] (expF : 𝕜 → 𝕜) (p : P) {n : ℕ} (z : Fin n → 𝕜) : 𝕜 :=
  (p.map fun t => (t.1 : 𝕜) * (t.2.map fun v =>
    let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
    if v.1 then expF u else u).prod).sum

def monValK {𝕜 : Type*} [CommRing 𝕜] (expF : 𝕜 → 𝕜) (L : List (Bool × ℕ)) {n : ℕ}
    (z : Fin n → 𝕜) : 𝕜 :=
  (L.map fun v =>
    let u := if h : v.2 < n then z ⟨v.2, h⟩ else 0
    if v.1 then expF u else u).prod

lemma valK_real (p : P) {n : ℕ} (x : Fin n → ℝ) : valK Real.exp p x = valR p x := rfl
lemma valK_complex (p : P) {n : ℕ} (z : Fin n → ℂ) : valK Complex.exp p z = valC p z := rfl

lemma hasStrictFDerivAt_monValK {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (expF : 𝕜 → 𝕜) (hexp : ∀ a : 𝕜, HasStrictDerivAt expF (expF a) a)
    (L : List (Bool × ℕ)) {n : ℕ} (z : Fin n → 𝕜) :
    HasStrictFDerivAt (fun w : Fin n → 𝕜 => monValK expF L w)
      (∑ j : Fin n,
        (((pDerivList j.val L).map (fun M => monValK expF M z)).sum) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) j) z := by
  induction L with
  | nil =>
    have h0 : (∑ j : Fin n,
        (((pDerivList j.val []).map (fun M => monValK expF M z)).sum) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) j) = 0 := by
      ext w; simp [pDerivList]
    rw [h0]
    simpa [monValK] using hasStrictFDerivAt_const (1 : 𝕜) z
  | cons v vs ih =>
    let f : (Fin n → 𝕜) → 𝕜 := fun w =>
      let u := if h : v.2 < n then w ⟨v.2, h⟩ else 0
      if v.1 then expF u else u
    let df : (Fin n → 𝕜) →L[𝕜] 𝕜 :=
      if h : v.2 < n then
        (if v.1 then expF (z ⟨v.2, h⟩) else 1) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) ⟨v.2, h⟩
      else 0
    have hf : HasStrictFDerivAt f df z := by
      by_cases hv : v.2 < n
      · have hproj : HasStrictFDerivAt (fun w : Fin n → 𝕜 => w ⟨v.2, hv⟩)
            (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) ⟨v.2, hv⟩) z :=
          (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) ⟨v.2, hv⟩).hasStrictFDerivAt
        cases hb : v.1
        · simp only [f, df, dif_pos hv, hb, Bool.false_eq_true, ↓reduceIte, one_smul]
          exact hproj
        · simp only [f, df, dif_pos hv, hb, ↓reduceIte]
          exact (hexp (z ⟨v.2, hv⟩)).comp_hasStrictFDerivAt z hproj
      · simp only [f, df, dif_neg hv]
        exact hasStrictFDerivAt_const (if v.1 then expF 0 else 0) z
    have hmul := hf.mul ih
    have heq_fn : (fun w => monValK expF (v :: vs) w) = fun w => f w * monValK expF vs w := by
      ext w
      simp [monValK, f]
    rw [heq_fn]
    refine hmul.congr_fderiv ?_
    symm
    ext w
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, smul_eq_mul, pDerivList, List.map_append, List.sum_append, List.map_map]
    have hpart2 :
        ∑ j : Fin n,
          ((List.map (fun x => monValK expF (v :: x) z) (pDerivList j.val vs)).sum) * w j =
        f z * ∑ j : Fin n,
          ((List.map (fun x => monValK expF x z) (pDerivList j.val vs)).sum) * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hmap :
          (List.map (fun x => monValK expF (v :: x) z) (pDerivList j.val vs)).sum =
          f z * (List.map (fun x => monValK expF x z) (pDerivList j.val vs)).sum := by
        induction pDerivList j.val vs with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, monValK, List.prod_cons] at iha ⊢
          rw [iha]
          ring
      rw [hmap, mul_assoc]
    have hpart1 :
        ∑ j : Fin n,
          ((List.map (fun M => monValK expF M z)
            (if v.2 = j.val then [if v.1 then v :: vs else vs] else [])).sum) * w j =
        monValK expF vs z * df w := by
      by_cases hv : v.2 < n
      · let j₀ : Fin n := ⟨v.2, hv⟩
        rw [Finset.sum_eq_single j₀]
        · simp only [j₀, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, df, dif_pos hv, _root_.smul_apply, ContinuousLinearMap.proj_apply,
            smul_eq_mul]
          cases hb : v.1
          · simp [mul_comm]
          · simp only [hb, ↓reduceIte, monValK, List.map_cons, List.prod_cons, dif_pos hv]
            ring
        · intro j _ hne
          have hne' : v.2 ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [df, dif_neg hv, _root_.zero_apply, mul_zero]
        apply Finset.sum_eq_zero
        intro j _
        have hne : v.2 ≠ j.val := by omega
        simp [hne]
    simp_rw [add_mul, Finset.sum_add_distrib]
    dsimp only [Function.comp_def]
    rw [hpart1, hpart2]
    ring

lemma hasStrictFDerivAt_valK {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (expF : 𝕜 → 𝕜) (hexp : ∀ a : 𝕜, HasStrictDerivAt expF (expF a) a)
    (p : P) {n : ℕ} (z : Fin n → 𝕜) :
    HasStrictFDerivAt (fun w : Fin n → 𝕜 => valK expF p w)
      (∑ j : Fin n, valK expF (pDeriv j.val p) z •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) j) z := by
  induction p with
  | nil =>
    have h0 : (∑ j : Fin n,
        valK expF (pDeriv j.val []) z •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) j) = 0 := by
      ext w; simp [pDeriv, valK]
    rw [h0]
    simpa [valK] using hasStrictFDerivAt_const (0 : 𝕜) z
  | cons t ts ih =>
    have hm := (hasStrictFDerivAt_monValK expF hexp t.2 z).const_mul (t.1 : 𝕜)
    have hadd := hm.add ih
    have heq_fn : (fun w : Fin n → 𝕜 => valK expF (t :: ts) w) =
        fun w : Fin n → 𝕜 => (t.1 : 𝕜) * monValK expF t.2 w + valK expF ts w := by
      ext w
      simp [valK, monValK]
    rw [heq_fn]
    refine hadd.congr_fderiv ?_
    symm
    ext w
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, smul_eq_mul, pDeriv, List.flatMap_cons, valK, List.map_append,
      List.sum_append]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hmap :
        (List.map (fun s : ℤ × List (Bool × ℕ) => (s.1 : 𝕜) * monValK expF s.2 z)
          ((pDerivList j.val t.2).map fun L => (t.1, L))).sum =
        (t.1 : 𝕜) * ((pDerivList j.val t.2).map fun M => monValK expF M z).sum := by
      induction pDerivList j.val t.2 with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons] at iha ⊢
        rw [iha]
        ring
    simpa only [monValK, mul_assoc] using congrArg (· * w j) hmap

lemma hasStrictFDerivAt_valR (p : P) {n : ℕ} (x : Fin n → ℝ) :
    HasStrictFDerivAt (fun w : Fin n → ℝ => valR p w)
      (∑ j : Fin n, valR (pDeriv j.val p) x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
  hasStrictFDerivAt_valK Real.exp Real.hasStrictDerivAt_exp p x

lemma hasStrictFDerivAt_valC (p : P) {n : ℕ} (z : Fin n → ℂ) :
    HasStrictFDerivAt (fun w : Fin n → ℂ => valC p w)
      (∑ j : Fin n, valC (pDeriv j.val p) z •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) z :=
  hasStrictFDerivAt_valK Complex.exp Complex.hasStrictDerivAt_exp p z

/-- Coordinate splitting via `e : Fin r ⊕ Fin m ≃ Fin n`. -/
def merge {𝕜 : Type*} {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n)
    (u : Fin r → 𝕜) (v : Fin m → 𝕜) : Fin n → 𝕜 :=
  fun i => (e.symm i).elim u v

lemma merge_inl {𝕜 : Type*} {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n)
    (u : Fin r → 𝕜) (v : Fin m → 𝕜) (i : Fin r) :
    merge e u v (e (Sum.inl i)) = u i := by
  simp [merge]

lemma merge_inr {𝕜 : Type*} {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n)
    (u : Fin r → 𝕜) (v : Fin m → 𝕜) (j : Fin m) :
    merge e u v (e (Sum.inr j)) = v j := by
  simp [merge]

lemma merge_ofReal {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n)
    (u : Fin r → ℝ) (v : Fin m → ℝ) :
    merge e (ofRealVec u) (ofRealVec v) = ofRealVec (merge e u v) := by
  ext i
  unfold merge ofRealVec
  cases h : e.symm i <;> simp [h]

/-- `merge` as a continuous linear map from the product space. -/
def mergeCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) :
    ((Fin r → 𝕜) × (Fin m → 𝕜)) →L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearMap.pi fun i =>
    match e.symm i with
    | Sum.inl j => (ContinuousLinearMap.proj (R := 𝕜) j).comp (ContinuousLinearMap.fst 𝕜 _ _)
    | Sum.inr k => (ContinuousLinearMap.proj (R := 𝕜) k).comp (ContinuousLinearMap.snd 𝕜 _ _)

lemma mergeCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] {n r m : ℕ}
    (e : Fin r ⊕ Fin m ≃ Fin n) (uv : (Fin r → 𝕜) × (Fin m → 𝕜)) :
    mergeCLM 𝕜 e uv = merge e uv.1 uv.2 := by
  ext i
  simp only [mergeCLM, merge, ContinuousLinearMap.pi_apply]
  cases e.symm i <;> rfl

/-- Block-triangular derivative linear map `(du, dv) ↦ (A *ᵥ du + B *ᵥ dv, dv)`. -/
def blockCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin m) 𝕜) :
    ((Fin r → 𝕜) × (Fin m → 𝕜)) →L[𝕜] ((Fin r → 𝕜) × (Fin m → 𝕜)) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i =>
      (∑ j : Fin r, A i j • (ContinuousLinearMap.proj (R := 𝕜) j).comp
        (ContinuousLinearMap.fst 𝕜 _ _)) +
      (∑ k : Fin m, B i k • (ContinuousLinearMap.proj (R := 𝕜) k).comp
        (ContinuousLinearMap.snd 𝕜 _ _)))
    (ContinuousLinearMap.snd 𝕜 _ _)

lemma blockCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin m) 𝕜)
    (uv : (Fin r → 𝕜) × (Fin m → 𝕜)) :
    blockCLM 𝕜 A B uv = (A *ᵥ uv.1 + B *ᵥ uv.2, uv.2) := by
  apply Prod.ext
  · ext i
    simp [blockCLM, Matrix.mulVec, dotProduct]
  · rfl

/-- When `A.det ≠ 0`, `blockCLM 𝕜 A B` upgrades to a `ContinuousLinearEquiv`. -/
noncomputable def blockCLE {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin m) 𝕜) (hA : A.det ≠ 0) :
    ((Fin r → 𝕜) × (Fin m → 𝕜)) ≃L[𝕜] ((Fin r → 𝕜) × (Fin m → 𝕜)) :=
  let fwd := blockCLM 𝕜 A B
  let invMap := blockCLM 𝕜 A⁻¹ (-(A⁻¹ * B))
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := invMap
    continuous_toFun := fwd.continuous
    continuous_invFun := invMap.continuous
    left_inv := fun uv => by
      simp only [fwd, invMap, blockCLM_apply]
      apply Prod.ext
      · simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit,
          Matrix.one_mulVec, Matrix.neg_mulVec, add_assoc]
        abel
      · rfl
    right_inv := fun uv => by
      simp only [fwd, invMap, blockCLM_apply]
      apply Prod.ext
      · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit,
          Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit, Matrix.one_mul]
        abel
      · rfl }

lemma blockCLE_toCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin m) 𝕜) (hA : A.det ≠ 0) :
    ((blockCLE A B hA : ((Fin r → 𝕜) × (Fin m → 𝕜)) ≃L[𝕜] ((Fin r → 𝕜) × (Fin m → 𝕜))) :
      ((Fin r → 𝕜) × (Fin m → 𝕜)) →L[𝕜] ((Fin r → 𝕜) × (Fin m → 𝕜))) = blockCLM 𝕜 A B := by
  ext uv <;> rfl

lemma blockCLE_symm_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) 𝕜) (B : Matrix (Fin r) (Fin m) 𝕜) (hA : A.det ≠ 0)
    (dw : Fin m → 𝕜) :
    (blockCLE A B hA).symm (0, dw) = (-(A⁻¹ * B) *ᵥ dw, dw) := by
  change blockCLM 𝕜 A⁻¹ (-(A⁻¹ * B)) (0, dw) = _
  simp [blockCLM_apply]

/-- Derivative of `uv ↦ (fun i => valK expF (f i) (merge e uv.1 uv.2), uv.2)`. -/
lemma hasStrictFDerivAt_squareMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (expF : 𝕜 → 𝕜) (hexp : ∀ a : 𝕜, HasStrictDerivAt expF (expF a) a)
    {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P)
    (uv : (Fin r → 𝕜) × (Fin m → 𝕜)) :
    let A : Matrix (Fin r) (Fin r) 𝕜 :=
      Matrix.of fun i j => valK expF (pDeriv (e (Sum.inl j)).val (f i)) (merge e uv.1 uv.2)
    let B : Matrix (Fin r) (Fin m) 𝕜 :=
      Matrix.of fun i k => valK expF (pDeriv (e (Sum.inr k)).val (f i)) (merge e uv.1 uv.2)
    HasStrictFDerivAt
      (fun p : (Fin r → 𝕜) × (Fin m → 𝕜) => (fun i => valK expF (f i) (merge e p.1 p.2), p.2))
      (blockCLM 𝕜 A B) uv := by
  intro A B
  have hfst : HasStrictFDerivAt
      (fun p : (Fin r → 𝕜) × (Fin m → 𝕜) => fun i => valK expF (f i) (merge e p.1 p.2))
      (ContinuousLinearMap.pi fun i =>
        (∑ j : Fin r, A i j • (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin r => 𝕜) j).comp
          (ContinuousLinearMap.fst 𝕜 (Fin r → 𝕜) (Fin m → 𝕜))) +
        (∑ k : Fin m, B i k • (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m => 𝕜) k).comp
          (ContinuousLinearMap.snd 𝕜 (Fin r → 𝕜) (Fin m → 𝕜)))) uv := by
    rw [hasStrictFDerivAt_pi]
    intro i
    have hval := hasStrictFDerivAt_valK expF hexp (f i) (merge e uv.1 uv.2)
    rw [← mergeCLM_apply 𝕜 e uv] at hval
    have hcomp := hval.comp uv (mergeCLM 𝕜 e).hasStrictFDerivAt
    have heq : (fun p : (Fin r → 𝕜) × (Fin m → 𝕜) => valK expF (f i) (merge e p.1 p.2)) =
        (fun w => valK expF (f i) w) ∘ (mergeCLM 𝕜 e) := by
      ext p; simp [mergeCLM_apply]
    rw [heq]
    refine hcomp.congr_fderiv ?_
    symm
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mergeCLM_apply]
    rw [← Fintype.sum_equiv e (fun s =>
      valK expF (pDeriv (e s).val (f i)) (merge e uv.1 uv.2) * merge e du dv (e s))
      (fun l => valK expF (pDeriv l.val (f i)) (merge e uv.1 uv.2) * merge e du dv l)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    simp [A, B, merge_inl, merge_inr]
  exact hfst.prodMk (ContinuousLinearMap.snd 𝕜 (Fin r → 𝕜) (Fin m → 𝕜)).hasStrictFDerivAt

/-- Moving coordinate `k : Fin m` from the free block to the end of the dependent block. -/
def moveCoord {n r m : ℕ} (e : Fin r ⊕ Fin (m + 1) ≃ Fin n) (k : Fin (m + 1)) :
    Fin (r + 1) ⊕ Fin m ≃ Fin n :=
  let swapK : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (0 : Fin (m + 1)) k
  let e1 : Fin (r + 1) ⊕ Fin m ≃ Fin r ⊕ Fin (m + 1) :=
    { toFun := fun x => match x with
        | Sum.inl i => Fin.lastCases (Sum.inr k) (fun j => Sum.inl j) i
        | Sum.inr j => Sum.inr (swapK j.succ)
      invFun := fun y => match y with
        | Sum.inl j => Sum.inl j.castSucc
        | Sum.inr i => Fin.cases (Sum.inl (Fin.last r)) (fun j => Sum.inr j) (swapK i)
      left_inv := fun x => by
        cases x with
        | inl i =>
          refine Fin.lastCases ?_ ?_ i
          · simp [swapK]
          · intro j; simp
        | inr j =>
          simp [swapK]
      right_inv := fun y => by
        cases y with
        | inl j => simp
        | inr i =>
          dsimp only
          have hs : swapK (swapK i) = i := Equiv.swap_apply_self _ _ _
          cases hq : swapK i using Fin.cases with
          | zero =>
            simp only [Fin.cases_zero, Fin.lastCases_last]
            rw [hq, Equiv.swap_apply_left 0 k] at hs
            exact congrArg Sum.inr hs
          | succ j =>
            simp only [Fin.cases_succ]
            rw [hq] at hs
            exact congrArg Sum.inr hs }
  e1.trans e

lemma moveCoord_inl_castSucc {n r m : ℕ} (e : Fin r ⊕ Fin (m + 1) ≃ Fin n)
    (k : Fin (m + 1)) (j : Fin r) :
    moveCoord e k (Sum.inl j.castSucc) = e (Sum.inl j) := by
  simp [moveCoord]

lemma moveCoord_inl_last {n r m : ℕ} (e : Fin r ⊕ Fin (m + 1) ≃ Fin n)
    (k : Fin (m + 1)) :
    moveCoord e k (Sum.inl (Fin.last r)) = e (Sum.inr k) := by
  simp [moveCoord]

/-- Bordered `(r + 1) × (r + 1)` Jacobian matrix for `f` extended by `h` along column `k`. -/
def borderMat {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P)
    (k : Fin m) (h : P) : Matrix (Fin (r + 1)) (Fin (r + 1)) P :=
  Matrix.of fun i j =>
    let rowPoly : P := Fin.lastCases h f i
    let colIdx : Fin n := Fin.lastCases (e (Sum.inr k)) (fun j' => e (Sum.inl j')) j
    pDeriv colIdx.val rowPoly

/-- Tangent differential operator `L_k(h) = det(borderMat e f k h)`. -/
def tangentOp {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P)
    (k : Fin m) (h : P) : P :=
  pDet (borderMat e f k h)

/-- Base determinant `Δ = det(J_dep)`. -/
def baseDet {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P) : P :=
  pDet (Matrix.of fun i j : Fin r => pDeriv (e (Sum.inl j)).val (f i))

/-- Schur complement identity for `borderMat`. -/
lemma valC_tangentOp_eq_schur {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P)
    (k : Fin m) (h : P) (z : Fin n → ℂ)
    (hdet : (Matrix.of fun i j : Fin r => valC (pDeriv (e (Sum.inl j)).val (f i)) z).det ≠ 0) :
    let A : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun i j => valC (pDeriv (e (Sum.inl j)).val (f i)) z
    let b : Fin r → ℂ := fun i => valC (pDeriv (e (Sum.inr k)).val (f i)) z
    let c : Fin r → ℂ := fun j => valC (pDeriv (e (Sum.inl j)).val h) z
    let d : ℂ := valC (pDeriv (e (Sum.inr k)).val h) z
    valC (tangentOp e f k h) z = A.det * (d - ∑ j : Fin r, c j * (A⁻¹ *ᵥ b) j) := by
  intro A b c d
  rw [tangentOp, valC_pDet]
  let eqv : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  let B : Matrix (Fin r) (Fin 1) ℂ := Matrix.of fun i _ => b i
  let C : Matrix (Fin 1) (Fin r) ℂ := Matrix.of fun _ j => c j
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => d
  have hcast : ∀ j : Fin r, Fin.castAdd 1 j = j.castSucc := fun _ => rfl
  have hlast : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (by simp)
  have hsub : (Matrix.of fun i j : Fin (r + 1) => valC (borderMat e f k h i j) z).submatrix
      eqv eqv = Matrix.fromBlocks A B C D := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [eqv, borderMat, A, finSumFinEquiv_apply_left, hcast]
      | inr j =>
        fin_cases j
        simp [eqv, borderMat, B, b, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hcast, hlast]
    | inr i =>
      fin_cases i
      cases y with
      | inl j =>
        simp [eqv, borderMat, C, c, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hcast, hlast]
      | inr j =>
        fin_cases j
        simp [eqv, borderMat, D, d, finSumFinEquiv_apply_right, hlast]
  have hdet_eq : (Matrix.of fun i j : Fin (r + 1) => valC (borderMat e f k h i j) z).det =
      (Matrix.fromBlocks A B C D).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  have : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.det_fromBlocks₁₁ A B C D]
  congr 1
  rw [Matrix.det_fin_one]
  simp only [Matrix.sub_apply, D, Matrix.of_apply, Matrix.mul_apply, C, B]
  congr 1
  have hinv : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
  rw [hinv]
  calc
    ∑ x : Fin r, (∑ j : Fin r, c j * A⁻¹ j x) * b x
      = ∑ x : Fin r, ∑ j : Fin r, c j * (A⁻¹ j x * b x) := by
          apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j : Fin r, ∑ x : Fin r, c j * (A⁻¹ j x * b x) := Finset.sum_comm
    _ = ∑ j : Fin r, c j * (A⁻¹ *ᵥ b) j := by
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.mul_sum]
          rfl

/-- Quotient-rule step polynomial for differentiating `h / Δ^s` along coordinate `k`. -/
def stepL {n r m : ℕ} (e : Fin r ⊕ Fin m ≃ Fin n) (f : Fin r → P)
    (k : Fin m) (h : P) (s : ℕ) : P :=
  pSub (pMul (baseDet e f) (tangentOp e f k h))
    (pMul (pScale (s : ℤ) h) (tangentOp e f k (baseDet e f)))

/-- Inductive invariant: `r` equations with invertible `r × r` Jacobian minor at a common zero. -/
def Good (p : P) (n r : ℕ) (_hr : r ≤ n) : Prop :=
  ∃ (f : Fin r → P) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) (x : Fin n → ℝ),
    valR p x = 0 ∧ (∀ i : Fin r, valR (f i) x = 0) ∧
    (Matrix.of fun i j : Fin r => valR (pDeriv (e (Sum.inl j)).val (f i)) x).det ≠ 0

/-- Induction step from `r` equations to `r + 1` equations whenever `r < n`. -/
lemma good_step (p : P) (n r : ℕ) (hr : r < n) (hgood : Good p n r hr.le) :
    Good p n (r + 1) hr := by
  classical
  obtain ⟨f, e, x, hpx, hfx, hdetR⟩ := hgood
  have hsub_eq : n - r = (n - (r + 1)) + 1 := by omega
  let m : ℕ := n - (r + 1)
  let e1 : Fin r ⊕ Fin (m + 1) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) (finCongr hsub_eq.symm)).trans e
  have he1_inl : ∀ j : Fin r, e1 (Sum.inl j) = e (Sum.inl j) := fun j => rfl
  have hdetR1 : (Matrix.of fun i j : Fin r => valR (pDeriv (e1 (Sum.inl j)).val (f i)) x).det ≠ 0 := by
    simpa only [he1_inl] using hdetR
  -- Case A: some polynomial vanishing at x has nonzero tangent derivative.
  by_cases hA : ∃ (h : P) (k : Fin (m + 1)), valR h x = 0 ∧ valR (tangentOp e1 f k h) x ≠ 0
  · obtain ⟨h, k, hhx, htan⟩ := hA
    let f' : Fin (r + 1) → P := Fin.snoc f h
    let e' : Fin (r + 1) ⊕ Fin (n - (r + 1)) ≃ Fin n := moveCoord e1 k
    refine ⟨f', e', x, hpx, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [f'] using hhx
      · intro j; simpa [f'] using hfx j
    · have hmat : (Matrix.of fun i j : Fin (r + 1) =>
          valR (pDeriv (e' (Sum.inl j)).val (f' i)) x) =
          (Matrix.of fun i j : Fin (r + 1) => valR (borderMat e1 f k h i j) x) := by
        ext i j
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · simp [f', e', borderMat, moveCoord_inl_last]
        · intro j'; simp [f', e', borderMat, moveCoord_inl_castSucc]
        · intro i'; simp [f', e', borderMat, moveCoord_inl_last]
        · intro i' j'; simp [f', e', borderMat, moveCoord_inl_castSucc]
      rw [hmat, ← valR_pDet]
      exact htan
  -- Case B: the vanishing ideal at x is closed under all tangent operators.
  push Not at hA
  let u₀ : Fin r → ℝ := fun i => x (e1 (Sum.inl i))
  let v₀ : Fin (m + 1) → ℝ := fun j => x (e1 (Sum.inr j))
  have hx_merge : merge e1 u₀ v₀ = x := by
    ext l
    unfold merge u₀ v₀
    cases h : e1.symm l with
    | inl i =>
      simp only [Sum.elim_inl]
      have : e1 (Sum.inl i) = l := by rw [← h, Equiv.apply_symm_apply]
      rw [this]
    | inr j =>
      simp only [Sum.elim_inr]
      have : e1 (Sum.inr j) = l := by rw [← h, Equiv.apply_symm_apply]
      rw [this]
  let G_R : (Fin r → ℝ) × (Fin (m + 1) → ℝ) → (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
    fun uv => (fun i => valR (f i) (merge e1 uv.1 uv.2), uv.2)
  let G_C : (Fin r → ℂ) × (Fin (m + 1) → ℂ) → (Fin r → ℂ) × (Fin (m + 1) → ℂ) :=
    fun uv => (fun i => valC (f i) (merge e1 uv.1 uv.2), uv.2)
  let AR (uv : (Fin r → ℝ) × (Fin (m + 1) → ℝ)) : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => valR (pDeriv (e1 (Sum.inl j)).val (f i)) (merge e1 uv.1 uv.2)
  let BR (uv : (Fin r → ℝ) × (Fin (m + 1) → ℝ)) : Matrix (Fin r) (Fin (m + 1)) ℝ :=
    Matrix.of fun i k => valR (pDeriv (e1 (Sum.inr k)).val (f i)) (merge e1 uv.1 uv.2)
  let AC (uv : (Fin r → ℂ) × (Fin (m + 1) → ℂ)) : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j => valC (pDeriv (e1 (Sum.inl j)).val (f i)) (merge e1 uv.1 uv.2)
  let BC (uv : (Fin r → ℂ) × (Fin (m + 1) → ℂ)) : Matrix (Fin r) (Fin (m + 1)) ℂ :=
    Matrix.of fun i k => valC (pDeriv (e1 (Sum.inr k)).val (f i)) (merge e1 uv.1 uv.2)
  have hdetR0 : (AR (u₀, v₀)).det ≠ 0 := by simpa only [AR, hx_merge] using hdetR1
  have hdetC0 : (AC (ofRealVec u₀, ofRealVec v₀)).det ≠ 0 := by
    have hmap : AC (ofRealVec u₀, ofRealVec v₀) =
        (algebraMap ℝ ℂ).mapMatrix (AR (u₀, v₀)) := by
      ext i j
      simp [AC, AR, merge_ofReal, valC_ofReal]
    rw [hmap, ← RingHom.map_det (algebraMap ℝ ℂ)]
    exact (map_ne_zero (algebraMap ℝ ℂ)).mpr hdetR0
  have hGR0 : HasStrictFDerivAt G_R (blockCLE (AR (u₀, v₀)) (BR (u₀, v₀)) hdetR0 : _ →L[ℝ] _)
      (u₀, v₀) := by
    rw [blockCLE_toCLM]
    exact hasStrictFDerivAt_squareMap Real.exp Real.hasStrictDerivAt_exp e1 f (u₀, v₀)
  have hGC0 : HasStrictFDerivAt G_C
      (blockCLE (AC (ofRealVec u₀, ofRealVec v₀)) (BC (ofRealVec u₀, ofRealVec v₀)) hdetC0 :
        _ →L[ℂ] _) (ofRealVec u₀, ofRealVec v₀) := by
    rw [blockCLE_toCLM]
    exact hasStrictFDerivAt_squareMap Complex.exp Complex.hasStrictDerivAt_exp e1 f
      (ofRealVec u₀, ofRealVec v₀)
  let chartR := hGR0.toOpenPartialHomeomorph G_R
  let chartC := hGC0.toOpenPartialHomeomorph G_C
  have hGR0_val : G_R (u₀, v₀) = (0, v₀) := by
    apply Prod.ext
    · ext i; simp [G_R, hx_merge, hfx i]
    · rfl
  have hGC0_val : G_C (ofRealVec u₀, ofRealVec v₀) = (0, ofRealVec v₀) := by
    apply Prod.ext
    · ext i; simp [G_C, merge_ofReal, valC_ofReal, hx_merge, hfx i]
    · rfl
  have hmemR_src : (u₀, v₀) ∈ chartR.source := hGR0.mem_toOpenPartialHomeomorph_source
  have hmemR_tgt : (0, v₀) ∈ chartR.target := hGR0_val ▸ hGR0.image_mem_toOpenPartialHomeomorph_target
  have hmemC_src : (ofRealVec u₀, ofRealVec v₀) ∈ chartC.source :=
    hGC0.mem_toOpenPartialHomeomorph_source
  have hmemC_tgt : (0, ofRealVec v₀) ∈ chartC.target :=
    hGC0_val ▸ hGC0.image_mem_toOpenPartialHomeomorph_target
  have hcont_valC : ∀ q : P, Continuous (fun z : Fin n → ℂ => valC q z) := fun q =>
    continuous_iff_continuousAt.mpr fun z => (hasStrictFDerivAt_valC q z).continuousAt
  have hcont_valR : ∀ q : P, Continuous (fun z : Fin n → ℝ => valR q z) := fun q =>
    continuous_iff_continuousAt.mpr fun z => (hasStrictFDerivAt_valR q z).continuousAt
  -- Open neighborhood of v₀_C in ℂ^(m+1) where chartC.symm(0, v) stays in source and Δ ≠ 0.
  let emb0C : (Fin (m + 1) → ℂ) → (Fin r → ℂ) × (Fin (m + 1) → ℂ) := fun v => (0, v)
  let emb0R : (Fin (m + 1) → ℝ) → (Fin r → ℝ) × (Fin (m + 1) → ℝ) := fun v => (0, v)
  have hemb0C_cont : Continuous emb0C := continuous_const.prodMk continuous_id
  have hemb0R_cont : Continuous emb0R := continuous_const.prodMk continuous_id
  let Φ : (Fin (m + 1) → ℂ) → (Fin n → ℂ) := fun v =>
    merge e1 (chartC.symm (0, v)).1 (chartC.symm (0, v)).2
  have hΦ_v₀ : Φ (ofRealVec v₀) = ofRealVec x := by
    dsimp only [Φ]
    have hs : chartC.symm (0, ofRealVec v₀) = (ofRealVec u₀, ofRealVec v₀) := by
      rw [← hGC0_val]; exact chartC.left_inv hmemC_src
    rw [hs, merge_ofReal, hx_merge]
  have hcont_Φ_at : ContinuousAt Φ (ofRealVec v₀) := by
    have h1 : ContinuousAt (fun v => chartC.symm (emb0C v)) (ofRealVec v₀) :=
      (chartC.continuousAt_symm hmemC_tgt).comp hemb0C_cont.continuousAt
    have h2 : ContinuousAt (mergeCLM ℂ e1) (chartC.symm (emb0C (ofRealVec v₀))) :=
      (mergeCLM ℂ e1).continuous.continuousAt
    have heq : Φ = (mergeCLM ℂ e1) ∘ (fun v => chartC.symm (emb0C v)) := by
      ext v; simp [Φ, emb0C, mergeCLM_apply]
    rw [heq]
    exact ContinuousAt.comp (g := mergeCLM ℂ e1) (f := fun v => chartC.symm (emb0C v)) h2 h1
  let Δ : P := baseDet e1 f
  have hΔ_C0 : valC Δ (Φ (ofRealVec v₀)) ≠ 0 := by
    dsimp only [Δ]
    rw [hΦ_v₀, baseDet, valC_pDet]
    simpa [AC, merge_ofReal, hx_merge] using hdetC0
  have hU_C1 : {v : Fin (m + 1) → ℂ | (0, v) ∈ chartC.target} ∈ 𝓝 (ofRealVec v₀) :=
    hemb0C_cont.continuousAt.preimage_mem_nhds (chartC.open_target.mem_nhds hmemC_tgt)
  have hU_C2 : {v : Fin (m + 1) → ℂ | valC Δ (Φ v) ≠ 0} ∈ 𝓝 (ofRealVec v₀) :=
    ((hcont_valC Δ).continuousAt.comp hcont_Φ_at).preimage_mem_nhds
      (isOpen_ne.mem_nhds hΔ_C0)
  obtain ⟨δ₁, hδ₁, hballC⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_C1 hU_C2)
  -- Real chart neighborhood where chartR.symm(0, v) stays real, lifts into chartC.source, and Δ ≠ 0.
  let liftPair : (Fin r → ℝ) × (Fin (m + 1) → ℝ) → (Fin r → ℂ) × (Fin (m + 1) → ℂ) :=
    fun uv => (ofRealVec uv.1, ofRealVec uv.2)
  have hlift_cont : Continuous liftPair := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)
  have hcont_symmR : ContinuousAt (fun v => chartR.symm (0, v)) v₀ :=
    (chartR.continuousAt_symm hmemR_tgt).comp hemb0R_cont.continuousAt
  have hsymmR_v₀ : chartR.symm (0, v₀) = (u₀, v₀) := by
    rw [← hGR0_val]; exact chartR.left_inv hmemR_src
  have hU_R1 : {v : Fin (m + 1) → ℝ | (0, v) ∈ chartR.target} ∈ 𝓝 v₀ :=
    hemb0R_cont.continuousAt.preimage_mem_nhds (chartR.open_target.mem_nhds hmemR_tgt)
  have hU_R2 : {v : Fin (m + 1) → ℝ | liftPair (chartR.symm (0, v)) ∈ chartC.source} ∈ 𝓝 v₀ := by
    have hcomp := (hlift_cont.continuousAt.comp hcont_symmR)
    exact hcomp.preimage_mem_nhds (chartC.open_source.mem_nhds (by simpa [hsymmR_v₀, liftPair] using hmemC_src))
  obtain ⟨δ₂, hδ₂, hballR⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_R1 hU_R2)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- Derivative of Φ on ball(v₀_C, δ₁).
  have hΦ_deriv : ∀ (v : Fin (m + 1) → ℂ) (hv : v ∈ Metric.ball (ofRealVec v₀) δ₁),
      let q := chartC.symm (0, v)
      have hdetq : (AC q).det ≠ 0 := by
        have hΔq : valC Δ (Φ v) ≠ 0 := (hballC hv).2
        simpa [Δ, baseDet, valC_pDet, AC, Φ, q] using hΔq
      HasStrictFDerivAt Φ
        ((mergeCLM ℂ e1).comp ((blockCLE (AC q) (BC q) hdetq).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ (Fin (m + 1) → ℂ))))) v := by
    intro v hv
    set q := chartC.symm (0, v)
    have htgt : (0, v) ∈ chartC.target := (hballC hv).1
    have hΔq : valC Δ (Φ v) ≠ 0 := (hballC hv).2
    have hdetq : (AC q).det ≠ 0 := by simpa [Δ, baseDet, valC_pDet, AC, Φ, q] using hΔq
    have hGCq : HasStrictFDerivAt G_C (blockCLE (AC q) (BC q) hdetq : _ →L[ℂ] _) q := by
      rw [blockCLE_toCLM]
      exact hasStrictFDerivAt_squareMap Complex.exp Complex.hasStrictDerivAt_exp e1 f q
    have hsymm_d : HasStrictFDerivAt chartC.symm ((blockCLE (AC q) (BC q) hdetq).symm : _ →L[ℂ] _) (0, v) :=
      chartC.hasStrictFDerivAt_symm htgt hGCq
    have hemb_d : HasStrictFDerivAt emb0C
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℂ (Fin (m + 1) → ℂ))) v :=
      (hasStrictFDerivAt_const (0 : Fin r → ℂ) v).prodMk (hasStrictFDerivAt_id v)
    have hcomp := (mergeCLM ℂ e1).hasStrictFDerivAt.comp v (hsymm_d.comp v hemb_d)
    have heq : Φ = (mergeCLM ℂ e1) ∘ (chartC.symm ∘ emb0C) := by
      ext y; simp [Φ, emb0C, mergeCLM_apply]
    simpa only [heq] using! hcomp
  -- For any h : P and v ∈ ball(v₀_C, δ₁), the derivative of v ↦ valC h (Φ v) is given by tangentOp / Δ.
  have hvalC_Φ_deriv : ∀ (h : P) (v : Fin (m + 1) → ℂ), v ∈ Metric.ball (ofRealVec v₀) δ₁ →
      HasFDerivAt (fun y => valC h (Φ y))
        (∑ k : Fin (m + 1), (valC (tangentOp e1 f k h) (Φ v) / valC Δ (Φ v)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) k) v := by
    intro h v hv
    set q := chartC.symm (0, v)
    have hΔq : valC Δ (Φ v) ≠ 0 := (hballC hv).2
    have hdetq : (AC q).det ≠ 0 := by simpa [Δ, baseDet, valC_pDet, AC, Φ, q] using hΔq
    have hd1 := (hasStrictFDerivAt_valC h (Φ v)).hasFDerivAt.comp v (hΦ_deriv v hv).hasFDerivAt
    refine hd1.congr_fderiv ?_
    symm
    ext dw
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      blockCLE_symm_zero, mergeCLM_apply]
    rw [← Fintype.sum_equiv e1
      (fun s => valC (pDeriv (e1 s).val h) (Φ v) *
        merge e1 (-((AC q)⁻¹ * BC q) *ᵥ dw) dw (e1 s))
      (fun l => valC (pDeriv l.val h) (Φ v) *
        merge e1 (-((AC q)⁻¹ * BC q) *ᵥ dw) dw l)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    simp_rw [merge_inl, merge_inr]
    have hleft :
        ∑ j : Fin r, valC (pDeriv (e1 (Sum.inl j)).val h) (Φ v) *
          (-((AC q)⁻¹ * BC q) *ᵥ dw) j =
        -(∑ k : Fin (m + 1), dw k *
          ∑ j : Fin r, valC (pDeriv (e1 (Sum.inl j)).val h) (Φ v) *
            ((AC q)⁻¹ *ᵥ fun i => BC q i k) j) := by
      simp_rw [Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      congr 1
      have hmulvec : ∀ j : Fin r,
          (((AC q)⁻¹ * BC q) *ᵥ dw) j =
          ∑ k : Fin (m + 1), dw k * ((AC q)⁻¹ *ᵥ fun i => BC q i k) j := by
        intro j
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [hmulvec, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hleft, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hschur := valC_tangentOp_eq_schur e1 f k h (Φ v) (by simpa [AC, Φ, q] using hdetq)
    have hΔ_eq : valC Δ (Φ v) = (AC q).det := by simp [Δ, baseDet, valC_pDet, AC, Φ, q]
    rw [hschur, hΔ_eq, mul_div_cancel_left₀ _ hdetq]
    simp only [AC, BC, Φ, q, Matrix.of_apply]
    ring
  -- Along any small direction w with ‖w‖ < δ / 2, valC p (Φ (v₀_C + w)) = 0.
  have hvanish : ∀ w : Fin (m + 1) → ℂ, ‖w‖ < δ / 2 → valC p (Φ (ofRealVec v₀ + w)) = 0 := by
    intro w hw
    have hball_line : ∀ t ∈ Metric.ball (0 : ℂ) 2, ofRealVec v₀ + t • w ∈ Metric.ball (ofRealVec v₀) δ₁ := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have ht' : ‖t‖ < 2 := by simpa [Metric.mem_ball] using ht
      have hδle : δ ≤ δ₁ := min_le_left _ _
      nlinarith [norm_nonneg t, norm_nonneg w]
    let lineQ (h : P) (s : ℕ) (t : ℂ) : ℂ :=
      valC h (Φ (ofRealVec v₀ + t • w)) / (valC Δ (Φ (ofRealVec v₀ + t • w))) ^ s
    have hlineQ_deriv : ∀ (h : P) (s : ℕ) (t : ℂ), t ∈ Metric.ball (0 : ℂ) 2 →
        HasDerivAt (lineQ h s)
          (∑ k : Fin (m + 1), w k * lineQ (stepL e1 f k h s) (s + 2) t) t := by
      intro h s t ht
      have hvt := hball_line t ht
      have hΔt : valC Δ (Φ (ofRealVec v₀ + t • w)) ≠ 0 := (hballC hvt).2
      have hline : HasDerivAt (fun τ : ℂ => ofRealVec v₀ + τ • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (ofRealVec v₀)
      have hdu : HasDerivAt (fun τ => valC h (Φ (ofRealVec v₀ + τ • w)))
          (∑ k : Fin (m + 1), (valC (tangentOp e1 f k h) (Φ (ofRealVec v₀ + t • w)) /
            valC Δ (Φ (ofRealVec v₀ + t • w))) * w k) t := by
        simpa [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          using! (hvalC_Φ_deriv h _ hvt).comp_hasDerivAt t hline
      have hdd : HasDerivAt (fun τ => valC Δ (Φ (ofRealVec v₀ + τ • w)))
          (∑ k : Fin (m + 1), (valC (tangentOp e1 f k Δ) (Φ (ofRealVec v₀ + t • w)) /
            valC Δ (Φ (ofRealVec v₀ + t • w))) * w k) t := by
        simpa [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          using! (hvalC_Φ_deriv Δ _ hvt).comp_hasDerivAt t hline
      have hdiv := hdu.div (hdd.pow s) (pow_ne_zero s hΔt)
      refine hdiv.congr_deriv ?_
      symm
      simp only [Pi.pow_apply, lineQ, stepL, valC_pSub, valC_pMul, valC_pScale, Δ]
      set d := valC (baseDet e1 f) (Φ (ofRealVec v₀ + t • w))
      set u := valC h (Φ (ofRealVec v₀ + t • w))
      have hd_ne : d ≠ 0 := hΔt
      cases s with
      | zero =>
        simp only [Nat.cast_zero, Int.cast_zero, zero_mul, mul_zero, sub_zero, pow_zero, div_one,
          mul_one, zero_add, pow_two]
        apply Finset.sum_congr rfl
        intro k _
        field_simp [hd_ne]
      | succ s' =>
        simp only [Nat.succ_sub_one, Int.cast_natCast]
        have hs1 : d ^ (s' + 1) = d * d ^ s' := by rw [pow_succ']
        have hs3 : d ^ (s' + 1 + 2) = d ^ 3 * d ^ s' := by ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        have hps' : d ^ s' ≠ 0 := pow_ne_zero _ hd_ne
        rw [hs1, hs3]
        field_simp [hd_ne, hps']
    have hlineQ_analytic : ∀ (h : P) (s : ℕ), AnalyticOnNhd ℂ (lineQ h s) (Metric.ball 0 2) := by
      intro h s
      refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
      intro t ht
      exact (hlineQ_deriv h s t ht).differentiableAt.differentiableWithinAt
    have hiter_zero : ∀ (q : ℕ) (h : P) (s : ℕ), valR h x = 0 →
        iteratedDeriv q (lineQ h s) 0 = 0 := by
      intro q
      induction q with
      | zero =>
        intro h s hhx
        simp [lineQ, hΦ_v₀, valC_ofReal, hhx]
      | succ q ih =>
        intro h s hhx
        rw [iteratedDeriv_succ']
        have hev : deriv (lineQ h s) =ᶠ[𝓝 (0 : ℂ)]
            (fun t => ∑ k : Fin (m + 1), w k * lineQ (stepL e1 f k h s) (s + 2) t) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))]
            with t ht
          exact (hlineQ_deriv h s t ht).deriv
        rw [Filter.EventuallyEq.iteratedDeriv_eq q hev]
        have hcont : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
            ContDiffAt ℂ q (fun t => w k * lineQ (stepL e1 f k h s) (s + 2) t) 0 := by
          intro k _
          exact contDiffAt_const.mul (hlineQ_analytic _ _ 0 (Metric.mem_ball_self (by norm_num))).contDiffAt
        rw [iteratedDeriv_fun_sum hcont]
        apply Finset.sum_eq_zero
        intro k _
        rw [iteratedDeriv_const_mul_field]
        have hstep0 : valR (stepL e1 f k h s) x = 0 := by
          rw [stepL, valR_pSub, valR_pMul, valR_pMul, valR_pScale, hA h k hhx, hhx]
          ring
        rw [ih _ _ hstep0, mul_zero]
    have hp_ana : AnalyticOnNhd ℂ (lineQ p 0) (Metric.ball 0 2) := hlineQ_analytic p 0
    have hp_at0 : AnalyticAt ℂ (lineQ p 0) 0 := hp_ana 0 (Metric.mem_ball_self (by norm_num))
    have hord : analyticOrderAt (lineQ p 0) 0 = ⊤ := by
      cases h : analyticOrderAt (lineQ p 0) 0 with
      | top => rfl
      | coe N =>
        have hle : ((N + 1 : ℕ) : ENat) ≤ analyticOrderAt (lineQ p 0) 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hp_at0).mpr fun i _ =>
            hiter_zero i p 0 hpx
        rw [h] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    have hev0 : lineQ p 0 =ᶠ[𝓝 (0 : ℂ)] 0 := analyticOrderAt_eq_top.mp hord
    have heq0 : Set.EqOn (lineQ p 0) 0 (Metric.ball 0 2) :=
      hp_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 2).isPreconnected (Metric.mem_ball_self (by norm_num)) hev0
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
    simpa [lineQ] using heq0 h1
  -- Pick a rational number a / b within δ / 2 of v₀ 0 and add the linear equation b * x_k - a = 0.
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show v₀ 0 < v₀ 0 + δ / 2 by linarith)
  let a : ℤ := q.num
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hq_val : (q : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_def q
  let v' : Fin (m + 1) → ℝ := Function.update v₀ 0 (q : ℝ)
  let wR : Fin (m + 1) → ℝ := v' - v₀
  have hwR_norm : ‖wR‖ < δ / 2 := by
    rw [pi_norm_lt_iff (by positivity : 0 < δ / 2)]
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [wR, v', Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [wR, v', Pi.sub_apply, Function.update_of_ne hk, sub_self, norm_zero]
      positivity
  have hv'_ball : v' ∈ Metric.ball v₀ δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hwR_norm.trans (by linarith [min_le_right δ₁ δ₂])
  have hwC_norm : ‖ofRealVec wR‖ < δ / 2 := by
    rw [pi_norm_lt_iff (by positivity : 0 < δ / 2)]
    intro k
    have hwk : ‖wR k‖ < δ / 2 := (norm_le_pi_norm wR k).trans_lt hwR_norm
    simpa [ofRealVec] using hwk
  have hsum_vec : ofRealVec v₀ + ofRealVec wR = ofRealVec v' := by
    ext k; simp [ofRealVec, wR]
  have hsymm_eq : chartC.symm (0, ofRealVec v') = liftPair (chartR.symm (0, v')) := by
    have htgtR : (0, v') ∈ chartR.target := (hballR hv'_ball).1
    have hsrcC : liftPair (chartR.symm (0, v')) ∈ chartC.source := (hballR hv'_ball).2
    have hmapR : G_R (chartR.symm (0, v')) = (0, v') := chartR.right_inv htgtR
    have hmapC : G_C (liftPair (chartR.symm (0, v'))) = (0, ofRealVec v') := by
      apply Prod.ext
      · ext i
        have hi := congrArg (fun p => p.1 i) hmapR
        simp only [G_R, Pi.zero_apply] at hi
        simp [G_C, liftPair, merge_ofReal, valC_ofReal, hi]
      · ext k
        have hk := congrArg (fun p => p.2 k) hmapR
        simp only [G_R] at hk
        simp [G_C, liftPair, ofRealVec, hk]
    rw [← hmapC]
    exact chartC.left_inv hsrcC
  let u' : Fin r → ℝ := (chartR.symm (0, v')).1
  let x' : Fin n → ℝ := merge e1 u' v'
  have htgtR' : (0, v') ∈ chartR.target := (hballR hv'_ball).1
  have hmapR' : G_R (chartR.symm (0, v')) = (0, v') := chartR.right_inv htgtR'
  have hv'_snd : (chartR.symm (0, v')).2 = v' := congrArg Prod.snd hmapR'
  have hΦ_v' : Φ (ofRealVec v') = ofRealVec x' := by
    dsimp only [Φ]
    rw [hsymm_eq]
    simp [liftPair, u', x', hv'_snd, merge_ofReal]
  have hpx' : valR p x' = 0 := by
    apply Complex.ofReal_injective
    rw [← valC_ofReal, ← hΦ_v', ← hsum_vec, hvanish (ofRealVec wR) hwC_norm]
    simp
  have hfx' : ∀ i : Fin r, valR (f i) x' = 0 := by
    intro i
    have hi := congrArg (fun z => z.1 i) hmapR'
    simpa [G_R, u', x', hv'_snd] using hi
  have hdet_x' : (Matrix.of fun i j : Fin r => valR (pDeriv (e1 (Sum.inl j)).val (f i)) x').det ≠ 0 := by
    have hv'C : ofRealVec v' ∈ Metric.ball (ofRealVec v₀) δ₁ := by
      rw [← hsum_vec, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hwC_norm.trans (by linarith [min_le_left δ₁ δ₂])
    have hΔ' : valC Δ (Φ (ofRealVec v')) ≠ 0 := (hballC hv'C).2
    rw [hΦ_v', valC_ofReal] at hΔ'
    have hΔR : valR Δ x' ≠ 0 := by exact_mod_cast hΔ'
    simpa [Δ, baseDet, valR_pDet] using hΔR
  -- Linear polynomial `b * x_{e1 (inr 0)} - a`.
  let k₀ : Fin (m + 1) := 0
  let hlin : P := pSub (pScale (b : ℤ) (pVar (e1 (Sum.inr k₀)).val)) (pConst a)
  have hhlin_x' : valR hlin x' = 0 := by
    dsimp only [hlin]
    rw [valR_pSub, valR_pScale, valR_pVar, valR_pConst, dif_pos (e1 (Sum.inr k₀)).isLt]
    have hx'k : x' (e1 (Sum.inr k₀)) = (q : ℝ) := by
      simp [x', merge_inr, v', k₀]
    rw [hx'k, hq_val]
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    push_cast
    field_simp [hbR]
    ring
  have hhlin_deriv : ∀ j : Fin n,
      valR (pDeriv j.val hlin) x' = if j = e1 (Sum.inr k₀) then (b : ℝ) else 0 := by
    intro j
    have hcol : e1 (Sum.inr k₀) = j ↔ (e1 (Sum.inr k₀)).val = j.val :=
      ⟨congrArg Fin.val, Fin.ext⟩
    by_cases hj : j = e1 (Sum.inr k₀)
    · subst hj
      simp [hlin, pSub, pAdd, pNeg, pScale, pVar, pConst, pDeriv, pDerivList, valR]
    · have hne : (e1 (Sum.inr k₀)).val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hlin, pSub, pAdd, pNeg, pScale, pVar, pConst, pDeriv, pDerivList, valR, hj, hne]
  let f' : Fin (r + 1) → P := Fin.snoc f hlin
  let e' : Fin (r + 1) ⊕ Fin (n - (r + 1)) ≃ Fin n := moveCoord e1 k₀
  refine ⟨f', e', x', hpx', ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [f'] using hhlin_x'
    · intro j; simpa [f'] using hfx' j
  · let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun i j => valR (pDeriv (e' (Sum.inl j)).val (f' i)) x'
    let A' : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => valR (pDeriv (e1 (Sum.inl j)).val (f i)) x'
    let B' : Matrix (Fin r) (Fin 1) ℝ :=
      Matrix.of fun i _ => valR (pDeriv (e1 (Sum.inr k₀)).val (f i)) x'
    let D' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (b : ℝ)
    have hcast : ∀ j : Fin r, Fin.castAdd 1 j = j.castSucc := fun _ => rfl
    have hlast : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (by simp)
    have hsub : M'.submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks A' B' (0 : Matrix (Fin 1) (Fin r) ℝ) D' := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          simp [M', A', f', e', finSumFinEquiv_apply_left, hcast, moveCoord_inl_castSucc]
        | inr j =>
          fin_cases j
          simp [M', B', f', e', finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            hcast, hlast, moveCoord_inl_last]
      | inr i =>
        fin_cases i
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, M', Matrix.of_apply, finSumFinEquiv_apply_right,
            finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hcast]
          change valR (pDeriv (e' (Sum.inl j.castSucc)).val (f' (Fin.last r))) x' = 0
          dsimp only [f', e']
          rw [Fin.snoc_last, moveCoord_inl_castSucc, hhlin_deriv]
          have hne : e1 (Sum.inl j) ≠ e1 (Sum.inr k₀) := fun h => by
            cases e1.injective h
          simp [hne]
        | inr j =>
          fin_cases j
          simp only [Matrix.submatrix_apply, M', Matrix.of_apply, finSumFinEquiv_apply_right,
            Matrix.fromBlocks_apply₂₂, D']
          change valR (pDeriv (e' (Sum.inl (Fin.last r))).val (f' (Fin.last r))) x' = (b : ℝ)
          dsimp only [f', e']
          rw [Fin.snoc_last, moveCoord_inl_last, hhlin_deriv]
          simp
    have hdetM : M'.det = A'.det * (b : ℝ) := by
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M', hsub, Matrix.det_fromBlocks_zero₂₁]
      simp [D']
    rw [show (Matrix.of fun i j : Fin (r + 1) =>
        valR (pDeriv (e' (Sum.inl j)).val (f' i)) x').det = M'.det from rfl, hdetM]
    exact mul_ne_zero hdet_x' (Nat.cast_ne_zero.mpr hb_pos.ne')

/-- Base case `r = 0`: any zero `x` gives `Good p n 0`. -/
lemma good_zero (p : P) (n : ℕ) (x : Fin n → ℝ) (hpx : valR p x = 0) :
    Good p n 0 (Nat.zero_le n) := by
  refine ⟨Fin.elim0, (Equiv.emptySum (Fin 0) (Fin (n - 0))).trans (finCongr (Nat.sub_zero n)),
    x, hpx, fun i => i.elim0, by simp⟩

/-- Induction reaches `r = n`. -/
lemma good_all (p : P) (n : ℕ) (x : Fin n → ℝ) (hpx : valR p x = 0) :
    Good p n n le_rfl := by
  have h : ∀ r (hr : r ≤ n), Good p n r hr := by
    intro r
    induction r with
    | zero => intro _; exact good_zero p n x hpx
    | succ r ih => intro hr; exact good_step p n r hr (ih (Nat.le_of_succ_le hr))
  exact h n le_rfl

/-- Relating `fderiv` of `sys s` to the Jacobian matrix. -/
lemma isUnit_fderiv_of_det_ne_zero {n : ℕ} (f : Fin n → P) (x : Fin n → ℝ)
    (hdet : (Matrix.of fun i j : Fin n => valR (pDeriv j.val (f i)) x).det ≠ 0) :
    IsUnit (fderiv ℝ (fun y : Fin n → ℝ => fun i => valR (f i) y) x) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => valR (pDeriv j.val (f i)) x
  have hd : HasFDerivAt (fun y : Fin n → ℝ => fun i => valR (f i) y)
      (ContinuousLinearMap.pi fun i =>
        ∑ j : Fin n, J i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
    rw [hasFDerivAt_pi]
    intro i
    exact (hasStrictFDerivAt_valR (f i) x).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
  have heq : ((ContinuousLinearMap.pi fun i =>
      ∑ j : Fin n, J i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) :
      (Fin n → ℝ) → (Fin n → ℝ)) =
      fun v => J *ᵥ v := by
    ext v i
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨fun u v huv => ?_, fun w => ⟨J⁻¹ *ᵥ w, ?_⟩⟩
  · have h1 := congrArg (J⁻¹ *ᵥ ·) huv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hunit] using h1
  · simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hunit]

end TarskiR2H2

theorem OMA.solution :
    OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2.H2 := by
  intro p ⟨n, x₀, hx₀⟩
  obtain ⟨f, e, x, hpx, hfx, hdet⟩ := TarskiR2H2.good_all p n x₀ hx₀
  let s : List TarskiR2H2.P := List.ofFn f
  have hlen : s.length = n := List.length_ofFn
  let eqLen : Fin s.length ≃ Fin n := finCongr hlen
  let xS : Fin s.length → ℝ := x ∘ eqLen
  have hval_cast : ∀ (q : TarskiR2H2.P),
      TarskiR2H2.valR q xS = TarskiR2H2.valR q x := by
    intro q
    unfold TarskiR2H2.valR
    congr 1
    apply List.map_congr_left
    intro t _
    congr 1
    congr 1
    apply List.map_congr_left
    intro v _
    have hlt : v.2 < s.length ↔ v.2 < n := by rw [hlen]
    by_cases hv : v.2 < s.length
    · have hv' : v.2 < n := hlt.mp hv
      simp [hv, hv', xS, eqLen]
    · have hv' : ¬ v.2 < n := fun h => hv (hlt.mpr h)
      simp [hv, hv']
  refine ⟨s, xS, ?_, ?_, ?_⟩
  · ext j
    change TarskiR2H2.valR (s.get j) xS = 0
    rw [hval_cast]
    have hget : s.get j = f (eqLen j) := by
      simp [s, eqLen]
      rfl
    rw [hget]
    exact hfx (eqLen j)
  · have he_bij : Function.Bijective (fun j : Fin n => e (Sum.inl j)) := by
      refine ⟨fun a b h => Sum.inl.inj (e.injective h), fun k => ?_⟩
      cases h : e.symm k with
      | inl j =>
        exact ⟨j, by dsimp only; rw [← h, Equiv.apply_symm_apply]⟩
      | inr z =>
        exact (Fin.elim0 (finCongr (Nat.sub_self n) z))
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j => e (Sum.inl j)) he_bij
    have hJdet : (Matrix.of fun i j : Fin n =>
        TarskiR2H2.valR (TarskiR2H2.pDeriv j.val (f i)) x).det ≠ 0 := by
      intro h0
      apply hdet
      have hperm : (Matrix.of fun i j : Fin n =>
          TarskiR2H2.valR (TarskiR2H2.pDeriv (e (Sum.inl j)).val (f i)) x) =
          (Matrix.of fun i j : Fin n =>
            TarskiR2H2.valR (TarskiR2H2.pDeriv j.val (f i)) x).submatrix id σ := by
        ext i j; rfl
      rw [hperm, Matrix.det_permute', h0, mul_zero]
    have hJdetS : (Matrix.of fun i j : Fin s.length =>
        TarskiR2H2.valR (TarskiR2H2.pDeriv j.val (s.get i)) xS).det ≠ 0 := by
      have heqM : (Matrix.of fun i j : Fin s.length =>
          TarskiR2H2.valR (TarskiR2H2.pDeriv j.val (s.get i)) xS) =
          (Matrix.of fun i j : Fin n =>
            TarskiR2H2.valR (TarskiR2H2.pDeriv j.val (f i)) x).submatrix eqLen eqLen := by
        ext i j
        simp only [Matrix.of_apply, Matrix.submatrix_apply, hval_cast]
        have hget : s.get i = f (eqLen i) := by
          simp [s, eqLen]
          rfl
        rw [hget]
        rfl
      rw [heqM, Matrix.det_submatrix_equiv_self]
      exact hJdet
    exact TarskiR2H2.isUnit_fderiv_of_det_ne_zero (fun j => s.get j) xS hJdetS
  · change TarskiR2H2.valR p xS = 0
    rw [hval_cast]
    exact hpx
