import OMAStatements.S_mo_322848

/-!
The specialized Gaussian coefficients are symmetric and nonnegative. For the
adjacent coefficient difference of B_N at j on the rising side, the window
from B_(N-K) is nondecreasing for every K. Only the boundary summand K = j
can lose a unit. Its partner K = N-j has the same Gaussian coefficient and
gains at least one unit from the endpoint coefficient of B_j. This gives the
induction without assuming that each individual boundary summand is unimodal.
-/

namespace EulerianUnimodality

open OMA.S_mo_322848 Polynomial
open scoped BigOperators

private theorem odd_row (m : ℕ)
    (ev : ∀ r, gaussianMinusOne (2*m) (2*r) = (m.choose r : ℤ))
    (od : ∀ r, gaussianMinusOne (2*m) (2*r+1) = 0) :
    (∀ r, gaussianMinusOne (2*m+1) (2*r) = (m.choose r : ℤ)) ∧
    (∀ r, gaussianMinusOne (2*m+1) (2*r+1) = (m.choose r : ℤ)) := by
  constructor
  · intro r
    cases r with
    | zero => simp [gaussianMinusOne]
    | succ r =>
      have e : 2*(r+1) = 2*r+1+1 := by omega
      rw [e, gaussianMinusOne, od, ← e, ev]
      simp [pow_mul]
  · intro r
    rw [gaussianMinusOne, ev, od]
    ring

private theorem even_row (m : ℕ) :
    (∀ r, gaussianMinusOne (2*m) (2*r) = (m.choose r : ℤ)) ∧
    (∀ r, gaussianMinusOne (2*m) (2*r+1) = 0) := by
  induction m with
  | zero =>
    constructor
    · intro r
      cases r <;> simp [gaussianMinusOne, Nat.mul_succ]
    · intro r
      simp [gaussianMinusOne]
  | succ m ih =>
    obtain ⟨ev, od⟩ := odd_row m ih.1 ih.2
    have e : 2*(m+1) = 2*m+1+1 := by omega
    rw [e]
    constructor
    · intro r
      cases r with
      | zero => simp [gaussianMinusOne]
      | succ r =>
        have ee : 2*(r+1) = 2*r+1+1 := by omega
        rw [ee, gaussianMinusOne, od, ← ee, ev, Nat.choose_succ_succ]
        simp [pow_mul]
    · intro r
      rw [gaussianMinusOne, ev, od]
      simp [pow_add, pow_mul]

private theorem gaussian_value (n k : ℕ) :
    gaussianMinusOne n k =
      if n%2=0 ∧ k%2=1 then 0 else ((n/2).choose (k/2) : ℤ) := by
  let m := n/2
  let r := k/2
  have en : n=2*m ∨ n=2*m+1 := by dsimp [m]; omega
  have ek : k=2*r ∨ k=2*r+1 := by dsimp [r]; omega
  have ev := even_row m
  have od := odd_row m ev.1 ev.2
  change gaussianMinusOne n k = if n%2=0 ∧ k%2=1 then 0 else (m.choose r : ℤ)
  rcases en with h|h <;> rcases ek with t|t
  · rw [h,t,ev.1]; simp
  · rw [h,t,ev.2]; simp
  · rw [h,t,od.1]; simp
  · rw [h,t,od.2]; simp

private theorem gaussian_nonneg (n k : ℕ) : 0 ≤ gaussianMinusOne n k := by
  rw [gaussian_value]
  split <;> positivity

private theorem gaussian_symm (n k : ℕ) (hk : k ≤ n) :
    gaussianMinusOne n (n-k) = gaussianMinusOne n k := by
  rw [gaussian_value, gaussian_value]
  by_cases h : n%2=0 ∧ k%2=1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), show (n-k)/2 = n/2-k/2 by omega,
      Nat.choose_symm (by omega : k/2 ≤ n/2)]

private theorem gaussian_diag (n : ℕ) : gaussianMinusOne n n = 1 := by
  simpa [gaussianMinusOne] using (gaussian_symm n n le_rfl).symm

private def coef (f : ℤ[X]) (j : ℤ) : ℤ := if 0 ≤ j then f.coeff j.toNat else 0

private def window (k : ℕ) (f : ℤ → ℤ) (j : ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, f (j-i)

private theorem window_delta (k : ℕ) (f : ℤ → ℤ) (j : ℤ) :
    window k f j - window k f (j-1) = f j - f (j-(k:ℤ)) := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    simp only [window, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    rw [show j-1-(k:ℤ) = j-((k:ℤ)+1) by ring]
    omega

private theorem window_symm (k : ℕ) {f : ℤ → ℤ} {r : ℤ}
    (sym : ∀ a, f a = f (r-a)) (j : ℤ) :
    window k f j = window k f (r+k-1-j) := by
  unfold window
  rw [← Finset.sum_range_reflect (fun i : ℕ => f (j-i)) k]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [sym (j-((k-1-i : ℕ):ℤ))]
  congr 1
  omega

private theorem slope_le {f : ℤ → ℤ} {r : ℤ} (sym : ∀ a, f a = f (r-a))
    (inc : ∀ j, 2*j < r → f j ≤ f (j+1)) {a b : ℤ}
    (hab : a ≤ b) (hs : a+b ≤ r) : f a ≤ f b := by
  have left (x y : ℤ) (hxy : x ≤ y) (hy : 2*y ≤ r+1) : f x ≤ f y := by
    induction y, hxy using Int.leInduction with
    | base => exact le_rfl
    | succ y h ih => exact (ih (by omega)).trans (inc y (by omega))
  by_cases h : 2*b ≤ r+1
  · exact left a b hab h
  · rw [sym b]
    exact left a (r-b) (by omega) (by omega)

private theorem coef_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (j : ℤ) :
    coef (∑ i ∈ s, f i) j = ∑ i ∈ s, coef (f i) j := by
  by_cases h : 0 ≤ j <;> simp [coef, h, finsetSum_coeff]

private theorem coef_add' (f g : ℤ[X]) (j : ℤ) :
    coef (f+g) j = coef f j + coef g j := by
  by_cases h : 0 ≤ j <;> simp [coef, h]

private theorem coef_scalar (a : ℤ) (f : ℤ[X]) (j : ℤ) :
    coef (C a * f) j = a * coef f j := by
  by_cases h : 0 ≤ j <;> simp [coef, h]

private theorem coef_shift (k : ℕ) (f : ℤ[X]) (j : ℤ) :
    coef (X^k * f) j = coef f (j-k) := by
  by_cases h : 0 ≤ j
  · have hcast := Int.toNat_of_nonneg h
    by_cases hj : (k:ℤ) ≤ j
    · rw [coef, if_pos h, coeff_X_pow_mul', if_pos (by omega), coef, if_pos (by omega)]
      congr 1
      omega
    · rw [coef, if_pos h, coeff_X_pow_mul', if_neg (by omega), coef, if_neg (by omega)]
  · rw [coef, if_neg h, coef, if_neg (by omega)]

private theorem coef_geom_mul (k : ℕ) (f : ℤ[X]) (j : ℤ) :
    coef (geometricPolynomial k * f) j = window k (coef f) j := by
  simp only [geometricPolynomial, Finset.sum_mul, coef_sum, coef_shift, window]

private def indicator (k : ℕ) (j : ℤ) : ℤ := if 0 ≤ j ∧ j < k then 1 else 0

private theorem coef_geom (k : ℕ) (j : ℤ) :
    coef (geometricPolynomial k) j = indicator k j := by
  by_cases h : 0 ≤ j
  · have hcast := Int.toNat_of_nonneg h
    simp only [coef, geometricPolynomial, finsetSum_coeff, coeff_X_pow,
      Finset.sum_ite_eq, Finset.mem_range, indicator, h, true_and, if_true]
    split_ifs <;> omega
  · simp [coef, indicator, h]

private def boundary (r K : ℕ) (j : ℤ) :=
  indicator K (j-r) + indicator K (j-1)

private noncomputable def term (r k : ℕ) (j : ℤ) : ℤ :=
  boundary r (k+1) j + 2^(k+1) * window k (coef (eulerianMinusOne r)) (j-1)

private theorem term_coef (r k : ℕ) (j : ℤ) :
    coef (geometricPolynomial (k+1) * (X^r+X) +
      C ((2:ℤ)^(k+1))*X*geometricPolynomial k*eulerianMinusOne r) j =
      term r k j := by
  rw [mul_add, coef_add', coef_add']
  rw [mul_comm (geometricPolynomial (k+1)) (X^r), coef_shift]
  have e : geometricPolynomial (k+1)*X = X^1*geometricPolynomial (k+1) := by ring
  have t : C ((2:ℤ)^(k+1))*X*geometricPolynomial k*eulerianMinusOne r =
      C ((2:ℤ)^(k+1))*(X^1*(geometricPolynomial k*eulerianMinusOne r)) := by ring
  rw [e, coef_shift, t, coef_scalar, coef_shift, coef_geom_mul, coef_geom, coef_geom]
  rfl

private theorem recurrence (n : ℕ) (j : ℤ) :
    coef (eulerianMinusOne (n+1)) j =
      ∑ k : Fin (n+1), gaussianMinusOne (n+1) (k.val+1) * term (n-k.val) k.val j := by
  rw [eulerianMinusOne, coef_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coef_scalar, term_coef]

private theorem boundary_symm (r k : ℕ) (j : ℤ) :
    boundary r (k+1) j = boundary r (k+1) ((r:ℤ)+k+1-j) := by
  simp only [boundary, indicator, Nat.cast_succ]
  split_ifs <;> omega

private theorem term_symm (r k : ℕ) (j : ℤ)
    (hs : ∀ a, coef (eulerianMinusOne r) a = coef (eulerianMinusOne r) ((r:ℤ)-a)) :
    term r k j = term r k ((r:ℤ)+k+1-j) := by
  unfold term
  rw [boundary_symm r k j, window_symm k hs (j-1)]
  rw [show (r:ℤ)+k-1-(j-1) = (r:ℤ)+k+1-j-1 by ring]

private theorem boundary_nonneg (r k : ℕ) (j : ℤ) : 0 ≤ boundary r k j := by
  simp only [boundary, indicator]; split_ifs <;> omega

private theorem term_nonneg (r k : ℕ) (j : ℤ)
    (h : ∀ a, 0 ≤ coef (eulerianMinusOne r) a) : 0 ≤ term r k j := by
  have w : 0 ≤ window k (coef (eulerianMinusOne r)) (j-1) :=
    Finset.sum_nonneg (fun i _ => h _)
  exact add_nonneg (boundary_nonneg _ _ _) (mul_nonneg (by positivity) w)

private theorem coef_zero' (j : ℤ) : coef 0 j = 0 := by simp [coef]

private theorem term_zero_row (k : ℕ) : term 0 k 0 = 1 := by
  simp [term, boundary, indicator, window, eulerianMinusOne, coef_zero']

private theorem boundary_delta (r k : ℕ) (j : ℤ) (hj : 0 ≤ j)
    (h : 2*j+1 < (r:ℤ)+k+1) :
    (if (k:ℤ)+1 = j then -1 else 0) ≤
      boundary r (k+1) (j+1) - boundary r (k+1) j := by
  simp only [boundary, indicator, Nat.cast_succ]
  split_ifs <;> omega

private theorem term_delta (r k : ℕ) (j : ℤ) :
    term r k (j+1) - term r k j =
      boundary r (k+1) (j+1) - boundary r (k+1) j +
      2^(k+1) * (coef (eulerianMinusOne r) j - coef (eulerianMinusOne r) (j-k)) := by
  unfold term
  rw [show j+1-1 = j by ring, ← window_delta]
  ring

private structure Shape (n : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ coef (eulerianMinusOne n) j
  symm : ∀ j, coef (eulerianMinusOne n) j = coef (eulerianMinusOne n) ((n:ℤ)-j)
  endpoint : 0 < n → 1 ≤ coef (eulerianMinusOne n) 0
  inc : ∀ j : ℤ, 2*j < (n:ℤ) → coef (eulerianMinusOne n) j ≤ coef (eulerianMinusOne n) (j+1)

private theorem term_bound (r k : ℕ) (s : Shape r) (j : ℤ) (hj : 0 ≤ j)
    (h : 2*j+1 < (r:ℤ)+k+1) :
    (if (k:ℤ)+1 = j then -1 else 0) ≤ term r k (j+1) - term r k j := by
  rw [term_delta]
  have d := slope_le s.symm s.inc (a := j-k) (b := j) (by omega) (by omega)
  exact le_add_of_le_of_nonneg (boundary_delta r k j hj h) (mul_nonneg (by positivity) (by omega))

private theorem term_gain (r k : ℕ) (s : Shape r) (hr : 0 < r) (hk : r < k) :
    1 ≤ term r k ((r:ℤ)+1) - term r k r := by
  rw [term_delta]
  have d := boundary_delta r k r (by positivity) (by omega)
  rw [if_neg (by omega)] at d
  have hi := s.symm r
  rw [sub_self] at hi
  have front := s.endpoint hr
  have empty : coef (eulerianMinusOne r) ((r:ℤ)-k) = 0 := by
    rw [coef, if_neg (by omega)]
  rw [empty, sub_zero, hi]
  have p : (1:ℤ) ≤ 2^(k+1) := by
    have : (0:ℤ) < 2^(k+1) := by positivity
    omega
  have q := mul_le_mul_of_nonneg_right p (s.nonneg 0)
  rw [one_mul] at q
  omega

private theorem sum_compensated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ℤ) (a b : ι) (hab : a ≠ b) (w : ℤ)
    (ha : -w ≤ D a) (hb : w ≤ D b) (ho : ∀ i, i ≠ a → 0 ≤ D i) :
    0 ≤ ∑ i, D i := by
  have hs : D b ≤ ∑ i ∈ Finset.univ.erase a, D i :=
    Finset.single_le_sum (fun i hi => ho i (Finset.mem_erase.mp hi).1)
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have hsum := Finset.sum_erase_add Finset.univ D (Finset.mem_univ a)
  omega

private theorem paired_rise (n : ℕ) (prev : ∀ k : Fin (n+1), Shape (n-k.val))
    (j : ℤ) (hj : 0 ≤ j) (hc : 2*j+1 < (n:ℤ)+1) :
    coef (eulerianMinusOne (n+1)) j ≤ coef (eulerianMinusOne (n+1)) (j+1) := by
  let W (k : Fin (n+1)) := gaussianMinusOne (n+1) (k.val+1)
  let D (k : Fin (n+1)) := W k * (term (n-k.val) k.val (j+1) - term (n-k.val) k.val j)
  have wpos (k : Fin (n+1)) : 0 ≤ W k := gaussian_nonneg _ _
  have bound (k : Fin (n+1)) :
      (if (k.val:ℤ)+1 = j then -1 else 0) ≤
        term (n-k.val) k.val (j+1) - term (n-k.val) k.val j := by
    have hk := k.isLt
    exact term_bound _ _ (prev k) j hj (by omega)
  have rise : 0 ≤ ∑ k, D k := by
    by_cases hz : j=0
    · apply Finset.sum_nonneg
      intro k _
      have hk := bound k
      rw [if_neg (by omega)] at hk
      exact mul_nonneg (wpos k) hk
    · have hjn := Int.toNat_of_nonneg hj
      let a : Fin (n+1) := ⟨j.toNat-1, by omega⟩
      let b : Fin (n+1) := ⟨n-j.toNat, by omega⟩
      have ha : (a.val:ℤ)+1 = j := by dsimp [a]; omega
      have hr : n-b.val = j.toNat := by dsimp [b]; omega
      have hb : (b.val:ℤ)+1 = (n:ℤ)+1-j := by dsimp [b]; omega
      have hba : a ≠ b := by
        intro eq
        rw [eq] at ha
        omega
      have same : W b = W a := by
        dsimp [W]
        have hidx : b.val+1 = (n+1)-(a.val+1) := by omega
        rw [hidx, gaussian_symm _ _ (by omega)]
      apply sum_compensated D a b hba (W a)
      · have h := bound a
        rw [if_pos ha] at h
        simpa [D] using mul_le_mul_of_nonneg_left h (wpos a)
      · have h := term_gain (n-b.val) b.val (prev b) (by omega) (by omega)
        have harg : ((n-b.val:ℕ):ℤ)=j := by omega
        rw [harg] at h
        change W a ≤ W b * _
        rw [← same]
        simpa using mul_le_mul_of_nonneg_left h (wpos b)
      · intro i hi
        have h := bound i
        have hne : (i.val:ℤ)+1 ≠ j := by
          intro eq
          apply hi
          exact Fin.ext (by omega)
        rw [if_neg hne] at h
        exact mul_nonneg (wpos i) h
  rw [recurrence, recurrence]
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [D, W, mul_sub] using rise

private theorem all_shapes (N : ℕ) : Shape N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => constructor <;> simp [eulerianMinusOne, coef_zero']
    | succ n =>
      have prev (k : Fin (n+1)) : Shape (n-k.val) := ih _ (by omega)
      have positive (j : ℤ) : 0 ≤ coef (eulerianMinusOne (n+1)) j := by
        rw [recurrence]
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (gaussian_nonneg _ _) (term_nonneg _ _ _ (prev k).nonneg)
      have sym (j : ℤ) :
          coef (eulerianMinusOne (n+1)) j = coef (eulerianMinusOne (n+1)) (↑(n+1:ℕ)-j) := by
        rw [recurrence, recurrence]
        apply Finset.sum_congr rfl
        intro k _
        have hk := k.isLt
        have he := term_symm (n-k.val) k.val j (prev k).symm
        rw [show ((n-k.val : ℕ):ℤ)+k.val+1-j = ↑(n+1:ℕ)-j by omega] at he
        rw [he]
      refine ⟨positive, sym, ?_, ?_⟩
      · intro _
        rw [recurrence]
        have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n+1))))
          (f := fun k => gaussianMinusOne (n+1) (k.val+1) * term (n-k.val) k.val 0)
          (fun k _ => mul_nonneg (gaussian_nonneg _ _) (term_nonneg _ _ _ (prev k).nonneg))
          (Finset.mem_univ (Fin.last n))
        simpa only [Fin.val_last, Nat.sub_self, gaussian_diag, term_zero_row, one_mul] using h
      · intro j hj
        by_cases hneg : j < 0
        · have hzero : coef (eulerianMinusOne (n+1)) j = 0 := by rw [coef, if_neg (by omega)]
          rw [hzero]
          exact positive _
        by_cases mid : 2*j+1 = (n:ℤ)+1
        · have h := sym j
          rw [show ↑(n+1:ℕ)-j = j+1 by omega] at h
          exact h.le
        exact paired_rise n prev j (by omega) (by omega)

theorem unimodal : ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, m ≤ n ∧
      MonotoneOn (fun j => (eulerianMinusOne n).coeff j) (Set.Icc 0 m) ∧
      AntitoneOn (fun j => (eulerianMinusOne n).coeff j) (Set.Icc m n) := by
  intro n _
  have s := all_shapes n
  refine ⟨n/2, by omega, ?_, ?_⟩
  · intro i hi j hj hij
    have hj' := hj.2
    have h := slope_le s.symm s.inc (a := (i:ℤ)) (b := (j:ℤ)) (by omega) (by omega)
    simpa [coef] using h
  · intro i hi j hj hij
    by_cases he : i=j
    · subst j
      exact le_rfl
    have hi' := hi.1
    have h := slope_le s.symm s.inc (a := (n:ℤ)-j) (b := (n:ℤ)-i) (by omega) (by omega)
    rw [← s.symm j, ← s.symm i] at h
    simpa [coef] using h

end EulerianUnimodality

theorem OMA.solution : type_of% @OMA.S_mo_322848.main := EulerianUnimodality.unimodal
