import OMAStatements.S_mo_462606
import Mathlib

/-!
# Disproof of tensorization for the squared log-Sobolev inequality (MathOverflow 462606)

We take the 1D Laplacian-type operator L f b = 2 * (f b - f (!b)) on Bool -> ℝ.
It kills constants, is self-adjoint and positive semidefinite, and satisfies the 1D squared
log-Sobolev inequality for all positive f : Bool -> ℝ by elementary bounds using only
log t <= t - 1. On the n-dimensional hypercube Fin n -> Bool, for the product function
F(x) = ∏ i, g (x i) with g false = 1 and g true = exp 2, Cauchy-Schwarz shows that the
left-hand side grows quadratically in n whereas the right-hand side grows linearly in n,
yielding a contradiction at n = 400.
-/

namespace MO462606Proof

open OMA.S_mo_462606

/-- 1D self-adjoint PSD operator on Bool -> ℝ killing constants. -/
noncomputable def L : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun f b := 2 * (f b - f (!b))
  map_add' f g := by
    ext b
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma L_apply (f : Bool → ℝ) (b : Bool) : L f b = 2 * (f b - f (!b)) := rfl

lemma L_const : L (fun _ => 1) = 0 := by
  ext b
  simp [L_apply]

lemma L_symm (f g : Bool → ℝ) :
    expect1 (fun b => L f b * g b) = expect1 (fun b => f b * L g b) := by
  simp only [expect1, L_apply, Bool.not_false, Bool.not_true]
  ring

lemma L_quad (f : Bool → ℝ) :
    expect1 (fun b => L f b * f b) = (f false - f true) ^ 2 := by
  simp only [expect1, L_apply, Bool.not_false, Bool.not_true]
  ring

lemma L_psd (f : Bool → ℝ) : 0 ≤ expect1 (fun b => L f b * f b) := by
  rw [L_quad]
  exact sq_nonneg _

lemma sq_mul_log_sq_le (t : ℝ) (ht0 : 0 < t) (ht2 : t ^ 2 ≤ 2) :
    t ^ 2 * (Real.log t) ^ 2 ≤ 2 * (t - 1) ^ 2 := by
  rcases le_total 1 t with ht1 | ht1
  · have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    have hsq : (Real.log t) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    have h1 : t ^ 2 * (Real.log t) ^ 2 ≤ 2 * (Real.log t) ^ 2 :=
      mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
    linarith
  · have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    have hinv : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht0
    have hmul : t * (1 - t⁻¹) ≤ t * Real.log t :=
      mul_le_mul_of_nonneg_left hinv ht0.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ ht0.ne'] at hmul
    set y := t * Real.log t
    have hnonpos : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hlog_nonpos
    have hsq : y ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    have hsq_eq : y ^ 2 = t ^ 2 * (Real.log t) ^ 2 := mul_pow t (Real.log t) 2
    linarith [sq_nonneg (t - 1)]

lemma two_point_sq_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 = 2) :
    u ^ 2 * (Real.log u) ^ 2 + v ^ 2 * (Real.log v) ^ 2 ≤ 2 * (u - v) ^ 2 := by
  have hu2 : u ^ 2 ≤ 2 := by linarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ 2 := by linarith [sq_nonneg u]
  have h1 : u ^ 2 * (Real.log u) ^ 2 ≤ 2 * (u - 1) ^ 2 := sq_mul_log_sq_le u hu hu2
  have h2 : v ^ 2 * (Real.log v) ^ 2 ≤ 2 * (v - 1) ^ 2 := sq_mul_log_sq_le v hv hv2
  have hprod : (u - 1) * (v - 1) ≤ 0 := by
    rcases le_total u 1 with hu1 | hu1
    · have hu_sq : u ^ 2 ≤ 1 := by nlinarith
      have hv1 : 1 ≤ v := by nlinarith
      nlinarith
    · have hu_sq : 1 ≤ u ^ 2 := by nlinarith
      have hv1 : v ≤ 1 := by nlinarith
      nlinarith
  have halg : (u - v) ^ 2 - ((u - 1) ^ 2 + (v - 1) ^ 2) = -2 * ((u - 1) * (v - 1)) := by
    ring
  linarith

lemma L_sq_lsi (f : Bool → ℝ) (hf : ∀ b, 0 < f b) :
    expect1 (fun b => (f b) ^ 2 * (Real.log (f b / l2Norm1 f)) ^ 2) ≤
      expect1 (fun b => L f b * f b) := by
  set r := l2Norm1 f
  set a := f false
  set b := f true
  have ha : 0 < a := hf false
  have hb : 0 < b := hf true
  have hmean_pos : 0 < expect1 (fun x => (f x) ^ 2) := by
    simp only [expect1]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hmean_pos
  have hr_sq : r ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    change (Real.sqrt (expect1 (fun x => (f x) ^ 2))) ^ 2 = (f false ^ 2 + f true ^ 2) / 2
    rw [Real.sq_sqrt hmean_pos.le]
    rfl
  set u := a / r
  set v := b / r
  have hu : 0 < u := div_pos ha hr
  have hv : 0 < v := div_pos hb hr
  have huv : u ^ 2 + v ^ 2 = 2 := by
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    apply mul_right_cancel₀ hr2_ne
    dsimp only [u, v]
    rw [div_pow, div_pow, add_mul, div_mul_cancel₀ _ hr2_ne, div_mul_cancel₀ _ hr2_ne]
    linarith [hr_sq]
  have hbound : u ^ 2 * (Real.log u) ^ 2 + v ^ 2 * (Real.log v) ^ 2 ≤ 2 * (u - v) ^ 2 :=
    two_point_sq_bound u v hu hv huv
  have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)
  have hur : u * r = a := div_mul_cancel₀ a hr.ne'
  have hvr : v * r = b := div_mul_cancel₀ b hr.ne'
  have hlhs : (u ^ 2 * (Real.log u) ^ 2 + v ^ 2 * (Real.log v) ^ 2) * (r ^ 2 / 2) =
      expect1 (fun x => (f x) ^ 2 * (Real.log (f x / l2Norm1 f)) ^ 2) := by
    have h1 : u ^ 2 * r ^ 2 = a ^ 2 := by rw [← mul_pow, hur]
    have h2 : v ^ 2 * r ^ 2 = b ^ 2 := by rw [← mul_pow, hvr]
    simp only [expect1]
    calc
      (u ^ 2 * (Real.log u) ^ 2 + v ^ 2 * (Real.log v) ^ 2) * (r ^ 2 / 2)
          = (u ^ 2 * r ^ 2 * (Real.log u) ^ 2 + v ^ 2 * r ^ 2 * (Real.log v) ^ 2) / 2 := by ring
      _ = (a ^ 2 * (Real.log (a / r)) ^ 2 + b ^ 2 * (Real.log (b / r)) ^ 2) / 2 := by
          rw [h1, h2]
  have hrhs : 2 * (u - v) ^ 2 * (r ^ 2 / 2) = expect1 (fun x => L f x * f x) := by
    rw [L_quad]
    calc
      2 * (u - v) ^ 2 * (r ^ 2 / 2) = ((u - v) * r) ^ 2 := by ring
      _ = (u * r - v * r) ^ 2 := by rw [sub_mul]
      _ = (a - b) ^ 2 := by rw [hur, hvr]
  linarith

lemma sum_bool_eq (φ : Bool → ℝ) : ∑ b : Bool, φ b = φ false + φ true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [h, Finset.sum_pair Bool.false_ne_true]

lemma sum_bool_eq_two_mul_expect1 (φ : Bool → ℝ) :
    ∑ b : Bool, φ b = 2 * expect1 φ := by
  rw [sum_bool_eq, expect1]
  ring

lemma prod_univ_split {n : ℕ} (k : Fin n) (a : Fin n → ℝ) :
    ∏ i : Fin n, a i = a k * ∏ i ∈ Finset.univ.erase k, a i := by
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  rw [Finset.prod_insert (Finset.notMem_erase k Finset.univ)]

lemma expect_sum {n : ℕ} (t : (Fin n → Bool) → Fin n → ℝ) :
    expect (fun x => ∑ k : Fin n, t x k) = ∑ k : Fin n, expect (fun x => t x k) := by
  unfold expect
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp only [div_eq_mul_inv]

lemma expect_prod (n : ℕ) (ψ : Bool → ℝ) :
    expect (fun x : Fin n → Bool => ∏ i : Fin n, ψ (x i)) = (expect1 ψ) ^ n := by
  unfold expect
  have hsum : ∑ x : Fin n → Bool, ∏ i : Fin n, ψ (x i) = (∑ b : Bool, ψ b) ^ n :=
    (Fintype.sum_pow ψ n).symm
  rw [hsum, sum_bool_eq_two_mul_expect1, mul_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [mul_div_cancel_left₀ _ h2]

lemma expect_single_coord {n : ℕ} (k : Fin n) (φ ψ : Bool → ℝ) :
    expect (fun x : Fin n → Bool => φ (x k) * ∏ i ∈ Finset.univ.erase k, ψ (x i)) =
      expect1 φ * (expect1 ψ) ^ (n - 1) := by
  unfold expect
  let h : Fin n → Bool → ℝ := fun i b => if i = k then φ b else ψ b
  have hps : ∏ i : Fin n, ∑ b : Bool, h i b = ∑ x : Fin n → Bool, ∏ i : Fin n, h i (x i) :=
    Fintype.prod_sum h
  have hrhs_eq :
      ∑ x : Fin n → Bool, ∏ i : Fin n, h i (x i) =
        ∑ x : Fin n → Bool, φ (x k) * ∏ i ∈ Finset.univ.erase k, ψ (x i) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_univ_split k]
    congr 1
    · simp [h]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [h, hik]
  have hlhs_eq :
      ∏ i : Fin n, ∑ b : Bool, h i b =
        (∑ b : Bool, φ b) * (∑ b : Bool, ψ b) ^ (n - 1) := by
    rw [prod_univ_split k]
    have hk : ∑ b : Bool, h k b = ∑ b : Bool, φ b := by simp [h]
    have hrest :
        ∏ i ∈ Finset.univ.erase k, ∑ b : Bool, h i b =
          ∏ _i ∈ Finset.univ.erase k, ∑ b : Bool, ψ b := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [h, hik]
    rw [hk, hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  have hsum :
      ∑ x : Fin n → Bool, φ (x k) * ∏ i ∈ Finset.univ.erase k, ψ (x i) =
        (∑ b : Bool, φ b) * (∑ b : Bool, ψ b) ^ (n - 1) := by
    rw [← hrhs_eq, ← hps, hlhs_eq]
  rw [hsum, sum_bool_eq_two_mul_expect1, sum_bool_eq_two_mul_expect1, mul_pow]
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc
    2 * expect1 φ * (2 ^ (n - 1) * expect1 ψ ^ (n - 1)) / 2 ^ n
        = ((2 * (2 : ℝ) ^ (n - 1)) * (expect1 φ * expect1 ψ ^ (n - 1))) / 2 ^ n := by ring
    _ = (2 ^ n * (expect1 φ * expect1 ψ ^ (n - 1))) / 2 ^ n := by rw [h2pow]
    _ = expect1 φ * expect1 ψ ^ (n - 1) := mul_div_cancel_left₀ _ h2ne

lemma expect_cauchy_schwarz {n : ℕ} (a b : (Fin n → Bool) → ℝ) :
    (expect (fun x => a x * b x)) ^ 2 ≤
      expect (fun x => (a x) ^ 2) * expect (fun x => (b x) ^ 2) := by
  unfold expect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool)) a b
  have hinv : 0 ≤ (((2 : ℝ) ^ n) ^ 2)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcs hinv
  have hl : (∑ x : Fin n → Bool, a x * b x) ^ 2 * (((2 : ℝ) ^ n) ^ 2)⁻¹ =
      ((∑ x : Fin n → Bool, a x * b x) / (2 : ℝ) ^ n) ^ 2 := by
    rw [div_pow, div_eq_mul_inv]
  have hr : (∑ x : Fin n → Bool, a x ^ 2) * (∑ x : Fin n → Bool, b x ^ 2) * (((2 : ℝ) ^ n) ^ 2)⁻¹ =
      ((∑ x : Fin n → Bool, a x ^ 2) / (2 : ℝ) ^ n) * ((∑ x : Fin n → Bool, b x ^ 2) / (2 : ℝ) ^ n) := by
    simp only [div_eq_mul_inv, sq, mul_inv]
    ring
  linarith

/-- 1D factor function for the product counterexample. -/
noncomputable def g (b : Bool) : ℝ :=
  if b then Real.exp 2 else 1

/-- Product test function on Fin n -> Bool. -/
noncomputable def F (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, g (x i)

lemma g_pos (b : Bool) : 0 < g b := by
  cases b
  · simp [g]
  · simp [g, Real.exp_pos]

lemma F_pos (n : ℕ) (x : Fin n → Bool) : 0 < F n x :=
  Finset.prod_pos fun i _ => g_pos (x i)

lemma m_pos : 0 < expect1 (fun b => (g b) ^ 2) := by
  simp only [expect1]
  have h0 : 0 < (g false) ^ 2 := sq_pos_of_pos (g_pos false)
  have h1 : 0 < (g true) ^ 2 := sq_pos_of_pos (g_pos true)
  linarith

lemma expect_F_sq (n : ℕ) :
    expect (fun x : Fin n → Bool => (F n x) ^ 2) = (expect1 (fun b => (g b) ^ 2)) ^ n := by
  have hfun : (fun x : Fin n → Bool => (F n x) ^ 2) =
      (fun x : Fin n → Bool => ∏ i : Fin n, (g (x i)) ^ 2) := by
    funext x
    unfold F
    exact (Finset.prod_pow Finset.univ 2 (fun i => g (x i))).symm
  rw [hfun]
  exact expect_prod n (fun b => (g b) ^ 2)

lemma l2Norm_F (n : ℕ) : l2Norm (F n) = (l2Norm1 g) ^ n := by
  unfold l2Norm l2Norm1
  rw [expect_F_sq]
  have hm : 0 ≤ expect1 (fun b => (g b) ^ 2) := le_of_lt m_pos
  rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hm n) (pow_nonneg (Real.sqrt_nonneg _) n)]
  rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hm]

lemma F_update_eq {n : ℕ} (x : Fin n → Bool) (k : Fin n) :
    (fun b : Bool => F n (Function.update x k b)) =
      (∏ i ∈ Finset.univ.erase k, g (x i)) • g := by
  funext b
  simp only [F, Pi.smul_apply, smul_eq_mul]
  rw [prod_univ_split k, Function.update_self]
  have hrest :
      ∏ i ∈ Finset.univ.erase k, g (Function.update x k b i) =
        ∏ i ∈ Finset.univ.erase k, g (x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hik]
  rw [hrest, mul_comm]

lemma expect_tensorSum_F (n : ℕ) :
    expect (fun x : Fin n → Bool => tensorSum (fun _ => L) (F n) x * F n x) =
      (n : ℝ) * (expect1 (fun b => L g b * g b) * (expect1 (fun b => (g b) ^ 2)) ^ (n - 1)) := by
  have hfun :
      (fun x : Fin n → Bool => tensorSum (fun _ => L) (F n) x * F n x) =
        (fun x : Fin n → Bool =>
          ∑ k : Fin n, (L g (x k) * g (x k)) * ∏ i ∈ Finset.univ.erase k, (g (x i)) ^ 2) := by
    funext x
    unfold tensorSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F_update_eq x k, map_smul, Pi.smul_apply, smul_eq_mul]
    have hFx : F n x = g (x k) * ∏ i ∈ Finset.univ.erase k, g (x i) := by
      unfold F
      exact prod_univ_split k (fun i => g (x i))
    rw [hFx, Finset.prod_pow (Finset.univ.erase k) 2 (fun i => g (x i))]
    ring
  rw [hfun, expect_sum]
  have hconst :
      ∑ k : Fin n, expect (fun x : Fin n → Bool =>
        (L g (x k) * g (x k)) * ∏ i ∈ Finset.univ.erase k, (g (x i)) ^ 2) =
      ∑ _k : Fin n, expect1 (fun b => L g b * g b) * (expect1 (fun b => (g b) ^ 2)) ^ (n - 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact expect_single_coord k (fun b => L g b * g b) (fun b => (g b) ^ 2)
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma log_F_div_l2Norm (n : ℕ) (x : Fin n → Bool) :
    Real.log (F n x / l2Norm (F n)) = ∑ k : Fin n, Real.log (g (x k) / l2Norm1 g) := by
  have hl1 : 0 < l2Norm1 g := Real.sqrt_pos.mpr m_pos
  have hFne : F n x ≠ 0 := (F_pos n x).ne'
  have hlne : l2Norm (F n) ≠ 0 := by
    rw [l2Norm_F]
    exact pow_ne_zero n hl1.ne'
  rw [Real.log_div hFne hlne, l2Norm_F, Real.log_pow]
  have hlogF : Real.log (F n x) = ∑ k : Fin n, Real.log (g (x k)) := by
    unfold F
    exact Real.log_prod fun k _ => (g_pos (x k)).ne'
  rw [hlogF]
  have hrhs : ∑ k : Fin n, Real.log (g (x k) / l2Norm1 g) =
      (∑ k : Fin n, Real.log (g (x k))) - (n : ℝ) * Real.log (l2Norm1 g) := by
    have hterm : ∀ k : Fin n,
        Real.log (g (x k) / l2Norm1 g) = Real.log (g (x k)) - Real.log (l2Norm1 g) :=
      fun k => Real.log_div (g_pos (x k)).ne' hl1.ne'
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hrhs]

lemma expect_F_sq_mul_log (n : ℕ) :
    expect (fun x : Fin n → Bool => (F n x) ^ 2 * Real.log (F n x / l2Norm (F n))) =
      (n : ℝ) * (expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) *
        (expect1 (fun b => (g b) ^ 2)) ^ (n - 1)) := by
  have hfun :
      (fun x : Fin n → Bool => (F n x) ^ 2 * Real.log (F n x / l2Norm (F n))) =
        (fun x : Fin n → Bool =>
          ∑ k : Fin n, ((g (x k)) ^ 2 * Real.log (g (x k) / l2Norm1 g)) *
            ∏ i ∈ Finset.univ.erase k, (g (x i)) ^ 2) := by
    funext x
    rw [log_F_div_l2Norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hF2 : (F n x) ^ 2 = (g (x k)) ^ 2 * ∏ i ∈ Finset.univ.erase k, (g (x i)) ^ 2 := by
      unfold F
      rw [← Finset.prod_pow Finset.univ 2 (fun i => g (x i))]
      exact prod_univ_split k (fun i => (g (x i)) ^ 2)
    rw [hF2]
    ring
  rw [hfun, expect_sum]
  have hconst :
      ∑ k : Fin n, expect (fun x : Fin n → Bool =>
        ((g (x k)) ^ 2 * Real.log (g (x k) / l2Norm1 g)) *
          ∏ i ∈ Finset.univ.erase k, (g (x i)) ^ 2) =
      ∑ _k : Fin n, expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) *
        (expect1 (fun b => (g b) ^ 2)) ^ (n - 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact expect_single_coord k (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) (fun b => (g b) ^ 2)
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma q_le_two_mul_m :
    expect1 (fun b => L g b * g b) ≤ 2 * expect1 (fun b => (g b) ^ 2) := by
  rw [L_quad]
  have hg0 : g false = 1 := by simp [g]
  have hg1 : g true = Real.exp 2 := by simp [g]
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  simp only [expect1, hg0, hg1]
  nlinarith

lemma e1_eq :
    expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) =
      Real.exp 4 - expect1 (fun b => (g b) ^ 2) * Real.log (expect1 (fun b => (g b) ^ 2)) / 2 := by
  set m := expect1 (fun b => (g b) ^ 2)
  have hm_pos : 0 < m := m_pos
  have hl1_pos : 0 < l2Norm1 g := Real.sqrt_pos.mpr hm_pos
  have hlog_l1 : Real.log (l2Norm1 g) = Real.log m / 2 := by
    unfold l2Norm1
    exact Real.log_sqrt hm_pos.le
  have hexp4 : (Real.exp 2) ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hg0 : g false = 1 := by simp [g]
  have hg1 : g true = Real.exp 2 := by simp [g]
  have hm_val : m = (1 + Real.exp 4) / 2 := by
    dsimp only [m]
    simp only [expect1, hg0, hg1, one_pow, hexp4]
  have h0 : Real.log (g false / l2Norm1 g) = -Real.log m / 2 := by
    rw [hg0, Real.log_div one_ne_zero hl1_pos.ne', Real.log_one, hlog_l1]
    ring
  have h1 : Real.log (g true / l2Norm1 g) = 2 - Real.log m / 2 := by
    rw [hg1, Real.log_div (Real.exp_pos 2).ne' hl1_pos.ne', Real.log_exp, hlog_l1]
  simp only [expect1]
  rw [h0, h1, hg0, hg1, one_pow, hexp4, hm_val]
  ring

lemma m_le_thirteen_mul_e1 :
    expect1 (fun b => (g b) ^ 2) ≤
      13 * expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) := by
  set m := expect1 (fun b => (g b) ^ 2)
  have hm_pos : 0 < m := m_pos
  have hexp4 : (Real.exp 2) ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hg0 : g false = 1 := by simp [g]
  have hg1 : g true = Real.exp 2 := by simp [g]
  have hm_val : m = (1 + Real.exp 4) / 2 := by
    dsimp only [m]
    simp only [expect1, hg0, hg1, one_pow, hexp4]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hA16 : (16 : ℝ) ≤ Real.exp 4 := by
    rw [← hexp4]
    nlinarith
  have hm_le : m ≤ (3 / 5 : ℝ) * Real.exp 4 := by
    linarith [hm_val, hA16]
  have hlog_m : Real.log m ≤ 18 / 5 := by
    have h1 : Real.log m ≤ Real.log ((3 / 5 : ℝ) * Real.exp 4) :=
      Real.log_le_log hm_pos hm_le
    have h2 : Real.log ((3 / 5 : ℝ) * Real.exp 4) = Real.log (3 / 5 : ℝ) + 4 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 4).ne', Real.log_exp]
    have h3 : Real.log (3 / 5 : ℝ) ≤ (3 / 5 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have he1 : expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g)) =
      Real.exp 4 - m * Real.log m / 2 := e1_eq
  have hmlog : m * Real.log m ≤ m * (18 / 5) :=
    mul_le_mul_of_nonneg_left hlog_m hm_pos.le
  linarith [he1, hm_val, hA16, hmlog]

lemma contradiction
    (h1 : expect (fun x : Fin 400 → Bool =>
        (F 400 x) ^ 2 * (Real.log (F 400 x / l2Norm (F 400))) ^ 2) ≤
      expect (fun x : Fin 400 → Bool =>
        tensorSum (fun _ => L) (F 400) x * F 400 x)) : False := by
  set m := expect1 (fun b => (g b) ^ 2)
  set e1 := expect1 (fun b => (g b) ^ 2 * Real.log (g b / l2Norm1 g))
  set q := expect1 (fun b => L g b * g b)
  have hm_pos : 0 < m := m_pos
  have hcs := expect_cauchy_schwarz (n := 400)
    (fun x => F 400 x)
    (fun x => F 400 x * Real.log (F 400 x / l2Norm (F 400)))
  have hcast : ((400 : ℕ) : ℝ) = (400 : ℝ) := by norm_num
  have hsub : (400 : ℕ) - 1 = 399 := rfl
  have hlhs_cs :
      expect (fun x : Fin 400 → Bool =>
        F 400 x * (F 400 x * Real.log (F 400 x / l2Norm (F 400)))) =
      (400 : ℝ) * (e1 * m ^ 399) := by
    have hfun :
        (fun x : Fin 400 → Bool =>
          F 400 x * (F 400 x * Real.log (F 400 x / l2Norm (F 400)))) =
        (fun x : Fin 400 → Bool =>
          (F 400 x) ^ 2 * Real.log (F 400 x / l2Norm (F 400))) := by
      funext x
      ring
    rw [hfun]
    have h := expect_F_sq_mul_log 400
    rw [hcast, hsub] at h
    exact h
  have hrhs_cs_sq :
      expect (fun x : Fin 400 → Bool =>
        (F 400 x * Real.log (F 400 x / l2Norm (F 400))) ^ 2) =
      expect (fun x : Fin 400 → Bool =>
        (F 400 x) ^ 2 * (Real.log (F 400 x / l2Norm (F 400))) ^ 2) := by
    congr 1
    funext x
    ring
  have hF2 : expect (fun x : Fin 400 → Bool => (F 400 x) ^ 2) = m ^ 400 :=
    expect_F_sq 400
  have hts :
      expect (fun x : Fin 400 → Bool => tensorSum (fun _ => L) (F 400) x * F 400 x) =
        (400 : ℝ) * (q * m ^ 399) := by
    have h := expect_tensorSum_F 400
    rw [hcast, hsub] at h
    exact h
  rw [hlhs_cs, hrhs_cs_sq, hF2] at hcs
  rw [hts] at h1
  have hcomb : ((400 : ℝ) * (e1 * m ^ 399)) ^ 2 ≤ m ^ 400 * ((400 : ℝ) * (q * m ^ 399)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left h1 (pow_nonneg hm_pos.le 400))
  have hpow_pos : 0 < (m ^ 399) ^ 2 := sq_pos_of_pos (pow_pos hm_pos 399)
  have hfac : (400 : ℝ) ^ 2 * e1 ^ 2 * (m ^ 399) ^ 2 ≤
      (400 : ℝ) * q * m * (m ^ 399) ^ 2 := by
    have hl : ((400 : ℝ) * (e1 * m ^ 399)) ^ 2 = (400 : ℝ) ^ 2 * e1 ^ 2 * (m ^ 399) ^ 2 := by
      ring
    have hr : m ^ 400 * ((400 : ℝ) * (q * m ^ 399)) = (400 : ℝ) * q * m * (m ^ 399) ^ 2 := by
      have hm400 : m ^ 400 = m * m ^ 399 := pow_succ' m 399
      rw [hm400]
      ring
    linarith
  have hcancel : (400 : ℝ) ^ 2 * e1 ^ 2 ≤ (400 : ℝ) * q * m :=
    le_of_mul_le_mul_right hfac hpow_pos
  have hq : q ≤ 2 * m := q_le_two_mul_m
  have he1 : m ≤ 13 * e1 := m_le_thirteen_mul_e1
  have hm2_le : m ^ 2 ≤ 169 * e1 ^ 2 := by nlinarith
  have hqm_le : q * m ≤ 2 * m ^ 2 := by nlinarith
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  linarith

end MO462606Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462606.main) := by
  intro hmain
  exact MO462606Proof.contradiction
    (hmain 400 (fun _ => MO462606Proof.L)
      (fun _ => MO462606Proof.L_const)
      (fun _ => MO462606Proof.L_symm)
      (fun _ => MO462606Proof.L_psd)
      (fun _ => MO462606Proof.L_sq_lsi)
      (MO462606Proof.F 400)
      (MO462606Proof.F_pos 400))
