import OMAStatements.S_mo_98703
import Mathlib

open OMA.S_mo_98703

private lemma entry_le_one {n m : ℕ} {B : Fin n → Fin m → ℝ}
    (hB : IsPosDoublyStochastic B) (i : Fin n) (k : Fin m) : B i k ≤ 1 := by
  have h1 : B i k ≤ ∑ k', B i k' :=
    Finset.single_le_sum (fun k' _ => (hB.1 i k').le) (Finset.mem_univ k)
  linarith [hB.2.1 i]

private lemma term_nonpos {n m : ℕ} {w B : Fin n → Fin m → ℝ}
    (hw : ∀ i k, 0 < w i k) (hB : IsPosDoublyStochastic B) (i : Fin n) (k : Fin m) :
    w i k * Real.log (B i k) ≤ 0 := by
  have hlog : Real.log (B i k) ≤ 0 := Real.log_nonpos (hB.1 i k).le (entry_le_one hB i k)
  exact mul_nonpos_of_nonneg_of_nonpos (hw i k).le hlog

private lemma obj_le_term {n m : ℕ} {w B : Fin n → Fin m → ℝ}
    (hw : ∀ i k, 0 < w i k) (hB : IsPosDoublyStochastic B) (i : Fin n) (k : Fin m) :
    emissionObj w B ≤ w i k * Real.log (B i k) := by
  unfold emissionObj
  have h1 : ∑ j : Fin n, ∑ l : Fin m, w j l * Real.log (B j l) ≤
      ∑ l : Fin m, w i l * Real.log (B i l) := by
    have hneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ∑ l : Fin m, w j l * Real.log (B j l) ≤ 0 :=
      fun j _ => Finset.sum_nonpos (fun l _ => term_nonpos hw hB j l)
    have h := Finset.single_le_sum (f := fun j => -(∑ l : Fin m, w j l * Real.log (B j l)))
      (fun j hj => neg_nonneg.mpr (hneg j hj)) (Finset.mem_univ i)
    simp only [Finset.sum_neg_distrib] at h
    linarith
  have h2 : ∑ l : Fin m, w i l * Real.log (B i l) ≤ w i k * Real.log (B i k) := by
    have h := Finset.single_le_sum (f := fun l => -(w i l * Real.log (B i l)))
      (fun l _ => neg_nonneg.mpr (term_nonpos hw hB i l)) (Finset.mem_univ k)
    simp only [Finset.sum_neg_distrib] at h
    linarith
  linarith

private lemma sum_diff_mul_lagrange {n : ℕ} {B B' : Fin n → Fin n → ℝ}
    (hB : IsPosDoublyStochastic B) (hB' : IsPosDoublyStochastic B')
    (lam mu : Fin n → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n, (lam i + mu k) * (B' i k - B i k) = 0 := by
  have hsplit : ∑ i : Fin n, ∑ k : Fin n, (lam i + mu k) * (B' i k - B i k) =
      (∑ i : Fin n, lam i * (∑ k : Fin n, (B' i k - B i k))) +
      (∑ k : Fin n, mu k * (∑ i : Fin n, (B' i k - B i k))) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
  rw [hsplit]
  have hrow : ∀ i : Fin n, ∑ k : Fin n, (B' i k - B i k) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, hB'.2.1 i, hB.2.1 i, sub_self]
  have hcol : ∀ k : Fin n, ∑ i : Fin n, (B' i k - B i k) = 0 := by
    intro k
    rw [Finset.sum_sub_distrib, hB'.2.2 k, hB.2.2 k, sub_self]
  simp [hrow, hcol]

private lemma lagrange_suff_le {n : ℕ} {w B B' : Fin n → Fin n → ℝ}
    {lam mu : Fin n → ℝ}
    (hw : ∀ i k, 0 < w i k)
    (hB : IsPosDoublyStochastic B) (hB' : IsPosDoublyStochastic B')
    (hpos : ∀ i k, 0 < lam i + mu k)
    (heq : ∀ i k, B i k = w i k / (lam i + mu k)) :
    emissionObj w B' ≤ emissionObj w B := by
  have hdiff : emissionObj w B' - emissionObj w B ≤ 0 := by
    unfold emissionObj
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i k : Fin n,
        w i k * Real.log (B' i k) - w i k * Real.log (B i k) ≤
        (lam i + mu k) * (B' i k - B i k) := by
      intro i k
      have hBik := hB.1 i k
      have hB'ik := hB'.1 i k
      have hwik := hw i k
      have hlm := hpos i k
      have hlog : Real.log (B' i k) - Real.log (B i k) = Real.log (B' i k / B i k) :=
        (Real.log_div hB'ik.ne' hBik.ne').symm
      have hle : Real.log (B' i k / B i k) ≤ B' i k / B i k - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hB'ik hBik)
      have hmul : w i k * (B' i k / B i k - 1) = (lam i + mu k) * (B' i k - B i k) := by
        rw [heq i k]
        field_simp [hlm.ne', hwik.ne']
      calc w i k * Real.log (B' i k) - w i k * Real.log (B i k)
          = w i k * (Real.log (B' i k) - Real.log (B i k)) := by ring
        _ = w i k * Real.log (B' i k / B i k) := by rw [hlog]
        _ ≤ w i k * (B' i k / B i k - 1) := mul_le_mul_of_nonneg_left hle hwik.le
        _ = (lam i + mu k) * (B' i k - B i k) := hmul
    calc ∑ i : Fin n, (∑ k : Fin n, w i k * Real.log (B' i k) -
            ∑ k : Fin n, w i k * Real.log (B i k))
        = ∑ i : Fin n, ∑ k : Fin n, (w i k * Real.log (B' i k) - w i k * Real.log (B i k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, ∑ k : Fin n, (lam i + mu k) * (B' i k - B i k) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k
      _ = 0 := sum_diff_mul_lagrange hB hB' lam mu
  linarith

private lemma lagrange_suff_lt {n : ℕ} {w B B' : Fin n → Fin n → ℝ}
    {lam mu : Fin n → ℝ}
    (hw : ∀ i k, 0 < w i k)
    (hB : IsPosDoublyStochastic B) (hB' : IsPosDoublyStochastic B')
    (hpos : ∀ i k, 0 < lam i + mu k)
    (heq : ∀ i k, B i k = w i k / (lam i + mu k))
    (hne : B' ≠ B) :
    emissionObj w B' < emissionObj w B := by
  have hex : ∃ i₀ k₀ : Fin n, B' i₀ k₀ ≠ B i₀ k₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun i => funext fun k => h i k)
  rcases hex with ⟨i₀, k₀, hne₀⟩
  have hdiff : emissionObj w B' - emissionObj w B < 0 := by
    unfold emissionObj
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i k : Fin n,
        w i k * Real.log (B' i k) - w i k * Real.log (B i k) ≤
        (lam i + mu k) * (B' i k - B i k) := by
      intro i k
      have hBik := hB.1 i k
      have hB'ik := hB'.1 i k
      have hwik := hw i k
      have hlm := hpos i k
      have hlog : Real.log (B' i k) - Real.log (B i k) = Real.log (B' i k / B i k) :=
        (Real.log_div hB'ik.ne' hBik.ne').symm
      have hle : Real.log (B' i k / B i k) ≤ B' i k / B i k - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hB'ik hBik)
      have hmul : w i k * (B' i k / B i k - 1) = (lam i + mu k) * (B' i k - B i k) := by
        rw [heq i k]
        field_simp [hlm.ne', hwik.ne']
      calc w i k * Real.log (B' i k) - w i k * Real.log (B i k)
          = w i k * (Real.log (B' i k) - Real.log (B i k)) := by ring
        _ = w i k * Real.log (B' i k / B i k) := by rw [hlog]
        _ ≤ w i k * (B' i k / B i k - 1) := mul_le_mul_of_nonneg_left hle hwik.le
        _ = (lam i + mu k) * (B' i k - B i k) := hmul
    have hstrict : w i₀ k₀ * Real.log (B' i₀ k₀) - w i₀ k₀ * Real.log (B i₀ k₀) <
        (lam i₀ + mu k₀) * (B' i₀ k₀ - B i₀ k₀) := by
      have hBik := hB.1 i₀ k₀
      have hB'ik := hB'.1 i₀ k₀
      have hwik := hw i₀ k₀
      have hlm := hpos i₀ k₀
      have hdiv_ne : B' i₀ k₀ / B i₀ k₀ ≠ 1 := by
        intro h
        exact hne₀ ((div_eq_one_iff_eq hBik.ne').mp h)
      have hlog : Real.log (B' i₀ k₀) - Real.log (B i₀ k₀) = Real.log (B' i₀ k₀ / B i₀ k₀) :=
        (Real.log_div hB'ik.ne' hBik.ne').symm
      have hlt : Real.log (B' i₀ k₀ / B i₀ k₀) < B' i₀ k₀ / B i₀ k₀ - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hB'ik hBik) hdiv_ne
      have hmul : w i₀ k₀ * (B' i₀ k₀ / B i₀ k₀ - 1) =
          (lam i₀ + mu k₀) * (B' i₀ k₀ - B i₀ k₀) := by
        rw [heq i₀ k₀]
        field_simp [hlm.ne', hwik.ne']
      calc w i₀ k₀ * Real.log (B' i₀ k₀) - w i₀ k₀ * Real.log (B i₀ k₀)
          = w i₀ k₀ * (Real.log (B' i₀ k₀) - Real.log (B i₀ k₀)) := by ring
        _ = w i₀ k₀ * Real.log (B' i₀ k₀ / B i₀ k₀) := by rw [hlog]
        _ < w i₀ k₀ * (B' i₀ k₀ / B i₀ k₀ - 1) := mul_lt_mul_of_pos_left hlt hwik
        _ = (lam i₀ + mu k₀) * (B' i₀ k₀ - B i₀ k₀) := hmul
    calc ∑ i : Fin n, (∑ k : Fin n, w i k * Real.log (B' i k) -
            ∑ k : Fin n, w i k * Real.log (B i k))
        = ∑ i : Fin n, ∑ k : Fin n, (w i k * Real.log (B' i k) - w i k * Real.log (B i k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
      _ < ∑ i : Fin n, ∑ k : Fin n, (lam i + mu k) * (B' i k - B i k) := by
          refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun k _ => hterm i k) ?_
          refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
          exact Finset.sum_lt_sum (fun k _ => hterm i₀ k) ⟨k₀, Finset.mem_univ k₀, hstrict⟩
      _ = 0 := sum_diff_mul_lagrange hB hB' lam mu
  linarith

private lemma lagrange_nec {n : ℕ} (hn : 0 < n) {w B : Fin n → Fin n → ℝ}
    (hw : ∀ i k, 0 < w i k)
    (hB : IsPosDoublyStochastic B)
    (hmax : ∀ B', IsPosDoublyStochastic B' → emissionObj w B' ≤ emissionObj w B) :
    ∃ (lam mu : Fin n → ℝ),
      (∀ i k, 0 < lam i + mu k) ∧
      ∀ i k, B i k = w i k / (lam i + mu k) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hne_prod : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i0, i0), Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne_prod (fun p : Fin n × Fin n => B p.1 p.2)
  have hm : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hB.1 p.1 p.2
  have hm_le : ∀ a b : Fin n, m ≤ B a b := fun a b =>
    Finset.inf'_le (fun p : Fin n × Fin n => B p.1 p.2) (Finset.mem_univ (a, b))
  have hstation : ∀ i k : Fin n,
      w i k / B i k - w i i0 / B i i0 - w i0 k / B i0 k + w i0 i0 / B i0 i0 = 0 := by
    intro i k
    let H : Fin n → Fin n → ℝ := fun a b =>
      ((if a = i then (1 : ℝ) else 0) - (if a = i0 then 1 else 0)) *
      ((if b = k then (1 : ℝ) else 0) - (if b = i0 then 1 else 0))
    have hH_abs : ∀ a b : Fin n, |H a b| ≤ 1 := by
      intro a b
      dsimp only [H]
      split_ifs <;> norm_num
    have hH_row : ∀ a : Fin n, ∑ b : Fin n, H a b = 0 := by
      intro a
      dsimp only [H]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    have hH_col : ∀ b : Fin n, ∑ a : Fin n, H a b = 0 := by
      intro b
      dsimp only [H]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp
    let f : ℝ → ℝ := fun t => emissionObj w (fun a b => B a b + t * H a b)
    have hloc : IsLocalMax f 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hm) hm] with t ht
      have hBt : IsPosDoublyStochastic (fun a b => B a b + t * H a b) := by
        refine ⟨?_, ?_, ?_⟩
        · intro a b
          have habs : |t * H a b| < m := by
            rw [abs_mul]
            have ht_abs : |t| < m := abs_lt.mpr ht
            calc |t| * |H a b| ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hH_abs a b) (abs_nonneg t)
              _ = |t| := mul_one _
              _ < m := ht_abs
          have hge : -(t * H a b) ≤ |t * H a b| := neg_le_abs _
          linarith [hm_le a b]
        · intro a
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hH_row a, hB.2.1 a]
          ring
        · intro b
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hH_col b, hB.2.2 b]
          ring
      simpa [f] using hmax _ hBt
    have hderiv : HasDerivAt f (∑ a : Fin n, ∑ b : Fin n, w a b * (H a b / B a b)) 0 := by
      have hterm : ∀ a b : Fin n,
          HasDerivAt (fun t => w a b * Real.log (B a b + t * H a b))
            (w a b * (H a b / B a b)) 0 := by
        intro a b
        have hlin : HasDerivAt (fun t => B a b + t * H a b) (H a b) 0 := by
          have h1 : HasDerivAt (fun t => t * H a b) (1 * H a b) 0 :=
            (hasDerivAt_id (0 : ℝ)).mul_const (H a b)
          simpa using h1.const_add (B a b)
        have hlog : HasDerivAt (fun t => Real.log (B a b + t * H a b)) (H a b / B a b) 0 := by
          have hne0 : B a b + 0 * H a b ≠ 0 := by
            simpa using (hB.1 a b).ne'
          simpa using hlin.log hne0
        exact hlog.const_mul (w a b)
      have hsum : HasDerivAt (fun t => ∑ a : Fin n, ∑ b : Fin n,
            w a b * Real.log (B a b + t * H a b))
          (∑ a : Fin n, ∑ b : Fin n, w a b * (H a b / B a b)) 0 := by
        refine HasDerivAt.fun_sum fun a _ => ?_
        exact HasDerivAt.fun_sum fun b _ => hterm a b
      exact hsum
    have hzero : ∑ a : Fin n, ∑ b : Fin n, w a b * (H a b / B a b) = 0 :=
      hloc.hasDerivAt_eq_zero hderiv
    have heval : ∑ a : Fin n, ∑ b : Fin n, w a b * (H a b / B a b) =
        w i k / B i k - w i i0 / B i i0 - w i0 k / B i0 k + w i0 i0 / B i0 i0 := by
      have hrew : ∀ a b : Fin n, w a b * (H a b / B a b) =
          (if a = i then (if b = k then w a b / B a b else 0) else 0) -
          (if a = i then (if b = i0 then w a b / B a b else 0) else 0) -
          (if a = i0 then (if b = k then w a b / B a b else 0) else 0) +
          (if a = i0 then (if b = i0 then w a b / B a b else 0) else 0) := by
        intro a b
        dsimp only [H]
        split_ifs <;> ring
      simp_rw [hrew]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']
    linarith
  refine ⟨fun i => w i i0 / B i i0, fun k => w i0 k / B i0 k - w i0 i0 / B i0 i0, ?_, ?_⟩
  · intro i k
    have h := hstation i k
    have hpos_div : 0 < w i k / B i k := div_pos (hw i k) (hB.1 i k)
    linarith
  · intro i k
    have h := hstation i k
    have hsum_eq : w i i0 / B i i0 + (w i0 k / B i0 k - w i0 i0 / B i0 i0) = w i k / B i k := by
      linarith
    rw [hsum_eq]
    have hwik := (hw i k).ne'
    have hBik := (hB.1 i k).ne'
    field_simp [hwik, hBik]

private lemma exists_maximizer {n : ℕ} (hn : 0 < n) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i k, 0 < w i k) :
    ∃ B : Fin n → Fin n → ℝ,
      IsPosDoublyStochastic B ∧
      ∀ B', IsPosDoublyStochastic B' → emissionObj w B' ≤ emissionObj w B := by
  let i0 : Fin n := ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Fin n → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹
  have hU : IsPosDoublyStochastic U := by
    refine ⟨fun _ _ => inv_pos.mpr hn_pos, ?_, ?_⟩
    · intro _
      simp [U, hn_pos.ne']
    · intro _
      simp [U, hn_pos.ne']
  let Q0 : ℝ := emissionObj w U
  have hne_prod : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i0, i0), Finset.mem_univ _⟩
  let eps : ℝ := Finset.univ.inf' hne_prod (fun p : Fin n × Fin n => Real.exp (Q0 / w p.1 p.2))
  have heps_pos : 0 < eps := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact Real.exp_pos _
  have heps_le : ∀ i k : Fin n, eps ≤ Real.exp (Q0 / w i k) := fun i k =>
    Finset.inf'_le (fun p : Fin n × Fin n => Real.exp (Q0 / w p.1 p.2)) (Finset.mem_univ (i, k))
  let K : Set (Fin n → Fin n → ℝ) :=
    {B | (∀ i k, B i k ∈ Set.Icc eps 1) ∧ (∀ i, ∑ k, B i k = 1) ∧ (∀ k, ∑ i, B i k = 1)}
  have hU_mem : U ∈ K := by
    refine ⟨fun i k => ⟨?_, entry_le_one hU i k⟩, hU.2.1, hU.2.2⟩
    have hle : Q0 ≤ w i k * Real.log (U i k) := obj_le_term hw hU i k
    have hdiv : Q0 / w i k ≤ Real.log (U i k) := (div_le_iff₀ (hw i k)).mpr (by linarith)
    calc eps ≤ Real.exp (Q0 / w i k) := heps_le i k
      _ ≤ Real.exp (Real.log (U i k)) := Real.exp_le_exp.mpr hdiv
      _ = U i k := Real.exp_log (hU.1 i k)
  have hK_compact : IsCompact K := by
    let box : Set (Fin n → Fin n → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc eps 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hrow_closed : IsClosed {B : Fin n → Fin n → ℝ | ∀ i, ∑ k, B i k = 1} := by
      have : {B : Fin n → Fin n → ℝ | ∀ i, ∑ k, B i k = 1} =
          ⋂ i : Fin n, {B : Fin n → Fin n → ℝ | ∑ k, B i k = 1} := by
        ext B; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
      fun_prop
    have hcol_closed : IsClosed {B : Fin n → Fin n → ℝ | ∀ k, ∑ i, B i k = 1} := by
      have : {B : Fin n → Fin n → ℝ | ∀ k, ∑ i, B i k = 1} =
          ⋂ k : Fin n, {B : Fin n → Fin n → ℝ | ∑ i, B i k = 1} := by
        ext B; simp
      rw [this]
      refine isClosed_iInter fun k => isClosed_eq ?_ continuous_const
      fun_prop
    have hK_eq : K = box ∩ ({B | ∀ i, ∑ k, B i k = 1} ∩ {B | ∀ k, ∑ i, B i k = 1}) := by
      ext B
      simp only [K, box, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ_pi]
    rw [hK_eq]
    exact hbox.inter_right (hrow_closed.inter hcol_closed)
  have hcont : ContinuousOn (emissionObj w) K := by
    unfold emissionObj
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · exact ((continuous_apply k).comp (continuous_apply i)).continuousOn
    · intro B hB
      exact (lt_of_lt_of_le heps_pos (hB.1 i k).1).ne'
  obtain ⟨Bstar, hBstar_mem, hBstar_max⟩ := hK_compact.exists_isMaxOn ⟨U, hU_mem⟩ hcont
  have hBstar_ds : IsPosDoublyStochastic Bstar :=
    ⟨fun i k => lt_of_lt_of_le heps_pos (hBstar_mem.1 i k).1, hBstar_mem.2.1, hBstar_mem.2.2⟩
  refine ⟨Bstar, hBstar_ds, ?_⟩
  intro B' hB'
  by_cases hmem : B' ∈ K
  · exact hBstar_max hmem
  · have hex : ∃ i k : Fin n, B' i k < eps := by
      by_contra hall
      push Not at hall
      exact hmem ⟨fun i k => ⟨hall i k, entry_le_one hB' i k⟩, hB'.2.1, hB'.2.2⟩
    rcases hex with ⟨i, k, hlt⟩
    have hlt_exp : B' i k < Real.exp (Q0 / w i k) := lt_of_lt_of_le hlt (heps_le i k)
    have hlt_log : Real.log (B' i k) < Q0 / w i k := by
      have := Real.log_lt_log (hB'.1 i k) hlt_exp
      rwa [Real.log_exp] at this
    have hlt_term : w i k * Real.log (B' i k) < Q0 := by
      have := mul_lt_mul_of_pos_left hlt_log (hw i k)
      rwa [mul_div_cancel₀ _ (hw i k).ne'] at this
    have h1 : emissionObj w B' ≤ w i k * Real.log (B' i k) := obj_le_term hw hB' i k
    have h2 : Q0 ≤ emissionObj w Bstar := hBstar_max hU_mem
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  refine ⟨?_, ?_⟩
  · intro n m B hB
    have h1 : (n : ℝ) = ∑ i : Fin n, ∑ k : Fin m, B i k := by
      simp [hB.2.1]
    have h2 : (m : ℝ) = ∑ k : Fin m, ∑ i : Fin n, B i k := by
      simp [hB.2.2]
    rw [Finset.sum_comm] at h1
    exact Nat.cast_injective (h1.trans h2.symm)
  · intro n hn w hw
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨Bstar, hBstar_ds, hBstar_max⟩ := exists_maximizer hn hw
      refine ⟨Bstar, ⟨hBstar_ds, hBstar_max⟩, ?_⟩
      intro B' ⟨hB'_ds, hB'_max⟩
      obtain ⟨lam, mu, hpos, heq⟩ := lagrange_nec hn hw hBstar_ds hBstar_max
      by_contra hne
      have hlt : emissionObj w B' < emissionObj w Bstar :=
        lagrange_suff_lt hw hBstar_ds hB'_ds hpos heq hne
      linarith [hB'_max Bstar hBstar_ds]
    · intro B hB
      constructor
      · intro hmax
        exact lagrange_nec hn hw hB hmax
      · rintro ⟨lam, mu, hpos, heq⟩ B' hB'
        exact lagrange_suff_le hw hB hB' hpos heq
    · intro B lam mu lam' mu' hpos hpos' heq heq'
      let i0 : Fin n := ⟨0, hn⟩
      have hsum_eq : ∀ i k : Fin n, lam i + mu k = lam' i + mu' k := by
        intro i k
        have h1 : w i k / (lam i + mu k) = w i k / (lam' i + mu' k) :=
          (heq i k).symm.trans (heq' i k)
        have hwik := (hw i k).ne'
        have h1' : (lam i + mu k)⁻¹ = (lam' i + mu' k)⁻¹ := by
          have := congrArg (fun x => (w i k)⁻¹ * x) h1
          simpa [div_eq_mul_inv, hwik] using this
        exact inv_injective h1'
      refine ⟨lam' i0 - lam i0, ?_, ?_⟩
      · intro i
        have hi := hsum_eq i i0
        have h0 := hsum_eq i0 i0
        linarith
      · intro k
        have hk := hsum_eq i0 k
        linarith
