import OMAStatements.S_mo_239192
import Mathlib
theorem OMA.mo239192_pair (A B C u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : 4 ≤ A + B + 2 * u) (h2 : 4 ≤ A + B - 2 * u) (h3 : 4 ≤ A + C) (h4 : 4 ≤ B + C)
    (hu : A * B ≤ 4 * u ^ 2) : 8 ≤ A + B + C := by
  rcases lt_or_ge (A + B + C) 8 with hlt | hlt
  swap
  · exact hlt
  have hA4 : A < 4 := by linarith
  have hB4 : B < 4 := by linarith
  have hsq : 4 * u ^ 2 ≤ (A + B - 4) ^ 2 := by
    have e1 : 2 * u ≤ A + B - 4 := by linarith
    have e2 : -(A + B - 4) ≤ 2 * u := by linarith
    nlinarith
  nlinarith [mul_pos (sub_pos.2 hA4) (sub_pos.2 hB4)]

theorem OMA.mo239192_core (x1 x2 y1 y2 z1 z2 : ℝ)
    (h1 : 4 ≤ (x1 + y1) ^ 2 + (x2 + y2) ^ 2) (h2 : 4 ≤ (x1 - y1) ^ 2 + (x2 - y2) ^ 2)
    (h3 : 4 ≤ (x1 + z1) ^ 2 + (x2 + z2) ^ 2) (h4 : 4 ≤ (x1 - z1) ^ 2 + (x2 - z2) ^ 2)
    (h5 : 4 ≤ (y1 + z1) ^ 2 + (y2 + z2) ^ 2) (h6 : 4 ≤ (y1 - z1) ^ 2 + (y2 - z2) ^ 2) :
    8 ≤ (x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2) + (z1 ^ 2 + z2 ^ 2) := by
  set A := x1 ^ 2 + x2 ^ 2 with hAdef
  set B := y1 ^ 2 + y2 ^ 2 with hBdef
  set C := z1 ^ 2 + z2 ^ 2 with hCdef
  set u := x1 * y1 + x2 * y2 with hudef
  set v := y1 * z1 + y2 * z2 with hvdef
  set w := x1 * z1 + x2 * z2 with hwdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have gram : A * B * C + 2 * u * v * w - A * v ^ 2 - B * w ^ 2 - C * u ^ 2 = 0 := by
    simp only [hAdef, hBdef, hCdef, hudef, hvdef, hwdef]
    ring
  have e1 : (x1 + y1) ^ 2 + (x2 + y2) ^ 2 = A + B + 2 * u := by
    simp only [hAdef, hBdef, hudef]; ring
  have e2 : (x1 - y1) ^ 2 + (x2 - y2) ^ 2 = A + B - 2 * u := by
    simp only [hAdef, hBdef, hudef]; ring
  have e3 : (x1 + z1) ^ 2 + (x2 + z2) ^ 2 = A + C + 2 * w := by
    simp only [hAdef, hCdef, hwdef]; ring
  have e4 : (x1 - z1) ^ 2 + (x2 - z2) ^ 2 = A + C - 2 * w := by
    simp only [hAdef, hCdef, hwdef]; ring
  have e5 : (y1 + z1) ^ 2 + (y2 + z2) ^ 2 = B + C + 2 * v := by
    simp only [hBdef, hCdef, hvdef]; ring
  have e6 : (y1 - z1) ^ 2 + (y2 - z2) ^ 2 = B + C - 2 * v := by
    simp only [hBdef, hCdef, hvdef]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  rw [e6] at h6
  by_cases cu : A * B ≤ 4 * u ^ 2
  · exact OMA.mo239192_pair A B C u hA hB h1 h2 (by linarith) (by linarith) cu
  by_cases cv : B * C ≤ 4 * v ^ 2
  · have := OMA.mo239192_pair B C A v hB hC h5 h6 (by linarith) (by linarith) cv
    linarith
  by_cases cw : A * C ≤ 4 * w ^ 2
  · have := OMA.mo239192_pair A C B w hA hC h3 h4 (by linarith) (by linarith) cw
    linarith
  exfalso
  rw [not_le] at cu cv cw
  have hABpos : 0 < A * B := lt_of_le_of_lt (by positivity) cu
  have hBCpos : 0 < B * C := lt_of_le_of_lt (by positivity) cv
  have hApos : 0 < A := by
    rcases hA.lt_or_eq with h | h
    · exact h
    · rw [← h] at hABpos; simp at hABpos
  have hCpos : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h] at hBCpos; simp at hBCpos
  have hP : 0 < A * B * C := by positivity
  have hBpos : 0 < B := by
    rcases hB.lt_or_eq with h | h
    · exact h
    · rw [← h] at hBCpos; simp at hBCpos
  have k1 : A * (4 * v ^ 2) < A * (B * C) := mul_lt_mul_of_pos_left cv hApos
  have k2 : B * (4 * w ^ 2) < B * (A * C) := mul_lt_mul_of_pos_left cw hBpos
  have k3 : C * (4 * u ^ 2) < C * (A * B) := mul_lt_mul_of_pos_left cu hCpos
  have sq1 : (8 * u * v * w) ^ 2 < (A * B * C) ^ 2 := by
    have q1 : 0 ≤ 4 * u ^ 2 := by positivity
    have q2 : 0 ≤ 4 * v ^ 2 := by positivity
    have q3 : 0 ≤ 4 * w ^ 2 := by positivity
    have m1 : 4 * u ^ 2 * (4 * v ^ 2) ≤ A * B * (B * C) :=
      mul_le_mul cu.le cv.le q2 hABpos.le
    have m2 : 4 * u ^ 2 * (4 * v ^ 2) * (4 * w ^ 2) < A * B * (B * C) * (A * C) := by
      calc 4 * u ^ 2 * (4 * v ^ 2) * (4 * w ^ 2) ≤ A * B * (B * C) * (4 * w ^ 2) :=
            mul_le_mul_of_nonneg_right m1 q3
        _ < A * B * (B * C) * (A * C) :=
            mul_lt_mul_of_pos_left cw (by positivity)
    have e : (8 * u * v * w) ^ 2 = 4 * u ^ 2 * (4 * v ^ 2) * (4 * w ^ 2) := by ring
    have e' : (A * B * C) ^ 2 = A * B * (B * C) * (A * C) := by ring
    rw [e, e']; exact m2
  have ab : |8 * u * v * w| < |A * B * C| := sq_lt_sq.1 sq1
  rw [abs_of_pos hP] at ab
  have := neg_abs_le (8 * u * v * w)
  have h8 : -(8 * u * v * w) ≤ |8 * u * v * w| := by
    rw [neg_le]; exact this
  linarith

theorem OMA.mo239192_dsq (p q : OMA.S_mo_239192.Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem OMA.mo239192_lower (a b c d : OMA.S_mo_239192.Plane)
    (hab : 1 ≤ dist a b) (hac : 1 ≤ dist a c) (had : 1 ≤ dist a d) (hbc : 1 ≤ dist b c)
    (hbd : 1 ≤ dist b d) (hcd : 1 ≤ dist c d) :
    8 ≤ dist a b ^ 2 + dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 +
      dist c d ^ 2 := by
  have sab : 1 ≤ dist a b ^ 2 := by nlinarith
  have sac : 1 ≤ dist a c ^ 2 := by nlinarith
  have sad : 1 ≤ dist a d ^ 2 := by nlinarith
  have sbc : 1 ≤ dist b c ^ 2 := by nlinarith
  have sbd : 1 ≤ dist b d ^ 2 := by nlinarith
  have scd : 1 ≤ dist c d ^ 2 := by nlinarith
  rw [OMA.mo239192_dsq] at sab sac sad sbc sbd scd ⊢
  rw [OMA.mo239192_dsq, OMA.mo239192_dsq, OMA.mo239192_dsq, OMA.mo239192_dsq,
    OMA.mo239192_dsq]
  have key := OMA.mo239192_core (a 0 + b 0 - c 0 - d 0) (a 1 + b 1 - c 1 - d 1)
    (a 0 + c 0 - b 0 - d 0) (a 1 + c 1 - b 1 - d 1)
    (a 0 + d 0 - b 0 - c 0) (a 1 + d 1 - b 1 - c 1)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith

theorem OMA.mo239192_sum (d1 d2 d3 d4 d5 d6 : ℝ) (h1 : 1 ≤ d1) (h2 : 1 ≤ d2) (h3 : 1 ≤ d3)
    (h4 : 1 ≤ d4) (h5 : 1 ≤ d5) (h6 : 1 ≤ d6)
    (h : 8 ≤ d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 + d5 ^ 2 + d6 ^ 2) :
    5 + Real.sqrt 3 ≤ d1 + d2 + d3 + d4 + d5 + d6 := by
  set S := (d1 - 1) + (d2 - 1) + (d3 - 1) + (d4 - 1) + (d5 - 1) + (d6 - 1) with hS
  have hS0 : 0 ≤ S := by linarith
  have key : 3 ≤ (1 + S) ^ 2 := by
    have t1 := sub_nonneg.2 h1
    have t2 := sub_nonneg.2 h2
    have t3 := sub_nonneg.2 h3
    have t4 := sub_nonneg.2 h4
    have t5 := sub_nonneg.2 h5
    have t6 := sub_nonneg.2 h6
    nlinarith [mul_nonneg t1 t2, mul_nonneg t1 t3, mul_nonneg t1 t4, mul_nonneg t1 t5,
      mul_nonneg t1 t6, mul_nonneg t2 t3, mul_nonneg t2 t4, mul_nonneg t2 t5, mul_nonneg t2 t6,
      mul_nonneg t3 t4, mul_nonneg t3 t5, mul_nonneg t3 t6, mul_nonneg t4 t5, mul_nonneg t4 t6,
      mul_nonneg t5 t6]
  have hs : Real.sqrt 3 ≤ 1 + S := by
    calc Real.sqrt 3 ≤ Real.sqrt ((1 + S) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 + S := Real.sqrt_sq (by linarith)
  linarith

theorem OMA.mo239192_dist (p q : OMA.S_mo_239192.Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← OMA.mo239192_dsq, Real.sqrt_sq dist_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_239192.main := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a : OMA.S_mo_239192.Plane := WithLp.toLp 2 ![0, 0] with ha
  set b : OMA.S_mo_239192.Plane := WithLp.toLp 2 ![1, 0] with hb
  set c : OMA.S_mo_239192.Plane := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] with hc
  set d : OMA.S_mo_239192.Plane := WithLp.toLp 2 ![3 / 2, Real.sqrt 3 / 2] with hd
  have sq1 : ∀ p q : OMA.S_mo_239192.Plane, dist p q ^ 2 = 1 → dist p q = 1 := by
    intro p q h
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).1 (by rw [h]; norm_num)
  have dab : dist a b = 1 := by
    apply sq1; rw [OMA.mo239192_dsq]; simp [ha, hb]
  have dac : dist a c = 1 := by
    apply sq1; rw [OMA.mo239192_dsq]; simp [ha, hc]; nlinarith [s3]
  have dad : dist a d = Real.sqrt 3 := by
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 3)).1
    rw [OMA.mo239192_dsq, s3]; simp [ha, hd]; nlinarith [s3]
  have dbc : dist b c = 1 := by
    apply sq1; rw [OMA.mo239192_dsq]; simp [hb, hc]; nlinarith [s3]
  have dbd : dist b d = 1 := by
    apply sq1; rw [OMA.mo239192_dsq]; simp [hb, hd]; nlinarith [s3]
  have dcd : dist c d = 1 := by
    apply sq1; rw [OMA.mo239192_dsq]; simp [hc, hd]; norm_num
  have one_le_s3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨⟨⟨a, b, c, d, by rw [dab], by rw [dac], by rw [dad]; exact one_le_s3, by rw [dbc],
      by rw [dbd], by rw [dcd], ?_⟩, ?_⟩, ⟨⟨a, b, c, d, by rw [dab], by rw [dac],
      by rw [dad]; exact one_le_s3, by rw [dbc], by rw [dbd], by rw [dcd], ?_⟩, ?_⟩⟩
  · rw [dab, dac, dad, dbc, dbd, dcd, s3]; norm_num
  · rintro s ⟨p, q, r, t, h1, h2, h3, h4, h5, h6, rfl⟩
    exact OMA.mo239192_lower p q r t h1 h2 h3 h4 h5 h6
  · rw [dab, dac, dad, dbc, dbd, dcd]; ring
  · rintro s ⟨p, q, r, t, h1, h2, h3, h4, h5, h6, rfl⟩
    have := OMA.mo239192_sum _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
      (OMA.mo239192_lower p q r t h1 h2 h3 h4 h5 h6)
    simpa only [pow_one] using this

