import OMAStatements.S_mo_337540

-- Problem: Is an orthogonal projection of a Lipschitz domain still a Lipschitz domain?
-- Upstream: formal-conjectures statements/mo-337540.lean:0 (declaration OMA.S_mo_337540.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Counterexample: X = {y : -min 1 |y0 y1| < y3} in R^4 is a Lipschitz domain; dropping y0 gives a non-Lipschitz projection.

namespace OMA.S_mo_337540

open WithLp

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def fX (s u : ℝ) : ℝ := -min 1 |s * u|

def XX : Set E4 := {y | fX (y 0) (y 1) < y 3}

def clampM (M a : ℝ) : ℝ := max (-M) (min M a)

lemma clamp_abs (M a : ℝ) (hM : 0 ≤ M) : |clampM M a| ≤ M := by
  simp only [clampM, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_lip (M a b : ℝ) : |clampM M a - clampM M b| ≤ |a - b| := by
  unfold clampM
  rw [max_comm (-M), max_comm (-M)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

lemma clamp_eq (M a : ℝ) (h : |a| ≤ M) : clampM M a = a := by
  rw [abs_le] at h
  unfold clampM
  rw [min_eq_right h.2, max_eq_right h.1]

def FX (M : ℝ) (w : E3) : ℝ := -min 1 |clampM M (w 0) * clampM M (w 1)|

lemma FX_lip (M : ℝ) (hM : 0 ≤ M) : LipschitzWith (Real.toNNReal (2 * M)) (FX M) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq]
  show |(-min 1 |clampM M (x 0) * clampM M (x 1)|) - (-min 1 |clampM M (y 0) * clampM M (y 1)|)|
    ≤ 2 * M * dist x y
  have ha : |clampM M (x 0)| ≤ M := clamp_abs M _ hM
  have hb' : |clampM M (y 1)| ≤ M := clamp_abs M _ hM
  have h0 : |clampM M (x 0) - clampM M (y 0)| ≤ dist x y := by
    refine (clamp_lip M _ _).trans ?_
    have := PiLp.dist_apply_le x y 0
    rwa [Real.dist_eq] at this
  have h1 : |clampM M (x 1) - clampM M (y 1)| ≤ dist x y := by
    refine (clamp_lip M _ _).trans ?_
    have := PiLp.dist_apply_le x y 1
    rwa [Real.dist_eq] at this
  generalize clampM M (x 0) = a at ha h0
  generalize clampM M (y 0) = a' at h0
  generalize clampM M (x 1) = b at h1
  generalize clampM M (y 1) = b' at hb' h1
  have key : |(-min 1 |a * b|) - (-min 1 |a' * b'|)| ≤ |a * b - a' * b'| := by
    have := abs_min_sub_min_le_max 1 |a * b| 1 |a' * b'|
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
    rw [show (-min 1 |a * b|) - (-min 1 |a' * b'|) = -(min 1 |a * b| - min 1 |a' * b'|) by ring,
      abs_neg]
    exact this.trans (abs_abs_sub_abs_le_abs_sub _ _)
  have e : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  calc _ ≤ |a * b - a' * b'| := key
    _ = |a * (b - b') + b' * (a - a')| := by rw [e]
    _ ≤ |a * (b - b')| + |b' * (a - a')| := abs_add_le _ _
    _ = |a| * |b - b'| + |b'| * |a - a'| := by rw [abs_mul, abs_mul]
    _ ≤ M * dist x y + M * dist x y :=
        add_le_add (mul_le_mul ha h1 (abs_nonneg _) hM) (mul_le_mul hb' h0 (abs_nonneg _) hM)
    _ = 2 * M * dist x y := by ring

lemma FX_eq (M : ℝ) (y : E4) (h0 : |y 0| ≤ M) (h1 : |y 1| ≤ M) :
    FX M (toLp 2 fun i : Fin 3 => y i.castSucc) = fX (y 0) (y 1) := by
  show -min 1 |clampM M (y 0) * clampM M (y 1)| = _
  rw [clamp_eq M _ h0, clamp_eq M _ h1]
  rfl

lemma star_ineq (b P y3 : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hP : 0 ≤ P) (hy : -min 1 P < y3) :
    -min 1 (b ^ 2 * P) < (1 - b) + b * y3 := by
  rcases eq_or_lt_of_le hb0 with h | h
  · subst h; simp
  · have h1 : b * (-min 1 P) < b * y3 := mul_lt_mul_of_pos_left hy h
    rcases min_cases 1 P with ⟨hm, hmle⟩ | ⟨hm, hmlt⟩ <;>
    rcases min_cases 1 (b ^ 2 * P) with ⟨hm', hm'le⟩ | ⟨hm', hm'lt⟩ <;>
    rw [hm] at h1 <;> rw [hm'] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) hb0, sq_nonneg (1 - b), mul_nonneg hb0 hP,
      mul_nonneg (mul_nonneg hb0 hb0) hP]

lemma XX_open : IsOpen XX :=
  isOpen_lt (f := fun y : E4 => fX (y 0) (y 1)) (g := fun y : E4 => y 3)
    (by unfold fX; fun_prop) (by fun_prop)

lemma c_mem : (toLp 2 ![0, 0, 0, 1] : E4) ∈ XX := by
  show fX _ _ < _
  simp [fX]

lemma XX_star : StarConvex ℝ (toLp 2 ![0, 0, 0, 1] : E4) XX := by
  intro y hy a b ha hb hab
  have hy' : fX (y 0) (y 1) < y 3 := hy
  have e0 : (a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 0 = b * y 0 := by simp
  have e1 : (a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 1 = b * y 1 := by simp
  have e3 : (a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 3 = a + b * y 3 := by simp
  change fX ((a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 0)
    ((a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 1) < (a • (toLp 2 ![0, 0, 0, 1] : E4) + b • y) 3
  rw [e0, e1, e3]
  have ha' : a = 1 - b := by linarith
  rw [ha']
  unfold fX at hy' ⊢
  rw [show b * y 0 * (b * y 1) = b ^ 2 * (y 0 * y 1) by ring, abs_mul, abs_of_nonneg (sq_nonneg b)]
  exact star_ineq b _ _ hb (by linarith) (abs_nonneg _) hy'

lemma XX_lip : IsLipschitzDomain (m := 3) XX := by
  refine ⟨XX_open, (XX_star.isPathConnected c_mem).isConnected, ?_⟩
  intro x _
  refine ⟨1, one_pos, FX (|x 0| + |x 1| + 1), Real.toNNReal (2 * (|x 0| + |x 1| + 1)),
    FX_lip _ (by positivity), LinearIsometryEquiv.refl ℝ _, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball]
  have hb : dist y x < 1 → FX (|x 0| + |x 1| + 1)
      (toLp 2 fun i : Fin 3 => (LinearIsometryEquiv.refl ℝ E4) y i.castSucc) = fX (y 0) (y 1) := by
    intro hd
    have h0 := PiLp.dist_apply_le y x 0
    have h1 := PiLp.dist_apply_le y x 1
    rw [Real.dist_eq] at h0 h1
    have a0 := abs_sub_abs_le_abs_sub (y 0) (x 0)
    have a1 := abs_sub_abs_le_abs_sub (y 1) (x 1)
    exact FX_eq _ y (by linarith [abs_nonneg (x 1)]) (by linarith [abs_nonneg (x 0)])
  constructor
  · rintro ⟨hy, hd⟩
    refine ⟨?_, hd⟩
    rw [hb hd]
    exact hy
  · rintro ⟨hy, hd⟩
    refine ⟨?_, hd⟩
    rw [hb hd] at hy
    exact hy

def WW : Matrix (Fin 4) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

lemma WW_orth : WW.transpose * WW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WW, Matrix.mul_apply, Fin.sum_univ_four]

def phi (x : E4) : E3 := toLp 2 (WW.transpose.mulVec (ofLp x))

lemma phi0 (x : E4) : phi x 0 = x 1 := by
  simp [phi, WW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma phi1 (x : E4) : phi x 1 = x 2 := by
  simp [phi, WW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma phi2 (x : E4) : phi x 2 = x 3 := by
  simp [phi, WW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma memY (z : E3) (h0 : z 0 ≠ 0) (h2 : -1 < z 2) : z ∈ phi '' XX := by
  refine ⟨toLp 2 ![1 / z 0, z 0, z 1, z 2], ?_, ?_⟩
  · show fX _ _ < _
    simp [fX, h0]
    linarith
  · ext j
    fin_cases j
    · simp [phi0]
    · simp [phi1]
    · simp [phi2]

lemma notY (z : E3) (h0 : z 0 = 0) (h2 : z 2 ≤ 0) : z ∉ phi '' XX := by
  rintro ⟨x, hx, rfl⟩
  rw [phi0] at h0
  rw [phi2] at h2
  have hx' : fX (x 0) (x 1) < x 3 := hx
  rw [h0] at hx'
  simp [fX] at hx'
  linarith

lemma core (Y : Set E3) (p : E3) (r : ℝ) (hr : 0 < r) (G H : E3 → ℝ) (e : E3)
    (hG : Continuous G) (hH : Continuous H)
    (hGe : ∀ y (t : ℝ), G (y + t • e) = G y) (hHe : ∀ y (t : ℝ), H (y + t • e) = H y + t)
    (he : ‖e‖ = 1)
    (key : ∀ y, dist y p < r → (y ∈ Y ↔ G y < H y))
    (hp0 : p 0 = 0) (hp2 : p 2 = -1 / 2)
    (memY : ∀ z : E3, z 0 ≠ 0 → -1 < z 2 → z ∈ Y)
    (notY : ∀ z : E3, z 0 = 0 → z 2 ≤ 0 → z ∉ Y) : False := by
  have hA : H p ≤ G p := by
    by_contra h
    rw [not_le] at h
    exact notY p hp0 (by rw [hp2]; norm_num) ((key p (by simpa using hr)).2 h)
  have hB : G p ≤ H p := by
    by_contra h
    rw [not_le] at h
    have hU : IsOpen {y | H y < G y} := isOpen_lt hH hG
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p h
    set d := min ε r / 2 with hd
    have hd0 : 0 < d := by positivity
    have hdε : d < ε := by have := min_le_left ε r; linarith
    have hdr : d < r := by have := min_le_right ε r; linarith
    set q := p + PiLp.single 2 (0 : Fin 3) d with hq
    have hqp : dist q p = d := by
      rw [hq, dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hd0]
    have hq0 : q 0 ≠ 0 := by simp [hq, hp0, hd0.ne']
    have hq2 : -1 < q 2 := by simp [hq, hp2]; norm_num
    have h1 := (key q (by rw [hqp]; exact hdr)).1 (memY q hq0 hq2)
    have h2 : q ∈ {y | H y < G y} := hball (by rw [Metric.mem_ball, hqp]; exact hdε)
    exact absurd h2 (not_lt.2 h1.le)
  set t := min (r / 2) (1 / 4) with ht
  have ht0 : 0 < t := by positivity
  have htr : t < r := by have := min_le_left (r / 2) (1 / 4); linarith
  have ht4 : t ≤ 1 / 4 := min_le_right _ _
  have heb : ∀ i, |e i| ≤ 1 := by
    intro i
    have := PiLp.norm_apply_le e i
    rwa [Real.norm_eq_abs, he] at this
  have hdist : ∀ s : ℝ, dist (p + s • e) p = |s| := by
    intro s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs, mul_one]
  by_cases h0 : e 0 = 0
  · have hin : dist (p + t • e) p < r := by rw [hdist, abs_of_pos ht0]; exact htr
    have hq0 : (p + t • e) 0 = 0 := by simp [hp0, h0]
    have hq2 : (p + t • e) 2 ≤ 0 := by
      have := (abs_le.1 (heb 2)).2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2]
      nlinarith
    apply notY _ hq0 hq2
    rw [key _ hin, hGe, hHe]
    linarith
  · have hin : dist (p + (-t) • e) p < r := by rw [hdist, abs_neg, abs_of_pos ht0]; exact htr
    have hq0 : (p + (-t) • e) 0 ≠ 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0, zero_add]
      exact mul_ne_zero (neg_ne_zero.2 ht0.ne') h0
    have hq2 : -1 < (p + (-t) • e) 2 := by
      have := (abs_le.1 (heb 2)).1
      have := (abs_le.1 (heb 2)).2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2]
      nlinarith
    have := (key _ hin).1 (memY _ hq0 hq2)
    rw [hGe, hHe] at this
    linarith

lemma YY_not : ¬ IsLipschitzDomain (m := 2) (phi '' XX) := by
  rintro ⟨-, -, hb⟩
  set p : E3 := toLp 2 ![0, 0, -1 / 2] with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp2 : p 2 = -1 / 2 := by simp [hp]
  have hpY : p ∉ phi '' XX := notY p hp0 (by rw [hp2]; norm_num)
  have hfr : p ∈ frontier (phi '' XX) := by
    show p ∈ closure (phi '' XX) \ interior (phi '' XX)
    refine ⟨?_, fun h => hpY (interior_subset h)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨p + PiLp.single 2 (0 : Fin 3) (ε / 2), ?_, ?_⟩
    · apply memY
      · simp [hp0, hε.ne']
      · simp [hp2]; norm_num
    · rw [dist_self_add_right]
      simp [abs_of_pos hε]
      linarith
  obtain ⟨r, hr, F, K, hF, Q, hEq⟩ := hb p hfr
  refine core (phi '' XX) p r hr (fun y => F (toLp 2 fun i : Fin 2 => Q y i.castSucc))
    (fun y => Q y (Fin.last 2)) (Q.symm (PiLp.single 2 (Fin.last 2) 1)) ?_ ?_ ?_ ?_ ?_ ?_ hp0 hp2
    memY notY
  · exact hF.continuous.comp (by fun_prop)
  · fun_prop
  · intro y t
    simp only [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    congr 2
    funext i
    fin_cases i <;> simp
  · intro y t
    simp
  · simp
  · intro y hy
    have := Set.ext_iff.1 hEq y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_ofPred_eq] at this
    constructor
    · intro h
      exact (this.1 ⟨h, hy⟩).1
    · intro h
      exact (this.2 ⟨h, hy⟩).1

end OMA.S_mo_337540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := by
  intro h
  exact OMA.S_mo_337540.YY_not (h 3 2 (by norm_num) (by norm_num) OMA.S_mo_337540.XX
    OMA.S_mo_337540.XX_lip OMA.S_mo_337540.WW OMA.S_mo_337540.WW_orth)
