import OMAStatements.S_mo_147322
import Mathlib
open OMA.S_mo_147322
private theorem disk (x c q : E) (a r : ℝ) (hx : x ≠ 0) (hq : inner ℝ q x = 0) (hc : c = q + a • x) (hr : 0 ≤ r) (he : r^2 + a^2 * ‖x‖^2 = 1) : area (Metric.closedBall c 1) x = r^2 * Real.pi := by
  have hd := (Submodule.span ℝ ({x} : Set E)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx, finrank_euclideanSpace_fin] at hd
  have hd' : Module.finrank ℝ (plane x) = 2 * 1 := by unfold plane; omega
  letI : Nontrivial (plane x) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ (plane x))
  let p : plane x := ⟨q, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hq⟩
  have hs : {v : plane x | (v : E) ∈ Metric.closedBall c 1} = Metric.closedBall p r := by
    ext v
    change dist (v : E) c ≤ 1 ↔ dist v p ≤ r
    rw [dist_eq_norm, dist_eq_norm, hc]
    have h : inner ℝ ((v:E)-q) (a • x) = 0 := by rw [real_inner_smul_right, inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property, hq]; ring
    have h2 := norm_sub_sq_real ((v:E)-q) (a • x)
    rw [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    have hn : ‖v-p‖ = ‖(v:E)-q‖ := rfl
    rw [hn, ← sub_sub, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), ← sq_le_sq₀ (norm_nonneg _) hr]
    constructor <;> intro hh <;> linarith
  unfold area
  rw [hs, InnerProductSpace.volume_closedBall_of_dim_even hd']
  simp [hd', ENNReal.toReal_mul, ENNReal.toReal_pow, hr, Real.pi_pos.le]

private def vec (a b : ℝ) : E := WithLp.toLp 2 ![a,0,b]
private lemma ns (a b : ℝ) : ‖vec a b‖^2 = a^2+b^2 := by simp [vec, EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.sq_sqrt, sq_abs, add_nonneg, sq_nonneg]
private lemma ip (a b d e : ℝ) : inner ℝ (vec a b) (vec d e) = a*d+b*e := by simp [vec, PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]
private lemma eqv {a b d e f g t : ℝ} (h : a=d+t*f) (k : b=e+t*g) : vec a b = vec d e + t • vec f g := by ext i; fin_cases i <;> simp_all [vec]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_147322.main) := by
  intro H
  let c := vec 0 (9/10)
  let K := Metric.closedBall c 1
  have hi : (0:E) ∈ interior K := by
    apply Metric.ball_subset_interior_closedBall
    rw [Metric.mem_ball, dist_zero_left]; dsimp [c]; nlinarith [ns 0 (9/10)]
  have hconv := H K (isCompact_closedBall ..) (convex_closedBall ..) hi
  let t := Real.pi / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have side (s : ℝ) (hs : s^2=1) : vec (s*t) t ∈ body K := by
    right
    let x := vec (s*t) t
    have hn := ns (s*t) t
    have hns : ‖x‖^2 = 2*t^2 := by dsimp [x]; rw [hn, mul_pow, hs]; ring
    have hx : x ≠ 0 := by intro h; rw [h,norm_zero] at hns; nlinarith
    have h := disk x c (vec (-s*9/20) (9/20)) (9/(20*t)) (Real.sqrt (119/200)) hx (by dsimp [x]; rw [ip]; nlinarith [congrArg (fun z : ℝ => z*t) hs]) (by apply eqv <;> field_simp [ht.ne'] <;> ring) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num), hns]; field_simp [ht.ne']; ring)
    change ‖x‖ ≤ area (Metric.closedBall c 1) x
    rw [h, Real.sq_sqrt (by norm_num)]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    dsimp [t] at hns; nlinarith [sq_nonneg Real.pi]
  have hm := hconv (side 1 (by norm_num)) (side (-1) (by norm_num)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hm' : (1/2:ℝ) • vec (1*t) t + (1/2:ℝ) • vec (-1*t) t = vec 0 t := by ext i; fin_cases i <;> simp [vec] <;> ring
  rw [hm'] at hm
  have hn : ‖vec 0 t‖ = t := by nlinarith [ns 0 t, norm_nonneg (vec 0 t)]
  have hx : vec 0 t ≠ 0 := by intro h; rw [h,norm_zero] at hn; linarith
  have h := disk (vec 0 t) c (vec 0 0) (9/(10*t)) (Real.sqrt (19/100)) hx (by rw [ip]; ring) (by apply eqv <;> field_simp [ht.ne'] <;> ring) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num), hn]; field_simp [ht.ne']; ring)
  rcases hm with h0|hle
  · exact hx h0
  · change ‖vec 0 t‖ ≤ area (Metric.closedBall c 1) (vec 0 t) at hle
    rw [hn,h,Real.sq_sqrt (by norm_num)] at hle; dsimp [t] at hle; linarith [Real.pi_pos]
