import OMAStatements.S_arxiv_2004_04538
import Mathlib

open OMA.S_arxiv_2004_04538 Set Filter Metric
open scoped Topology

private noncomputable def p (a b : ℝ) : Point 2 := WithLp.toLp 2 ![a,b]
private noncomputable def cfg : Fin 4 → Point 2 := ![p 0 0,p 0 (-4020),p 39501 3960,p (-39501) 3960]
private noncomputable def u := p 0 1

private lemma inj : Function.Injective cfg := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (have h₀ := congrArg (fun z : Point 2 => z 0) h; have h₁ := congrArg (fun z : Point 2 => z 1) h; norm_num [cfg,p] at *)

private lemma norm_p (a b : ℝ) : ‖p a b‖ = Real.sqrt (a^2+b^2) := by
  rw [EuclideanSpace.norm_eq]
  simp [p,Fin.sum_univ_two,Real.norm_eq_abs]
private lemma sq_p (a b : ℝ) : ‖p a b‖ ^ 2 = a^2+b^2 := by rw [norm_p, Real.sq_sqrt (by positivity)]
private lemma sub_p (a b c d : ℝ) : p a b - p c d = p (a-c) (b-d) := by apply PiLp.ext; intro i; fin_cases i <;> rfl
private lemma smul_p (r a b : ℝ) : r • p a b = p (r*a) (r*b) := by apply PiLp.ext; intro i; fin_cases i <;> rfl
private lemma u_mem : u ∈ sphere 0 1 := by simp [u,norm_p]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma winner (i : Fin 4) (hi : i ≠ 0) : weight cfg u i < weight cfg u 0 := by
  have e0 : Finset.univ.erase (0 : Fin 4) = {1,2,3} := by decide
  have e1 : Finset.univ.erase (1 : Fin 4) = {0,2,3} := by decide
  have e2 : Finset.univ.erase (2 : Fin 4) = {0,1,3} := by decide
  have e3 : Finset.univ.erase (3 : Fin 4) = {0,1,2} := by decide
  fin_cases i <;> first | contradiction | (simp only [Fin.isValue,weight]; simp [e0,e1,e2,e3,Finset.prod_insert,Finset.prod_singleton,cfg,u,ray,sub_p,smul_p,sq_p]; norm_num [norm_p,Real.sq_sqrt])

private lemma inside : cfg 0 ∈ interior (convexHull ℝ (range cfg)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ct (i : Fin 2) : Continuous fun z : Point 2 => z i := PiLp.continuous_apply ..
  have small (i : Fin 2) : ∀ᶠ z : Point 2 in 𝓝 (cfg 0), z i ∈ Ioo (-1:ℝ) 1 := by
    apply (ct i).continuousAt (Ioo_mem_nhds _ _)
    all_goals fin_cases i <;> norm_num [cfg,p]
  filter_upwards [small 0, small 1] with z hx hy
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  let a := (z 1 + 4020)/7980
  let w : Fin 4 → ℝ := ![0,1-a,(a+z 0/39501)/2,(a-z 0/39501)/2]
  have h := (convex_convexHull ℝ (range cfg)).sum_mem (t := Finset.univ) (w := w) (z := cfg)
  have hz : ∑ i, w i • cfg i = z := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [Fin.sum_univ_four,w,cfg,p,a,PiLp.add_apply,PiLp.smul_apply] <;> ring
  rw [← hz]
  apply h
  · intro i _; fin_cases i <;> simp [w,a] <;> linarith
  · simp [Fin.sum_univ_four,w]; ring
  · intro i _; exact subset_convexHull ℝ _ ⟨i,rfl⟩

private lemma limit_cfg : Tendsto (fun m => approximation cfg m u) atTop (𝓝 (cfg 0)) := by
  let W := weight cfg u
  have hn (i) : 0 ≤ W i := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 < W 0 := lt_of_le_of_lt (hn 1) (winner 1 (by decide))
  let r (i : Fin 4) := W i / W 0
  have R (i : Fin 4) : Tendsto (fun m : ℕ => r i ^ m) atTop (𝓝 (if i=0 then (1:ℝ) else 0)) := by
    by_cases hi : i=0
    · subst i; simp [r,hp.ne']
    · simp only [if_neg hi]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hn _) hp.le) ((div_lt_one hp).mpr (winner i hi))
  have D := tendsto_finsetSum Finset.univ (fun i _ => R i)
  have N := tendsto_finsetSum Finset.univ (fun i _ => (R i).smul (tendsto_const_nhds (x := cfg i)))
  simp at D N
  have L := (D.inv₀ (by norm_num)).smul N
  simp only [inv_one,one_smul] at L
  apply L.congr
  intro m
  change (∑ i, (W i / W 0)^m)⁻¹ • (∑ i, (W i / W 0)^m • cfg i) = (∑ i, W i^m)⁻¹ • ∑ i, W i^m • cfg i
  simp only [div_eq_inv_mul,mul_pow,mul_smul,← Finset.smul_sum,← Finset.mul_sum,mul_inv_rev]
  simp only [smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (inv_ne_zero hp.ne')), mul_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := by
  intro h
  have H := h 4 2 (by decide) (by decide) cfg inj
  let F := frontier (convexHull ℝ (range cfg))
  have hl := (continuous_infEDist (s := F)).continuousAt.tendsto.comp limit_cfg
  have hz := le_of_tendsto_of_tendsto hl H (Eventually.of_forall (fun m => infEDist_le_hausdorffEDist_of_mem (mem_image_of_mem _ u_mem)))
  have hf := (mem_iff_infEDist_zero_of_closed (isClosed_frontier (s := convexHull ℝ (range cfg)))).mpr (le_antisymm hz bot_le)
  exact hf.2 inside
