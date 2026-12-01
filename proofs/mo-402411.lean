import OMAStatements.S_mo_402411
import Mathlib
open OMA.S_mo_402411
noncomputable section
private def a : Disk := ⟨0, 10/3, 10/3, by norm_num⟩
private def b : Disk := ⟨0, 220/27, 40/27, by norm_num⟩
private def q : Fin 2 → Disk := ![a,b]
private theorem pack : Packing 5 0 12 q := by
  constructor
  · intro i
    fin_cases i <;> norm_num [Fits,q,a,b, Real.sqrt_eq_iff_mul_self_eq]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Apart,q,a,b] at *
private lemma hs : Real.sqrt (3:ℝ)^2 = 3 := by norm_num
private lemma h12 : Real.sqrt (12:ℝ) = 2 * Real.sqrt 3 := by
  rw [show (12:ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
private theorem bounds (d : Disk) (hd : Fits (Real.sqrt 3) 0 3 d) : d.r ≤ d.y ∧ Real.sqrt 3*d.x ≤ 3-d.y-2*d.r ∧ -(Real.sqrt 3*d.x) ≤ 3-d.y-2*d.r := by
  norm_num [Fits, hs] at hd
  rw [h12] at hd
  obtain ⟨hy, hl, hr⟩ := hd
  refine ⟨hy, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg 3), congrArg (fun z : ℝ => z*d.y) hs, congrArg (fun z : ℝ => z*d.r) hs,hs]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg 3), congrArg (fun z : ℝ => z*d.y) hs, congrArg (fun z : ℝ => z*d.r) hs,hs]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402411.main) := by
  intro H
  obtain ⟨p, ⟨hp,hg⟩, ho⟩ := H 2 (by decide)
  let c : Disk := ⟨0,1,1,by norm_num⟩
  have hc : Fits (Real.sqrt 3) 0 3 c := by
    norm_num [Fits,c,hs,h12] <;> linarith [h12]
  have h0 := hg 0 c hc (by intro j hj; omega)
  change 1 ≤ (p 0).r at h0
  obtain ⟨u,v,w⟩ := bounds _ (hp.1 0)
  have r0 : (p 0).r = 1 := by linarith
  have y0 : (p 0).y = 1 := by linarith
  have x0 : (p 0).x = 0 := by
    have hz : Real.sqrt 3*(p 0).x = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  obtain ⟨uy,vx,wx⟩ := bounds _ (hp.1 1)
  have sep := hp.2 1 0 (by decide)
  simp [Apart,r0,y0,x0] at sep
  have aux := mul_nonneg (sub_nonneg.mpr vx) (sub_nonneg.mpr wx)
  have aux' := mul_nonneg (sub_nonneg.mpr uy) (show 0 ≤ 3-(p 1).y-2*(p 1).r by linarith)
  have rs : (1+(p 1).r)^2 ≤ (2*(1-(p 1).r))^2 := by
    nlinarith only [sep,aux,aux',congrArg (fun z : ℝ => z*(p 1).x^2) hs]
  have pos := (p 1).pos
  have r1 : (p 1).r ≤ 1/3 := by
    have hr := (sq_le_sq₀ (show 0 ≤ 1+(p 1).r by linarith) (show 0 ≤ 2*(1-(p 1).r) by linarith)).mp rs
    linarith
  have opt := ho 5 0 12 (by norm_num) (by norm_num) q pack
  norm_num [Fin.sum_univ_two,q,a,b,r0] at opt
  have hb : (17:ℝ)/10 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [le_div_iff₀ (by positivity)] at opt
  nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show 0 ≤ 1/3+(p 1).r by linarith)]
