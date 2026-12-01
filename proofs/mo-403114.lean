import OMAStatements.S_mo_403114
import Mathlib
open OMA.S_mo_403114 Set Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_403114.main := by
  classical
  let U := {p : ℝ × ℝ | p.2 < p.1}
  have hu : IsOpen U := isOpen_lt continuous_snd continuous_fst
  obtain ⟨F,hF,hs,-⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  refine ⟨F,hs,?_⟩
  rintro ⟨n,m,a,b,c,d,ha,hb,hc,hd,hden,he⟩
  have hdcont : ContinuousAt (fun p : ℝ × ℝ => sep m c d p.1 p.2) (0,0) := by
    have hterm (i : Fin m) : ContinuousAt (fun p : ℝ × ℝ => c i p.1 * d i p.2) (0,0) := by
      apply ContinuousAt.mul
      · exact ContinuousAt.comp (x := ((0,0) : ℝ × ℝ)) (g := c i) (f := Prod.fst) (hc i).continuousAt continuousAt_fst
      · exact ContinuousAt.comp (x := ((0,0) : ℝ × ℝ)) (g := d i) (f := Prod.snd) (hd i).continuousAt continuousAt_snd
    unfold sep
    fun_prop
  have hh := he.and (hdcont.eventually_ne hden)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hh
  let t := r / (2 * (n+1 : ℕ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let x (i : Fin (n+1)) : ℝ := (2 * (i.val : ℝ) + 1) * t
  let y (i : Fin (n+1)) : ℝ := 2 * (i.val : ℝ) * t
  have hgrid (i j : Fin (n+1)) := by
    have aux (k : Fin (n+1)) : (k.val : ℝ) < (n+1 : ℕ) := by exact_mod_cast k.isLt
    have hxt : x i < r := by
      dsimp [x,t]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hr (sub_pos.mpr (aux i))]
    have hyt : y j < r := by
      dsimp [y,t]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hr (sub_pos.mpr (aux j))]
    apply hball (y := (x i,y j))
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (show 0 ≤ x i by dsimp [x]; positivity), abs_of_nonneg (show 0 ≤ y j by dsimp [y]; positivity)] using And.intro hxt hyt
  let A : Matrix (Fin (n+1)) (Fin n) ℝ := fun i k => a k (x i)
  let B : Matrix (Fin n) (Fin (n+1)) ℝ := fun k j => b k (y j)
  have entry (i j) : (A * B) i j = F (x i,y j) * sep m c d (x i) (y j) := (hgrid i j).1.symm
  have diag (i : Fin (n+1)) : (A * B) i i ≠ 0 := by
    rw [entry]; apply mul_ne_zero _ (hgrid i i).2
    change (x i,y i) ∈ Function.support F
    rw [hF]; change y i < x i; dsimp [x,y]; linarith
  have tri (i j : Fin (n+1)) (h : i < j) : (A * B) i j = 0 := by
    rw [entry]; apply mul_eq_zero_of_left
    by_contra hn
    have hm : (x i,y j) ∈ Function.support F := hn
    rw [hF] at hm; change y j < x i at hm
    have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    dsimp [x,y] at hm; nlinarith [mul_nonneg (sub_nonneg.mpr hij) ht.le]
  have hn : (A*B).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => diag i)
    exact tri
  have hfull := Matrix.rank_mul_eq_left_of_isUnit_det (A*B) (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (isUnit_iff_ne_zero.mpr hn)
  simp only [one_mul, Matrix.rank_one, Fintype.card_fin] at hfull
  have hle := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  simp [hfull] at hle
