import OMAStatements.S_mo_488646
import Mathlib
open OMA.S_mo_488646 Set Filter Topology
open scoped BigOperators
private lemma quad {m : ℕ} (y z : V m) (t : ℝ) : loss y (fun i => t*z i) = dot y y - 2*t*dot y z + t^2*dot z z := by
  simp only [loss, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
private lemma energy {m : ℕ} (y z : V m) (t : ℝ) : 0 ≤ dot y y - 2*t*dot y z + t^2*dot z z := by
  rw [← quad]; apply Finset.sum_nonneg; intros; positivity
private lemma zeroDot {m : ℕ} (z : V m) (h : dot z z = 0) : z = 0 := by
  funext i
  have hi := Finset.single_le_sum (f := fun j => z j*z j) (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
  change z i = 0
  change z i*z i ≤ dot z z at hi
  nlinarith
private lemma opt {m : ℕ} (y z : V m) : dot y y - 2*(dot y z / dot z z)*dot y z + (dot y z / dot z z)^2*dot z z = dot y y - (dot y z)^2/dot z z := by
  by_cases h : dot z z = 0
  · simp [h]
  · field_simp; ring
private lemma scaleObs {n m : ℕ} (A : Sensing n m) (u v : V n) (t : ℝ) : obs A (outer (fun i => t*u i) v) = fun i => t*obs A (outer u v) i := by
  funext i
  simp only [obs, Matrix.mulVec, dotProduct, outer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring
theorem OMA.solution : type_of% @OMA.S_mo_488646.main := by
  classical
  intro n m hnm hmn A _ y
  let Q := {r : ℝ | ∃ u v : V n, u ≠ 0 ∧ v ≠ 0 ∧ r = (dot y (obs A (outer u v)))^2 / dot (obs A (outer u v)) (obs A (outer u v))}
  change IsGLB _ (dot y y - sSup Q)
  have hb : BddAbove Q := by
    refine ⟨dot y y, ?_⟩
    rintro r ⟨u,v,_,_,rfl⟩
    let z := obs A (outer u v)
    have hh := energy y z (dot y z / dot z z)
    rw [opt] at hh
    linarith
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    simp [hn0] at hmn
  let w : V n := fun _ => 1
  have hw : w ≠ 0 := by intro h; have := congrFun h ⟨0,hn⟩; norm_num [w] at this
  have hQ : Q.Nonempty := ⟨_,w,w,hw,hw,rfl⟩
  constructor
  · rintro r ⟨X,⟨u,v,hu,hv,rfl⟩,rfl⟩
    let z := obs A (outer u v)
    have hsup := le_csSup hb (show (dot y z)^2 / dot z z ∈ Q from ⟨u,v,hu,hv,rfl⟩)
    change dot y y - sSup Q ≤ loss y z
    have eq1 := quad y z 1
    simp only [one_mul, mul_one, one_pow] at eq1
    rw [eq1]
    by_cases hz : dot z z = 0
    · have hz' := zeroDot z hz
      simp [hz', dot] at hsup ⊢
      linarith
    · have hp : 0 < dot z z := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))) (Ne.symm hz)
      have hh := (div_le_iff₀ hp).mp hsup
      nlinarith [sq_nonneg (dot y z - dot z z), mul_pos hp hp]
  · intro b hlow
    have hbound : sSup Q ≤ dot y y - b := by
      apply csSup_le hQ
      rintro r ⟨u,v,hu,hv,rfl⟩
      let z := obs A (outer u v)
      have hscale (t : ℝ) (ht : t ≠ 0) : b ≤ dot y y - 2*t*dot y z + t^2*dot z z := by
        rw [← quad]
        have htu : (fun i => t*u i) ≠ (0 : V n) := by
          intro he; apply hu; funext i; exact (mul_eq_zero.mp (congrFun he i)).resolve_left ht
        exact hlow ⟨_,⟨_,v,htu,hv,rfl⟩,congrArg (loss y) (scaleObs A u v t).symm⟩
      have hall : ∀ t : ℝ, b ≤ dot y y - 2*t*dot y z + t^2*dot z z := by
        intro t
        by_cases ht : t = 0
        · subst t
          apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => b) (g := fun s : ℝ => dot y y - 2*s*dot y z + s^2*dot z z) (b := 𝓝[≠] (0:ℝ)) tendsto_const_nhds
          · apply ContinuousWithinAt.tendsto; fun_prop
          · filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with s hs using hscale s hs
        · exact hscale t ht
      have hh := hall (dot y z / dot z z)
      rw [opt] at hh
      linarith
    linarith
