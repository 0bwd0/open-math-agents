import OMAStatements.S_mo_453801
import Mathlib
open OMA.S_mo_453801
private def shift (a : Cube) (t : ℝ) : Cube := fun i j k => a i j k + (if (i.val+j.val+k.val)%2 = 0 then t else -t)
private lemma bounds (a : Cube) (t : ℝ) : (∀ i j k, 0 ≤ shift a t i j k) ↔ lo a ≤ t ∧ t ≤ hi a := by
 simp [Fin.forall_fin_two, shift, lo, hi, max_le_iff, le_min_iff] <;> constructor <;> intro h <;> grind
private lemma summ (p q r : PairMass) (d : Cube) (h : fits p q r d) : consistent p q r ∧ d = table p q r (d 0 0 0) := by
 rcases h with ⟨_,h,j,k⟩
 simp only [Fin.forall_fin_two, Fin.sum_univ_two] at h j k
 constructor
 · simp only [consistent, Fin.forall_fin_two, Fin.sum_univ_two]; grind
 · funext x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [table,base] <;> grind
private lemma fit (p q r : PairMass) (h : consistent p q r) (t : ℝ) (ht : lo (base p q r) ≤ t ∧ t ≤ hi (base p q r)) : fits p q r (table p q r t) := by
 refine ⟨(bounds _ _).2 ht, ?_⟩
 simp only [consistent, Fin.forall_fin_two, Fin.sum_univ_two] at h
 norm_num [Fin.forall_fin_two,Fin.sum_univ_two, table,base] <;> grind
private lemma root (a : Cube) (h : lo a ≤ hi a) : ∃ t ∈ Set.Icc (lo a) (hi a), evenProd (shift a t) = oddProd (shift a t) := by
 let f := fun t => evenProd (shift a t) - oddProd (shift a t)
 have hc : Continuous f := by dsimp [f,evenProd,oddProd,shift]; fun_prop
 have hL := (bounds a _).2 ⟨le_rfl,h⟩
 have hR := (bounds a _).2 ⟨h,le_rfl⟩
 have zl : evenProd (shift a (lo a)) = 0 := by
  norm_num [evenProd,shift,lo,max_def]; split_ifs <;> simp_all
 have zr : oddProd (shift a (hi a)) = 0 := by
  norm_num [oddProd,shift,hi,min_def]; split_ifs <;> simp_all
 have l : 0 ≤ oddProd (shift a (lo a)) := mul_nonneg (mul_nonneg (mul_nonneg (hL _ _ _) (hL _ _ _)) (hL _ _ _)) (hL _ _ _)
 have r : 0 ≤ evenProd (shift a (hi a)) := mul_nonneg (mul_nonneg (mul_nonneg (hR _ _ _) (hR _ _ _)) (hR _ _ _)) (hR _ _ _)
 obtain ⟨t,ht,he⟩ := intermediate_value_Icc h hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f (lo a)) (f (hi a)) by dsimp [f]; constructor <;> linarith)
 exact ⟨t,ht,sub_eq_zero.mp he⟩
private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : -(y * Real.log y) ≤ -(x * Real.log x) - (y-x)*(Real.log x+1) := by
 by_cases hz : y = 0
 · subst y; simp; linarith
 have h := mul_le_mul_of_nonneg_right (Real.self_sub_one_le_mul_log (div_nonneg hy hx.le)) hx.le
 rw [Real.log_div hz hx.ne'] at h
 field_simp [hx.ne'] at h
 nlinarith
private lemma logs4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : Real.log (a*b*c*d) = Real.log a + Real.log b + Real.log c + Real.log d := by
 rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hb.ne']
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma optimal (a : Cube) (t s : ℝ) (ht : ∀ i j k, 0 ≤ shift a t i j k) (hs : ∀ i j k, 0 ≤ shift a s i j k) (hr : evenProd (shift a t) = oddProd (shift a t)) : entropy (shift a s) ≤ entropy (shift a t) := by
 by_cases he : t = s
 · subst s; rfl
 have pos : ∀ i j k, 0 < shift a t i j k := by
  simp only [Fin.forall_fin_two] at ht hs ⊢
  norm_num [shift,evenProd,oddProd] at ht hs hr ⊢
  by_contra hn
  have z : (a 0 0 0 + t)*(a 0 1 1 + t)*(a 1 0 1 + t)*(a 1 1 0 + t) = 0 ∨ (a 0 0 1 + -t)*(a 0 1 0 + -t)*(a 1 0 0 + -t)*(a 1 1 1 + -t) = 0 := by simp only [mul_eq_zero]; grind
  simp only [← hr, or_self] at z
  have w := hr.symm.trans z
  simp only [mul_eq_zero] at z w
  apply he; apply le_antisymm
  · clear hn hr w; rcases z with ((z|z)|z)|z <;> linarith
  · clear hn hr z; rcases w with ((w|w)|w)|w <;> linarith
 have logs := congrArg Real.log hr
 unfold evenProd oddProd at logs
 rw [logs4 (pos _ _ _) (pos _ _ _) (pos _ _ _) (pos _ _ _), logs4 (pos _ _ _) (pos _ _ _) (pos _ _ _) (pos _ _ _)] at logs
 have H (i j k : B) := tangent (pos i j k) (hs i j k)
 have total := add_le_add (add_le_add (add_le_add (H 0 0 0) (H 0 0 1)) (add_le_add (H 0 1 0) (H 0 1 1))) (add_le_add (add_le_add (H 1 0 0) (H 1 0 1)) (add_le_add (H 1 1 0) (H 1 1 1)))
 simp only [entropy,Fin.sum_univ_two]
 apply total.trans_eq
 norm_num [shift] at logs ⊢
 linear_combination (t-s)*logs
theorem OMA.solution : type_of% @OMA.S_mo_453801.main := by
 intro p q r _ _ _
 constructor
 · constructor
   · rintro ⟨d,hd⟩; obtain ⟨hc,he⟩ := summ _ _ _ _ hd
     have hn := hd.1; rw [he] at hn
     obtain ⟨l,u⟩ := (bounds (base p q r) (d 0 0 0)).1 hn
     exact ⟨hc,l.trans u⟩
   · rintro ⟨hc,h⟩; exact ⟨_,fit _ _ _ hc _ ⟨le_rfl,h⟩⟩
 · intro hc h; obtain ⟨t,ht,hr⟩ := root _ h
   have hf := fit p q r hc t ht
   refine ⟨t,ht,hr,hf,?_⟩
   intro e he; obtain ⟨_,hu⟩ := summ _ _ _ _ he
   have hp := he.1; rw [hu] at hp ⊢
   exact optimal (base p q r) t (e 0 0 0) hf.1 hp hr
