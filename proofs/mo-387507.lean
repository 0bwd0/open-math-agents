import OMAStatements.S_mo_387507
import Mathlib
open OMA.S_mo_387507
private noncomputable def v (i : Fin 4) : Pt := if i.val = 0 then !₂[0,0] else if i.val = 1 then !₂[20,0] else if i.val = 2 then !₂[10,2] else !₂[0,1]
private noncomputable abbrev M := area (v 0) (v 1) (v 2)
private noncomputable abbrev P := per (v 0) (v 1) (v 3)
private def good (a b c : Pt) := area a b c ≤ M ∧ per a b c ≤ P ∧ area a b c + per a b c < M + P
private lemma cyc (a b c : Pt) : good a b c ↔ good b c a := by
 have t : turn a b c = turn b c a := by unfold turn; ring
 have p : per a b c = per b c a := by unfold per; ring
 simp only [good, area, t, p]
private lemma blend {a b x y z : Pt} (hx : x ∈ segment ℝ a b) (ha : good a y z) (hb : good b y z) : good x y z := by
 obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
 have hturn : turn (s • a + t • b) y z = s * turn a y z + t * turn b y z := by
  simp [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (y 1 * z 0 - y 0 * z 1) * hst
 have har : area (s • a + t • b) y z ≤ s * area a y z + t * area b y z := by
  unfold area
  rw [hturn]
  have h := abs_add_le (s * turn a y z) (t * turn b y z)
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at h
  linarith
 have d (w : Pt) := (convexOn_univ_dist w).2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
 have hper : per (s • a + t • b) y z ≤ s * per a y z + t * per b y z := by
  have h1 := d y
  have h2 := d z
  simp only [smul_eq_mul] at h1 h2
  unfold per
  rw [dist_comm z (s • a + t • b), dist_comm z a, dist_comm z b]
  nlinarith only [h1,h2,congrArg (fun u : ℝ => u * dist y z) hst]
 obtain ⟨ha1,ha2,ha3⟩ := ha
 obtain ⟨hb1,hb2,hb3⟩ := hb
 refine ⟨?_,?_,?_⟩
 · calc _ ≤ _ := har
        _ ≤ s*M+t*M := by gcongr
        _ = M := by rw [← add_mul,hst,one_mul]
 · calc _ ≤ _ := hper
        _ ≤ s*P+t*P := by gcongr
        _ = P := by rw [← add_mul,hst,one_mul]
 · let m := max (area a y z + per a y z) (area b y z + per b y z)
   have h : s*(area a y z + per a y z) + t*(area b y z + per b y z) ≤ m := by
    calc _ ≤ s*m + t*m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs) (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
         _ = _ := by rw [← add_mul,hst,one_mul]
   have hm : m < M + P := max_lt ha3 hb3
   linarith only [har,hper,h,hm]
set_option maxHeartbeats 8000000 in
private lemma vertices (i j k : Fin 4) : good (v i) (v j) (v k) := by
 have bounds (n l u : ℝ) (hn : 0 ≤ n) (hl : 0 ≤ l) (hu : 0 ≤ u) (h1 : l^2 ≤ n) (h2 : n ≤ u^2) : l ≤ Real.sqrt n ∧ Real.sqrt n ≤ u := by constructor <;> nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg n]
 have h1 := bounds 401 20 (201/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 have h2 := bounds 104 10 (103/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 have h3 := bounds 101 10 (101/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [good, M, P, area, turn, per, v, Fin.val_natCast, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq] <;> (split_ands <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2])
private lemma allgood {x y z : Pt} (hx : curve v x) (hy : curve v y) (hz : curve v z) : good x y z := by
 have step {a b c : Pt} (ha : curve v a) (hh : ∀ i, good (v i) b c) : good a b c := by
  obtain ⟨i,hi⟩ := ha
  exact blend hi (hh i) (hh _)
 apply step hx
 intro i
 apply (cyc ..).mpr
 apply step hy
 intro j
 apply (cyc ..).mpr
 apply step hz
 intro k
 exact (cyc ..).mpr (vertices i j k)
private lemma onv (i : Fin 4) : curve v (v i) := ⟨i,left_mem_segment ..⟩
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_387507.main := by
 refine ⟨v, ?_, ⟨v 0,v 1,v 2,onv _,onv _,onv _,?_,?_⟩, ⟨v 0,v 1,v 3,onv _,onv _,onv _,?_,?_⟩, ?_⟩
 · intro i j k hij hjk
   fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v,turn, Fin.val_natCast,Fin.lt_def] at *
 · norm_num [area,v,turn,Fin.val_natCast]
 · exact fun _ _ _ ha hb hc => (allgood ha hb hc).1
 · norm_num [area,v,turn,Fin.val_natCast]
 · exact fun _ _ _ ha hb hc => (allgood ha hb hc).2.1
 · rintro ⟨x,y,z,ha,hp⟩
   have h := (allgood ha.1 ha.2.1 ha.2.2.1).2.2
   exact (not_le_of_gt h) (add_le_add (ha.2.2.2.2 _ _ _ (onv 0) (onv 1) (onv 2)) (hp.2.2.2.2 _ _ _ (onv 0) (onv 1) (onv 3)))
