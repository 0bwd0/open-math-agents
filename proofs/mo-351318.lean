import OMAStatements.S_mo_351318
import Mathlib
open OMA.S_mo_351318 Finset Set Filter Topology
private def Q {n : ℕ} (a d : Fin n → ℝ) := ∑ i, a i * d i ^ 2
private def L {n : ℕ} (a b x d : Fin n → ℝ) := ∑ i, (a i * x i - b i) * d i
private theorem expand {n : ℕ} (a b x d : Fin n → ℝ) (t : ℝ) : cost a b (x + t • d) = cost a b x + 2*t*L a b x d + t^2*Q a d := by
 simp only [cost,L,Q,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 apply sum_congr rfl; intros; ring
private theorem qzero {n : ℕ} {a d : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hq : Q a d = 0) : d = 0 := by
 funext i
 have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => a j*d j^2) (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ i)
 change _ ≤ Q a d at h
 rw [hq] at h
 simpa using (show d i = 0 by by_contra hn; exact (not_lt_of_ge h) (mul_pos (ha i) (sq_pos_of_ne_zero hn)))
private theorem attain {n m : ℕ} (a b : Fin n → ℝ) (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (v : Fin n → ℝ) (hv : feasible E f v) (ha : ∀ i, 0 < a i) : ∃ x, feasible E f x ∧ ∀ y, feasible E f y → cost a b x ≤ cost a b y := by
 classical
 let c := fun i => b i / a i
 let g := fun x : Fin n → ℝ => ∑ i, a i * (x i - c i)^2
 have ident (x : Fin n → ℝ) : g x = cost a b x + ∑ i, b i ^ 2 / a i := by
  unfold g cost; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; dsimp [c]; field_simp [(ha i).ne']; ring
 let R := fun i => Real.sqrt (g v / a i) + |c i|
 have box (x : Fin n → ℝ) (h : g x ≤ g v) : x ∈ Icc (-R) R := by
  have bound (i : Fin n) : |x i| ≤ R i := by
   have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j => a j * (x j - c j)^2) (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ i)
   have hh : (x i - c i)^2 ≤ g v / a i := (le_div_iff₀ (ha i)).2 (by simpa [mul_comm] using hs.trans h)
   have hroot := Real.sqrt_le_sqrt hh
   rw [Real.sqrt_sq_eq_abs] at hroot
   calc |x i| = |(x i - c i) + c i| := by ring_nf
        _ ≤ _ := (abs_add_le ..).trans (add_le_add_left hroot _)
  exact ⟨fun i => (abs_le.mp (bound i)).1, fun i => (abs_le.mp (bound i)).2⟩
 have hc : IsClosed {x | feasible E f x} := by
  have hE : IsClosed {x | E.mulVec x = f} := by
   apply isClosed_eq _ continuous_const
   apply continuous_pi; intro j; unfold Matrix.mulVec dotProduct; fun_prop
  have hN : IsClosed (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) := isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  rw [Set.iInter_setOf] at hN
  exact hE.inter hN
 have hg : Continuous g := by unfold g; fun_prop
 obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.inter_right hc : IsCompact (Icc (-R) R ∩ {x | feasible E f x})).exists_isMinOn ⟨v,box v le_rfl,hv⟩ hg.continuousOn
 refine ⟨x,hx.2,fun y hy => ?_⟩
 have hv' : g x ≤ g v := hmin (show v ∈ Icc (-R) R ∩ {x | feasible E f x} from ⟨box v le_rfl,hv⟩)
 have hh : g x ≤ g y := by
  by_cases h : g y ≤ g v
  · exact hmin ⟨box y h,hy⟩
  · exact hv'.trans (le_of_not_ge h)
 linarith [ident x, ident y]
private theorem localSlope {n m : ℕ} {a b x d : Fin n → ℝ} {E : Matrix (Fin m) (Fin n) ℝ} {f : Fin m → ℝ} (hx : feasible E f x) (hm : ∀ y, feasible E f y → cost a b x ≤ cost a b y) (hd : E.mulVec d = 0) (hz : ∀ i, x i = 0 → 0 ≤ d i) : 0 ≤ L a b x d := by
 have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ x i + t*d i := by
  apply Filter.eventually_all.mpr; intro i
  by_cases h : x i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [h] using mul_nonneg (le_of_lt (show 0 < t from ht)) (hz i h)
  · have hc : Continuous (fun t : ℝ => x i + t*d i) := by fun_prop
    exact ((hc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < x i + 0*d i by simpa using lt_of_le_of_ne (hx.2 i) (Ne.symm h)))).filter_mono nhdsWithin_le_nhds).mono fun _ hh => hh.le
 have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ 2*L a b x d + t*Q a d := by
  filter_upwards [hpos,self_mem_nhdsWithin] with t ht hp
  have hh := hm (x+t • d) ⟨by simp [Matrix.mulVec_add,Matrix.mulVec_smul,hx.1,hd],ht⟩
  rw [expand] at hh
  exact le_of_not_gt fun h => by nlinarith [mul_neg_of_pos_of_neg (show 0 < t from hp) h]
 have hc : Continuous (fun t : ℝ => 2*L a b x d + t*Q a d) := by fun_prop
 have h := ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
 simp at h; linarith
theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
 classical
 intro n m _ _ a b E f v ha _ _ _ _ _ _ hv _
 constructor
 · intro Z x y hx hy
   let d := x-y
   have hd : E.mulVec d = 0 := by simp [d,Matrix.mulVec_sub,hx.1,hy.1]
   have hz (i) (hi : i ∈ Z) : d i = 0 := by simp [d,hx.2.1 i hi,hy.2.1 i hi]
   have hh : Q a d = L a b x d - L a b y d := by
    unfold Q L; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; simp [d]; ring
   rw [show L a b x d = 0 from hx.2.2 d hd hz,show L a b y d = 0 from hy.2.2 d hd hz,sub_self] at hh
   exact sub_eq_zero.mp (qzero ha hh)
 · dsimp only
   obtain ⟨x,hx,hm⟩ := attain a b E f v hv ha
   have hC : feasible E f x ∧ ∃ Z, faceSystem a b E f Z x := by
     refine ⟨hx, Finset.univ.filter (fun i => x i = 0),hx.1,fun i hi => (mem_filter.mp hi).2,?_⟩
     intro d hd hz
     have hz' (i) (hi : x i = 0) := hz i (mem_filter.mpr ⟨mem_univ _,hi⟩)
     have h := localSlope hx hm hd fun i hi => (hz' i hi).ge
     have hn := localSlope hx hm (d := -d) (by simp [Matrix.mulVec_neg,hd]) fun i hi => by simp [hz' i hi]
     simp [L,Finset.sum_neg_distrib] at hn
     unfold L at h; linarith
   have hstrict (y) (hy : feasible E f y) (hne : y ≠ x) : cost a b x < cost a b y := by
     let d := y-x
     have hd : E.mulVec d = 0 := by simp [d,Matrix.mulVec_sub,hy.1,hx.1]
     have h := localSlope hx hm hd fun i hi => by simpa [d,hi] using hy.2 i
     have eqn := expand a b x d 1
     have hxy : x + (1:ℝ) • d = y := by simp [d]
     rw [hxy] at eqn
     have hn : 0 ≤ Q a d := sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
     by_contra! hle
     exact hne (sub_eq_zero.mp (qzero ha (by nlinarith : Q a d = 0)))
   refine ⟨x,hC,hstrict,fun y => ⟨fun hy => ?_,fun he => ?_⟩⟩
   · by_contra h; exact (not_le_of_gt (hstrict y hy.1.1 h)) (hy.2 x hC)
   · subst y; exact ⟨hC,fun z hz => hm z hz.1⟩
