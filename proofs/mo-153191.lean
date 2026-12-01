import OMAStatements.S_mo_153191
import Mathlib
open Filter Set Topology OMA.S_mo_153191
namespace Ex153
noncomputable def w (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
private theorem wp (i : ℕ) : 0 < w i := by unfold w; positivity
private theorem wm {n i : ℕ} (h : n ≤ i) : w i ≤ w n := by unfold w; gcongr
private theorem w1 (i : ℕ) : w i ≤ 1 := by simpa [w] using wm (Nat.zero_le i)
noncomputable def v (x : V) (i : ℕ) := x.1 i + x.2.1 i + w i * x.2.2 i
def C : Set V := {x | ∀ i, 0 ≤ x.1 i ∧ 0 ≤ x.2.1 i ∧ 0 ≤ v x i}
private theorem ord (x y : V) : leC C x y ↔ ∀ i, x.1 i ≤ y.1 i ∧ x.2.1 i ≤ y.2.1 i ∧ v x i ≤ v y i := by
  change (∀ i, 0 ≤ y.1 i - x.1 i ∧ 0 ≤ y.2.1 i - x.2.1 i ∧ 0 ≤ y.1 i - x.1 i + (y.2.1 i - x.2.1 i) + w i * (y.2.2 i - x.2.2 i)) ↔ _
  simp only [sub_nonneg, v]; constructor <;> intro h i <;> obtain ⟨a,b,c⟩ := h i <;> exact ⟨a,b,by linarith⟩
private theorem cl : IsClosed C := by
  have e (i : ℕ) := (BoundedContinuousFunction.lipschitz_eval_const (β := ℝ) i).continuous
  have a (i : ℕ) : Continuous (fun x : V => x.1 i) := (e i).comp continuous_fst
  have b (i : ℕ) : Continuous (fun x : V => x.2.1 i) := (e i).comp (continuous_fst.comp continuous_snd)
  have c (i : ℕ) : Continuous (fun x : V => x.2.2 i) := (e i).comp (continuous_snd.comp continuous_snd)
  have eqn : C = ⋂ i : ℕ, ({x : V | 0 ≤ x.1 i} ∩ ({x : V | 0 ≤ x.2.1 i} ∩ {x : V | 0 ≤ v x i})) := by ext; simp [C]
  rw [eqn]; exact isClosed_iInter fun i => (isClosed_le continuous_const (a i)).inter ((isClosed_le continuous_const (b i)).inter (isClosed_le continuous_const (((a i).add (b i)).add (continuous_const.mul (c i)))))
noncomputable def k (s : ℝ) : B := BoundedContinuousFunction.const ℕ s
noncomputable def E (s : ℝ) : V := (k s,k s,0)
private theorem solid : (interior C).Nonempty := by
  refine ⟨E 1, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1/2, by norm_num, ?_⟩)⟩
  intro x hx i
  have hh := Metric.mem_ball.mp hx
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff] at hh
  rw [Prod.norm_def, max_lt_iff] at hh
  have f (g : B) (h : ‖g‖ < 1/2) := lt_of_le_of_lt (g.norm_coe_le_norm i) h
  have a := abs_lt.mp (f _ hh.1); have b := abs_lt.mp (f _ hh.2.1); have c := abs_lt.mp (f _ hh.2.2)
  change -(1/2 : ℝ) < x.1 i - 1 ∧ _ at a
  change -(1/2 : ℝ) < x.2.1 i - 1 ∧ _ at b
  change -(1/2 : ℝ) < x.2.2 i - 0 ∧ _ at c
  refine ⟨by linarith [a.1],by linarith [b.1],?_⟩; unfold v; nlinarith [mul_nonneg (wp i).le (show 0 ≤ x.2.2 i + 1/2 by linarith [c.1]), w1 i,a.1,b.1]
noncomputable def spike (n : ℕ) : B := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if n = i then w n else 0) (w n) (by intro i; split <;> simp [Real.norm_eq_abs, abs_of_pos (wp n), (wp n).le])
noncomputable def tail (n : ℕ) : B := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if n ≤ i then w i else 0) 1 (by intro i; split <;> simp [Real.norm_eq_abs, abs_of_pos (wp i),w1])
noncomputable def flag (n : ℕ) : B := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if n ≤ i then 1 else 0) 1 (by intro i; split <;> norm_num)
noncomputable def X (n : ℕ) : V := (spike n,-spike n,0)
noncomputable def U (n : ℕ) : V := (tail n,0,-flag n)
noncomputable def L (n : ℕ) : V := (0,-tail n,flag n)
private theorem sp (n i : ℕ) : spike n i = (if n = i then w n else 0) := rfl
private theorem ta (n i : ℕ) : tail n i = (if n ≤ i then w i else 0) := rfl
private theorem fl (n i : ℕ) : flag n i = (if n ≤ i then 1 else 0) := rfl
private theorem vx (n i : ℕ) : v (X n) i = 0 := by simp [v,X]
private theorem vu (n i : ℕ) : v (U n) i = 0 := by by_cases h : n ≤ i <;> simp [v,U,ta,fl,h]
private theorem vl (n i : ℕ) : v (L n) i = 0 := by by_cases h : n ≤ i <;> simp [v,L,ta,fl,h]
private theorem snon (n i : ℕ) : 0 ≤ spike n i := by rw [sp]; split <;> first | exact (wp n).le | exact le_rfl
private theorem tnon (n i : ℕ) : 0 ≤ tail n i := by by_cases h : n ≤ i <;> simp [ta,h,(wp i).le]
private theorem st (n m i : ℕ) (h : n ≤ m) : spike m i ≤ tail n i := by
  by_cases hm : m = i
  · subst i; simp [sp, ta, h]
  · simpa [sp,hm] using tnon n i
private theorem bounds (n m : ℕ) (h : n ≤ m) : leC C (L n) (X m) ∧ leC C (X m) (U n) := by
  constructor
  · apply (ord _ _).2; intro i
    exact ⟨snon m i,neg_le_neg (st n m i h),by rw [vl,vx]⟩
  · apply (ord _ _).2; intro i
    exact ⟨st n m i h,neg_nonpos.mpr (snon m i),by rw [vx,vu]⟩
private theorem best (n : ℕ) (z : V) : ((∀ m ≥ n, leC C z (X m)) → leC C z (L n)) ∧ ((∀ m ≥ n, leC C (X m) z) → leC C (U n) z) := by
  constructor
  · intro H
    apply (ord _ _).2; intro i
    let j := max n i + 1
    have hjn : n ≤ j := by omega
    have hji : j ≠ i := by omega
    have A := (ord _ _).1 (H j hjn) i
    have B : v z i ≤ 0 := by simpa [vx] using A.2.2
    have p : z.1 i ≤ 0 := by simpa [X,sp,hji] using A.1
    have q : z.2.1 i ≤ -tail n i := by
      by_cases hn : n ≤ i
      · have D := (ord _ _).1 (H i hn) i
        simpa [X,sp,ta,hn] using D.2.1
      · simpa [X,sp,hji,ta,hn] using A.2.1
    exact ⟨p,q,by simpa [vl] using B⟩
  · intro H
    apply (ord _ _).2; intro i
    let j := max n i + 1
    have hjn : n ≤ j := by omega
    have hji : j ≠ i := by omega
    have A := (ord _ _).1 (H j hjn) i
    have B : 0 ≤ v z i := by simpa [vx] using A.2.2
    have q : 0 ≤ z.2.1 i := by simpa [X,sp,hji] using A.2.1
    have p : tail n i ≤ z.1 i := by
      by_cases hn : n ≤ i
      · have D := (ord _ _).1 (H i hn) i
        simpa [X,sp,ta,hn] using D.1
      · simpa [X,sp,hji,ta,hn] using A.1
    exact ⟨p,q,by simpa [vu] using B⟩
private theorem ux (n : ℕ) : 1 ≤ ‖U n‖ := by
  have h := (flag n).norm_coe_le_norm n
  simp [fl] at h
  simpa [U,Prod.norm_def] using (show (1:ℝ) ≤ max ‖tail n‖ (max ‖(0:B)‖ ‖-flag n‖) from le_trans h (by simp))
private theorem nx (n : ℕ) : ‖X n‖ ≤ w n := by
  have h : ‖spike n‖ ≤ w n := (BoundedContinuousFunction.norm_le (wp n).le).mpr (by intro i; rw [sp]; split <;> simp [Real.norm_eq_abs,abs_of_pos (wp n),(wp n).le])
  simp [X,Prod.norm_def,h]
private theorem tw : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
private theorem notNormal : ¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : V, leC C 0 x → leC C x y → ‖x‖ ≤ K * ‖y‖ := by
  rintro ⟨K,hK,H⟩
  have sm : Tendsto (fun n => K*w n) atTop (𝓝 0) := by simpa using tw.const_mul K
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp sm 1 (by norm_num)
  have a : leC C 0 (U n) := (ord _ _).2 (by intro i; refine ⟨tnon n i,le_rfl,?_⟩; rw [vu]; simp [v])
  have b : leC C (U n) (E (w n)) := (ord _ _).2 (by
    intro i; refine ⟨?_,(wp n).le,?_⟩
    · change tail n i ≤ w n; rw [ta]; split <;> first | apply wm; assumption | exact (wp n).le
    · rw [vu]; simp [E,k,v,(wp n).le])
  have ne : ‖E (w n)‖ = w n := by simp [E,k,Prod.norm_def,BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs,abs_of_pos (wp n), (wp n).le]
  have h := H _ _ a b; rw [ne] at h
  have s := hn n le_rfl; simp at s
  have hk0 : 0 ≤ K := le_trans (by norm_num) hK
  have sw : K * w n < 1 := by simpa [abs_of_nonneg hk0, abs_of_pos (wp n)] using s
  linarith [ux n]
end Ex153
open Ex153
theorem OMA.solution : type_of% @OMA.S_mo_153191.main := by
  refine ⟨C,cl,solid,?_,?_,?_,?_,notNormal,X,L,U,?_,?_,?_⟩
  · intro i; simp [v]
  · intro x hx y hy i; obtain ⟨a,b,c⟩ := hx i; obtain ⟨d,e,f⟩ := hy i
    refine ⟨add_nonneg a d,add_nonneg b e,?_⟩
    dsimp [v] at c f ⊢; nlinarith [c,f]
  · intro r hr x hx i; obtain ⟨a,b,c⟩ := hx i
    refine ⟨mul_nonneg hr a,mul_nonneg hr b,?_⟩
    dsimp [v] at c ⊢; nlinarith [mul_nonneg hr c]
  · intro x hx hn; ext i <;> have A := hx i <;> have D := hn i <;> simp [v] at A D ⊢
    all_goals
      have p : x.1 i = 0 := by linarith [A.1,D.1]
      have q : x.2.1 i = 0 := by linarith [A.2.1,D.2.1]
      first | exact p | exact q | apply (mul_eq_zero.mp (show w i * x.2.2 i = 0 by nlinarith [A.2.2,D.2.2])).resolve_left (wp i).ne'
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) nx tw)
  · intro n; exact ⟨fun m h => (bounds n m h).1, fun z => (best n z).1, fun m h => (bounds n m h).2, fun z => (best n z).2⟩
  · intro h; obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp h.2 1 (by norm_num); have s := hn n le_rfl; rw [dist_zero_right] at s; linarith [ux n]
