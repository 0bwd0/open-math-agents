import OMAStatements.S_mo_124216

/-!
The real slice of the Mandelbrot set is the interval [-2, 1/4]. We derive
this directly from the quadratic iterates and compute the outer parameter
for every algebraic line along the real axis. Reflection and positive
rescaling then give two remaining families: horizontal lines above the
axis with unit direction, and lines with vertical component one.
-/

/-!
On each algebraic line meeting the set, the largest real roots of the finite
escape-circle equations decrease to the desired endpoint. All these roots
are algebraic. If consecutive roots agree, their value gives the true endpoint
at the parameter −2. An algebraic multiplier at a
periodic orbit also proves the endpoint algebraic. The multiplier argument uses
a parameter resultant and a large-parameter specialization. On the remaining
rays, one and all the squared positive critical orbit radii at the endpoint
are linearly independent over the algebraic numbers.
-/

namespace MandelMultiplier
open Polynomial Function
open scoped Polynomial
private noncomputable def iterPoly {R : Type*} [CommRing R] (c : R) : ℕ → R[X]
  | 0 => X
  | n+1 => (iterPoly c n)^2+C c

private theorem iter_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (n : ℕ) :
    (iterPoly c n).map φ=iterPoly (φ c) n := by induction n with
  | zero => simp [iterPoly]
  | succ n ih => simp [iterPoly,ih]

private theorem iter_degree {R : Type*} [CommRing R] [IsDomain R] (c : R) (n : ℕ) :
    (iterPoly c n).natDegree=2^n := by induction n with
  | zero => simp [iterPoly]
  | succ n ih => rw [iterPoly,natDegree_add_C,natDegree_pow,ih,pow_succ,Nat.mul_comm]

private theorem iter_eval (c z : ℂ) (n : ℕ) :
    (iterPoly c n).eval z=(fun x : ℂ => x^2+c)^[n] z := by induction n with
  | zero => simp [iterPoly]
  | succ n ih => simp [iterPoly,ih,Function.iterate_succ_apply']

private theorem multiplier_eval (c z : ℂ) (n : ℕ) :
    (iterPoly c n).derivative.eval z=∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z) := by
  induction n with
  | zero => simp [iterPoly]
  | succ n ih =>
    rw [iterPoly,derivative_add,derivative_pow,derivative_C,add_zero]
    simp [ih,iter_eval,Finset.prod_range_succ,mul_comm,mul_left_comm,mul_assoc]

/-- A large parameter forces every periodic orbit to avoid a large disk. -/
private theorem periodic_outside {c z : ℂ} {n : ℕ} (hn : 0<n) {r : ℝ}
    (hr : 1≤r) (hc : 2*(r+2)^2≤‖c‖) (fixed : (fun x : ℂ => x^2+c)^[n] z=z) :
    ∀ j : ℕ, r<‖(fun x : ℂ => x^2+c)^[j] z‖ := by
  classical
  let f := fun x : ℂ => x^2+c
  have per : IsPeriodicPt f n z := fixed
  let a := fun j : ℕ => ‖f^[j] z‖
  obtain ⟨i,_,great⟩ := Finset.exists_max_image (Finset.range n) a ⟨0,Finset.mem_range.mpr hn⟩
  have top (j : ℕ) : a j≤a i := by
    have h := great (j%n) (Finset.mem_range.mpr (Nat.mod_lt _ hn))
    simpa only [a,per.iterate_mod_apply j] using h
  have bound (j : ℕ) : a j^2≤a (j+1)+‖c‖ ∧ ‖c‖≤a (j+1)+a j^2 := by
    have id : f^[j+1] z=(f^[j] z)^2+c := iterate_succ_apply' f _ _
    have u := norm_sub_le (f^[j+1] z) c
    have v := norm_sub_le (f^[j+1] z) ((f^[j] z)^2)
    rw [id,add_sub_cancel_right,norm_pow] at u
    rw [id,add_sub_cancel_left,norm_pow] at v
    dsimp only [a]; rw [id]; exact ⟨u,v⟩
  have M : a i ≤ ‖c‖/2 := by
    by_contra! large
    have ge : 3<a i := by nlinarith [sq_nonneg (r-1)]
    have high : 2*a i< (a i)^2-a i := by nlinarith [mul_pos (show 0<a i by linarith) (show 0<a i-3 by linarith)]
    linarith [(bound i).1,top (i+1)]
  intro j
  change r<a j
  by_contra! small
  have non : 0≤a j := norm_nonneg _
  nlinarith [(bound j).2,top (j+1),mul_nonneg (sub_nonneg.mpr small) (show 0≤r+a j by linarith)]

private theorem fixed_degree {R : Type*} [CommRing R] [IsDomain R] (c : R) {n : ℕ} (hn : 0<n) :
    (iterPoly c n-X).natDegree=2^n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt,iter_degree]
  rw [natDegree_X,iter_degree]
  exact Nat.one_lt_pow hn.ne' (by decide)

private theorem roots_test (c l : ℂ) {n : ℕ} (hn : 0<n) (s : ℕ)
    (bound : ((iterPoly c n).derivative-C l).natDegree ≤ s) :
    (iterPoly c n-X).resultant ((iterPoly c n).derivative-C l) (2^n) s=0 ↔
      ∃ z : ℂ, (fun x : ℂ => x^2+c)^[n] z=z ∧ (iterPoly c n).derivative.eval z=l := by
  classical
  let F := iterPoly c n-X
  let H := (iterPoly c n).derivative-C l
  have deg : F.natDegree=2^n := fixed_degree c hn
  have ne : F≠0 := by
    intro z
    rw [z,natDegree_zero] at deg
    exact (Nat.ne_of_gt (by positivity : 0<2^n)) deg.symm
  change F.resultant H (2^n) s=0 ↔ _
  rw [←deg,resultant_eq_prod_eval _ _ _ bound (IsAlgClosed.splits _),
    mul_eq_zero]
  rw [or_iff_right (pow_ne_zero s (leadingCoeff_ne_zero.mpr ne))]
  rw [Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [mem_roots ne,F,H,IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero,iter_eval]

/-- An algebraic multiplier of any positive-period cycle forces an algebraic parameter. -/
theorem algebraic_of_multiplier {c z l : ℂ} {n : ℕ} (hn : 0<n) (al : IsAlgebraic ℚ l)
    (fixed : (fun x : ℂ => x^2+c)^[n] z=z)
    (mult : (∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z))=l) : IsAlgebraic ℚ c := by
  classical
  let K := algebraicClosure ℚ ℂ
  let ell : K := ⟨l,mem_algebraicClosure_iff.mpr al⟩
  let F : Polynomial (Polynomial K) := iterPoly X n-X
  let H : Polynomial (Polynomial K) := (iterPoly X n).derivative-C (C ell)
  let s := H.natDegree
  let D := F.resultant H (2^n) s
  have spec (w : ℂ) : aeval w D=0 ↔
      ∃ y : ℂ, (fun x : ℂ => x^2+w)^[n] y=y ∧ (iterPoly w n).derivative.eval y=l := by
    let φ : Polynomial K →+* ℂ := (aeval w).toRingHom
    have f : F.map φ=iterPoly w n-X := by simp [F,φ,iter_map]
    have h : H.map φ=(iterPoly w n).derivative-C l := by
      simp [H,φ,←derivative_map,iter_map,ell,K]
    have e := resultant_map_map (f := F) (g := H) (m := 2^n) (n := s) φ
    change φ D=0 ↔ _
    rw [←e,f,h]
    apply roots_test w l hn
    rw [←h];exact natDegree_map_le
  have nonzero : D≠0 := by
    let r := ‖l‖+1
    let w : ℂ := ((2*(r+2)^2 : ℝ) : ℂ)
    have hr : 1≤r := by dsimp [r];linarith [norm_nonneg l]
    have hw : 2*(r+2)^2≤‖w‖ := by rw [show ‖w‖=|2*(r+2)^2| from Complex.norm_real _, abs_of_nonneg (show 0≤2*(r+2)^2 by positivity)]
    intro hd
    obtain ⟨y,per,eq⟩ := (spec w).mp (by simp [hd])
    have large := periodic_outside hn hr hw per
    have bigger : ‖l‖ < ∏ j∈Finset.range n,‖2*((fun x : ℂ => x^2+w)^[j] y)‖ := by
      have lb (j : ℕ) : r ≤ ‖2*((fun x : ℂ => x^2+w)^[j] y)‖ := by
        rw [norm_mul];norm_num;linarith [large j]
      have le := Finset.prod_le_prod (s := Finset.range n) (f := fun _ => r)
        (fun _ _ => by linarith : ∀ j∈Finset.range n, 0≤r) (fun j _ => lb j)
      simp only [Finset.prod_const,Finset.card_range] at le
      have one : r≤r^n := le_self_pow₀ hr hn.ne'
      dsimp [r] at *
      linarith
    rw [←norm_prod,←multiplier_eval,eq] at bigger
    exact lt_irrefl _ bigger
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  apply (Algebra.IsAlgebraic.isAlgebraic_iff ℚ K).mpr
  exact ⟨D,nonzero,(spec c).mpr ⟨z,fixed,(multiplier_eval c z n).trans mult⟩⟩
end MandelMultiplier

namespace MandelRadius
open Polynomial Function ComplexConjugate
open scoped Polynomial
private abbrev K := ↥(algebraicClosure ℚ ℂ)
private noncomputable def point (c : ℂ) (n : ℕ) := (fun x : ℂ => x^2+c)^[n] 0
private theorem point_succ (c : ℂ) (n : ℕ) : point c (n+1)=(point c n)^2+c := iterate_succ_apply' _ _ _
private noncomputable def crit (A U : K) : ℕ → K[X]
  | 0 => C U*X+C A
  | n+1 => (crit A U n)^2+(C U*X+C A)

private theorem critDegree (A U : K) (hu : U≠0) (n : ℕ) : (crit A U n).natDegree=2^n := by
  have first : (C U*X+C A).natDegree=1 := by rw [natDegree_add_C,natDegree_C_mul_X _ hu]
  induction n with
  | zero => simpa [crit] using first
  | succ n ih =>
    rw [crit,natDegree_add_eq_left_of_natDegree_lt, natDegree_pow,ih,pow_succ,Nat.mul_comm]
    rw [first,natDegree_pow,ih]
    have : 0<2^n := by positivity
    omega

private theorem crit_eval (A U : K) (t : ℝ) (n : ℕ) :
    aeval (t : ℂ) (crit A U n)=point (A.val+(t : ℂ)*U.val) (n+1) := by
  induction n with
  | zero =>
    rw [crit,map_add,map_mul,aeval_C,aeval_C,aeval_X,point_succ]
    change U.val*(t:ℂ)+A.val=(0:ℂ)^2+(A.val+(t:ℂ)*U.val)
    ring
  | succ n ih =>
    rw [crit,map_add,map_pow,ih]
    rw [point_succ _ (n+1),map_add,map_mul,aeval_C,aeval_C,aeval_X]
    congr 1
    change U.val*(t:ℂ)+A.val=A.val+(t:ℂ)*U.val
    ring

private theorem conj_point (c : ℂ) (n : ℕ) : point (conj c) n=conj (point c n) := by
  induction n with
  | zero => simp [point]
  | succ n ih =>
    rw [point_succ,point_succ,ih,map_add,map_pow]

private noncomputable def kconj (u : K) : K :=
  ⟨conj u.val,mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp u.2).algHom
    ((Complex.conjAe.restrictScalars ℚ).toAlgHom))⟩

private noncomputable def radii (a u : K) : ℕ → K[X]
  | 0 => 1
  | n+1 => crit a u n * crit (kconj a) (kconj u) n

private theorem radii_degrees (a u : K) (hu : u≠0) :
    StrictMono (fun n => (radii a u n).natDegree) ∧ ∀ n, radii a u n≠0 := by
  have vu : u.val≠0 := fun e => hu (Subtype.ext e)
  have nc : kconj u≠0 := by
    intro e
    have h := congrArg Subtype.val e
    change conj u.val=0 at h
    exact vu ((map_eq_zero _).mp h)
  have size (n : ℕ) : (radii a u (n+1)).natDegree=2^(n+1) := by
    have pos (x y : K) (ny : y≠0) : crit x y n≠0 := by
      intro h
      have v := critDegree x y ny n
      rw [h,natDegree_zero] at v
      exact (Nat.ne_of_gt (by positivity : 0<2^n)) v.symm
    rw [radii,natDegree_mul (pos _ _ hu) (pos _ _ nc),critDegree _ _ hu,critDegree _ _ nc,pow_succ]
    omega
  constructor
  · apply strictMono_nat_of_lt_succ
    rintro (_|n)
    · change (1 : K[X]).natDegree<(radii a u (0+1)).natDegree
      rw [size,natDegree_one];decide
    · rw [size,size]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rintro (_|n)
    · simp [radii]
    · intro zero
      have d := size n
      rw [zero,natDegree_zero] at d
      exact (Nat.ne_of_gt (by positivity : 0<2^(n+1))) d.symm

private noncomputable def radiusValue (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (‖point c (n+1)‖^2 : ℝ)

private theorem radius_eval (a u : K) (t : ℝ) (n : ℕ) :
    aeval (t : ℂ) (radii a u n)=radiusValue (a.val+(t:ℂ)*u.val) n := by
  cases n with
  | zero => simp [radii,radiusValue]
  | succ n =>
    simp only [radii,map_mul,crit_eval,radiusValue]
    have e : (kconj a).val+(t:ℂ)*(kconj u).val=conj (a.val+(t:ℂ)*u.val) := by simp [kconj]
    rw [e,conj_point,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem degree_independent {P : ℕ → K[X]} (inc : StrictMono (fun n => (P n).natDegree))
    (nz : ∀ n,P n≠0) : LinearIndependent K P := by
  classical
  rw [linearIndependent_iff']
  intro s f vanish j hj
  by_contra bad
  let T := s.filter (fun i => f i≠0)
  have present : j∈T := Finset.mem_filter.mpr ⟨hj,bad⟩
  let m := T.max' ⟨j,present⟩
  have hm : m∈T := Finset.max'_mem _ _
  have ms := (Finset.mem_filter.mp hm).1
  have nm := (Finset.mem_filter.mp hm).2
  have eqn := congrArg (fun Q : K[X] => Q.coeff (P m).natDegree) vanish
  simp only [finsetSum_coeff,coeff_smul,coeff_zero,smul_eq_mul] at eqn
  rw [Finset.sum_eq_single_of_mem m ms] at eqn
  · exact (mul_ne_zero nm (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr (nz m))) eqn
  · intro i hi ne
    by_cases z : f i=0
    · simp [z]
    · have small := Finset.le_max' _ i (show i∈T from Finset.mem_filter.mpr ⟨hi,z⟩)
      have deg := inc (lt_of_le_of_ne (show i ≤ m from small) ne)
      rw [coeff_eq_zero_of_natDegree_lt deg,mul_zero]

/-- For a transcendental ray parameter on an algebraic line, one and the squared
radii of all positive critical iterates are linearly independent over the algebraic numbers. -/
theorem independent_radii {a u : ℂ} {t : ℝ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (ht : Transcendental ℚ t) :
    LinearIndependent K (radiusValue (a+(t:ℂ)*u)) := by
  let A : K := ⟨a,mem_algebraicClosure_iff.mpr aa⟩
  let U : K := ⟨u,mem_algebraicClosure_iff.mpr au⟩
  have hi : Transcendental ℚ (t:ℂ) := fun h => ht ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h)
  have inj := transcendental_iff_injective.mp (hi.algebraicClosure (F := ℚ) (E := ℂ))
  obtain ⟨inc,nz⟩ := radii_degrees A U (fun e => nu (congrArg Subtype.val e))
  have li := (degree_independent inc nz).map' (aeval (t:ℂ)).toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  exact (show (fun n => (aeval (t:ℂ)) (radii A U n))=radiusValue (a+(t:ℂ)*u) from funext (radius_eval A U t)) ▸ li

theorem algebraic_of_radius {a u : ℂ} {t r : ℝ} {n : ℕ} (aa : IsAlgebraic ℚ a)
    (au : IsAlgebraic ℚ u) (nu : u≠0) (ar : IsAlgebraic ℚ r)
    (eq : ‖point (a+(t:ℂ)*u) (n+1)‖=r) : IsAlgebraic ℚ t := by
  let A : K := ⟨a,mem_algebraicClosure_iff.mpr aa⟩
  let U : K := ⟨u,mem_algebraicClosure_iff.mpr au⟩
  let R : K := ⟨(r:ℂ),mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr ar)⟩
  have du := (radii_degrees A U (fun e => nu (congrArg Subtype.val e))).1 (show 0<n+1 by omega)
  have neq : radii A U (n+1)-C (R^2)≠0 := by
    intro z
    rw [sub_eq_zero] at z
    change (1 : K[X]).natDegree < (radii A U (n+1)).natDegree at du
    rw [z,natDegree_C,natDegree_one] at du
    exact lt_irrefl _ du
  have z : aeval (t:ℂ) (radii A U (n+1)-C (R^2))=0 := by
    rw [map_sub,aeval_C,radius_eval,sub_eq_zero]
    change ((‖point (a+(t:ℂ)*u) (n+1)‖^2:ℝ):ℂ)=(r:ℂ)^2
    rw [eq,Complex.ofReal_pow]
  have ak : IsAlgebraic K (t:ℂ) := ⟨_,neq,z⟩
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp (ak.restrictScalars ℚ)
end MandelRadius

namespace MandelEscape
open Function Set Filter OMA.S_mo_124216
open scoped Topology
private noncomputable def crit (c : ℂ) (n : ℕ) := (fun z : ℂ => z^2+c)^[n] 0
private theorem step (c : ℂ) (n : ℕ) : crit c (n+1)=(crit c n)^2+c := iterate_succ_apply' _ _ _

private theorem escape {c : ℂ} (k : ℕ) (big : 2<‖crit c k‖) (above : ‖c‖≤‖crit c k‖) :
    c∉mandelbrot := by
  let A := ‖crit c k‖
  let d := A*(A-2)
  have ha : 2<A := big
  have pd : 0<d := mul_pos (by linarith) (by linarith)
  have inc (n : ℕ) (ht : A≤‖crit c n‖) : ‖crit c n‖+d ≤ ‖crit c (n+1)‖ := by
    have e := norm_sub_le (crit c (n+1)) c
    rw [step,add_sub_cancel_right,norm_pow] at e
    have lo : ‖c‖≤A := above
    rw [←step] at e
    dsimp only [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤‖crit c n‖+A-1 by linarith)]
  have grow (j : ℕ) : A+j*d ≤ ‖crit c (k+j)‖ := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      have c0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pd.le
      have v := inc (k+j) (by linarith)
      push_cast; change A+(j+1)*d ≤ ‖crit c (k+j+1)‖
      linarith
  rintro ⟨R,hR⟩
  obtain ⟨j,h⟩ := exists_nat_gt ((R-A)/d)
  have := (div_lt_iff₀ pd).mp h
  exact (not_lt_of_ge (hR (k+j))) (by change R<‖crit c (k+j)‖;linarith [grow j])

theorem disk_criterion (c : ℂ) : c∈mandelbrot ↔ ∀ n : ℕ, ‖crit c n‖ ≤ 2 := by
  constructor
  · intro hm
    have one : crit c 1=c := by simp [crit]
    have rc : ‖c‖≤2 := by
      by_contra! bad
      exact escape (c := c) 1 (by rwa [one]) (by rw [one]) hm
    intro n
    by_contra! bad
    exact escape n bad (rc.trans bad.le) hm
  · exact fun h => ⟨2,h⟩

private theorem crit_cont (n : ℕ) : Continuous (fun c => crit c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [step];exact (ih.pow 2).add continuous_id

private noncomputable def slice (a u : ℂ) (n : ℕ) :=
  {t : ℝ | ∀ j : Fin (n+2), ‖crit (a+(t:ℂ)*u) j.val‖ ≤ 2}

private theorem slice_closed (a u : ℂ) (n : ℕ) : IsClosed (slice a u n) := by
  change IsClosed {t : ℝ | ∀ j : Fin (n+2), _}
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_le _ continuous_const
  exact ((crit_cont j.val).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm

private theorem above_bound (a u : ℂ) (nu : u≠0) (n : ℕ) : BddAbove (slice a u n) := by
  refine ⟨(2+‖a‖)/‖u‖,?_⟩
  intro t ht
  have e := ht (⟨1,by omega⟩ : Fin (n+2))
  have l : ‖a+(t:ℂ)*u‖≤2 := by simpa [crit] using e
  have b := norm_sub_le (a+(t:ℂ)*u) a
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs] at b
  exact (le_div_iff₀ (norm_pos_iff.mpr nu)).mpr ((mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg u)).trans (by linarith))

private theorem in_slice {a u : ℂ} {t : ℝ} (hm : a+(t:ℂ)*u∈mandelbrot) (n : ℕ) :
    t∈slice a u n := fun j => (disk_criterion _).mp hm j.val

private theorem slice_max {a u : ℂ} (ha : a∈mandelbrot) (nu : u≠0) (n : ℕ) :
    IsGreatest (slice a u n) (sSup (slice a u n)) :=
  (slice_closed a u n).isGreatest_csSup ⟨0,in_slice (by simpa using ha) n⟩ (above_bound a u nu n)

private theorem hits_circle {a u : ℂ} (ha : a∈mandelbrot) (nu : u≠0) (n : ℕ) :
    ∃ j : Fin (n+2), 0<j.val ∧ ‖crit (a+((sSup (slice a u n):ℝ):ℂ)*u) j.val‖=2 := by
  let t := sSup (slice a u n)
  have g := slice_max ha nu n
  by_contra! bad
  have strict (j : Fin (n+2)) : ‖crit (a+(t:ℂ)*u) j.val‖<2 := by
    rcases Nat.eq_zero_or_pos j.val with z|z
    · simp [z,crit]
    · exact lt_of_le_of_ne (g.1 j) (bad j z)
  have nb : ∀ᶠ v : ℝ in 𝓝 t, ∀ j : Fin (n+2), ‖crit (a+(v:ℂ)*u) j.val‖<2 := by
    apply Filter.eventually_all.mpr
    intro j
    exact (((crit_cont j.val).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.continuousAt).eventually_lt continuousAt_const (strict j)
  obtain ⟨v,hv,mem⟩ := ((nb.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi t∈𝓝[>] t)).exists
  exact (not_lt_of_ge (g.2 (fun j => (hv j).le))) mem

private theorem norm_next (c : ℂ) (j : ℕ) : ‖crit c j‖^2≤‖crit c (j+1)‖+‖c‖ := by
  have h := norm_sub_le (crit c (j+1)) c
  rw [step,add_sub_cancel_right,norm_pow] at h
  simpa only [step] using h

private theorem monotone_after_escape {c : ℂ} {k : ℕ} (large : 2≤‖crit c k‖)
    (above : ‖c‖≤‖crit c k‖) (n : ℕ) (hk : k≤n) : ‖crit c k‖ ≤ ‖crit c n‖ := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    have h := norm_next c i
    nlinarith [mul_nonneg (show 0≤‖crit c i‖-2 by linarith) (norm_nonneg (crit c i))]

private theorem mem_slice_iff (a u : ℂ) (t : ℝ) (n : ℕ) :
    t∈slice a u n ↔ ‖crit (a+(t:ℂ)*u) (n+1)‖≤2 := by
  let c := a+(t:ℂ)*u
  constructor
  · exact fun h => h ⟨n+1,by omega⟩
  · intro terminal
    change ‖crit c (n+1)‖≤2 at terminal
    have one : crit c 1=c := by simp [crit]
    have small : ‖c‖≤2 := by
      by_contra! big
      have h := monotone_after_escape (c := c) (k := 1) (by rw [one];exact big.le)
        (by rw [one]) (n+1) (by omega)
      rw [one] at h
      linarith
    intro j
    change ‖crit c j.val‖≤2
    by_contra! big
    have h := monotone_after_escape big.le (small.trans big.le) (n+1) (by have := j.isLt;omega)
    linarith

/-- Each finite upper endpoint is the largest real root of the terminal escape-circle
equation. Earlier iterates need no separate tests. -/
theorem greatest_root {a u : ℂ} (ha : a∈mandelbrot) (nu : u≠0) (n : ℕ) :
    IsGreatest {t : ℝ | ‖crit (a+(t:ℂ)*u) (n+1)‖=2} (sSup (slice a u n)) := by
  let t := sSup (slice a u n)
  let c := a+(t:ℂ)*u
  have g := slice_max ha nu n
  obtain ⟨j,_,hit⟩ := hits_circle ha nu n
  change ‖crit c j.val‖=2 at hit
  have bound := g.1 (⟨1,by omega⟩ : Fin (n+2))
  have nc : ‖c‖≤2 := by simpa [crit,c,t] using bound
  have lb := monotone_after_escape hit.ge (nc.trans hit.ge) (n+1) (by have := j.isLt;omega)
  refine ⟨le_antisymm ((mem_slice_iff _ _ _ _).mp g.1) (hit ▸ lb),?_⟩
  intro x hx
  exact g.2 ((mem_slice_iff _ _ _ _).mpr (le_of_eq hx))

/-- The finite escape tests give decreasing outer approximations to the ray endpoint. -/
theorem outer_limit {a u : ℂ} (ha : a∈mandelbrot) (nu : u≠0) :
    Antitone (fun n => sSup (slice a u n)) ∧
    Tendsto (fun n => sSup (slice a u n)) atTop (𝓝 (sSup {t : ℝ | a+(t:ℂ)*u∈mandelbrot})) := by
  let b := fun n => sSup (slice a u n)
  have nested {n m : ℕ} (le : n ≤ m) : slice a u m ⊆ slice a u n := by
    intro t ht j
    exact ht ⟨j.val,by have := j.isLt;omega⟩
  have anti : Antitone b := fun n m le => (slice_max ha nu n).2 (nested le (slice_max ha nu m).1)
  have lower : BddBelow (Set.range b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (slice_max ha nu n).2 (in_slice (by simpa using ha) n)
  have lim := tendsto_atTop_ciInf anti lower
  have m : a+((⨅ n,b n : ℝ):ℂ)*u∈mandelbrot := by
    apply (disk_criterion _).mpr
    intro j
    have h := (slice_closed a u j).mem_of_tendsto lim (by
      filter_upwards [eventually_ge_atTop j] with n hn
      exact nested hn (slice_max ha nu n).1)
    exact h ⟨j,by omega⟩
  have greatest : IsGreatest {t : ℝ | a+(t:ℂ)*u∈mandelbrot} (⨅ n,b n) :=
    ⟨m,fun t ht => le_ciInf (fun n => (slice_max ha nu n).2 (in_slice ht n))⟩
  exact ⟨anti,by rwa [greatest.csSup_eq]⟩

private theorem tip_mem : (-2:ℂ)∈mandelbrot := by
  apply (disk_criterion _).mpr
  have h (n : ℕ) : crit (-2) n∈({0,-2,2} : Finset ℂ) := by
    classical
    induction n with
    | zero => simp [crit]
    | succ n ih =>
      simp only [Finset.mem_insert,Finset.mem_singleton] at ih ⊢
      rw [step]
      rcases ih with e|e|e <;> rw [e] <;> norm_num
  intro n
  have hn := h n
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with e|e|e <;> rw [e] <;> norm_num

private theorem disk_tip {c : ℂ} (norm : ‖c‖=2) (next : ‖c^2+c‖≤2) : c=-2 := by
  rw [show c^2+c=c*(c+1) by ring,norm_mul,norm] at next
  have small : ‖c+1‖ ≤ 1 := by linarith
  have norm2 := Complex.sq_norm c
  have norm1 := Complex.sq_norm (c+1)
  rw [norm,Complex.normSq_apply] at norm2
  simp only [Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at norm1
  have bound := Complex.abs_re_le_norm c
  rw [norm,abs_le] at bound
  have re : c.re = -2 := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1+‖c+1‖ by positivity)]
  have im : c.im=0 := by rw [re] at norm2;nlinarith [sq_nonneg c.im]
  exact Complex.ext (by simpa using re) (by simpa using im)

/-- If two successive finite outer endpoints agree, they already equal the true
endpoint, and the corresponding parameter is the left tip. -/
theorem stalled {a u : ℂ} (ha : a∈mandelbrot) (nu : u≠0) (n : ℕ)
    (same : sSup (slice a u (n+1))=sSup (slice a u n)) :
    a+((sSup (slice a u n):ℝ):ℂ)*u=-2 ∧
    sSup {t : ℝ | a+(t:ℂ)*u∈mandelbrot}=sSup (slice a u n) := by
  let t := sSup (slice a u n)
  let c := a+(t:ℂ)*u
  have m := (slice_max ha nu (n+1)).1
  rw [same] at m
  have old : ‖crit c (n+1)‖=2 := (greatest_root ha nu n).1
  have two : ‖crit c 2‖≤2 := m ⟨2,by omega⟩
  have one : ‖c‖≤2 := by simpa [crit,c,t] using m (⟨1,by omega⟩ : Fin (n+1+2))
  have last : ‖crit c (n+1+1)‖≤2 := m ⟨n+1+1,by omega⟩
  have hit := norm_next c (n+1)
  rw [old] at hit
  have ec : c=-2 := disk_tip (by linarith) (by simpa [crit,Function.iterate_succ_apply'] using two)
  refine ⟨ec,IsGreatest.csSup_eq ⟨?_,fun x hx => (slice_max ha nu n).2 (in_slice hx n)⟩⟩
  change c∈mandelbrot
  rw [ec]
  exact tip_mem

/-- Every line through the left tip has an explicit outer endpoint in the
direction of decreasing real part, including the vertical tangent. -/
theorem line_through_tip {a u : ℂ} {b : ℝ} (nu : u≠0) (ur : u.re≤0)
    (tip : a+(b:ℂ)*u=-2) :
    IsGreatest {t : ℝ | a+(t:ℂ)*u∈mandelbrot} b := by
  refine ⟨(show a+(b:ℂ)*u∈mandelbrot by rw [tip]; exact tip_mem),?_⟩
  intro t ht
  by_contra! larger
  let v := (((t-b:ℝ):ℂ)*u)
  have id : a+(t:ℂ)*u = -2+v := by
    rw [←tip];dsimp [v];push_cast;ring
  have mem : -2+v∈mandelbrot := id ▸ ht
  have bound := (disk_criterion _).mp mem 1
  have nb : ‖-2+v‖≤2 := by simpa [crit] using bound
  have neg : v.re≤0 := by
    dsimp only [v]
    simpa using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr larger.le) ur
  have nv : v≠0 := mul_ne_zero (by exact_mod_cast (sub_ne_zero.mpr larger.ne')) nu
  have pos := Complex.normSq_pos.mpr nv
  have norm := Complex.sq_norm (-2+v)
  norm_num [Complex.normSq_apply] at pos norm
  nlinarith [mul_nonneg (sub_nonneg.mpr nb) (show 0≤2+‖-2+v‖ by positivity)]
end MandelEscape

namespace OMA.R_mo_124216_R1
open OMA.S_mo_124216
private def orbit (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (orbit c n)^2 + c

private lemma cast_orbit (c : ℝ) (n : ℕ) :
    ((orbit c n : ℝ) : ℂ) = (fun z : ℂ => z ^ 2 + (c : ℂ))^[n] 0 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp [orbit]

private lemma real_slice (c : ℝ) : (c : ℂ) ∈ mandelbrot ↔ -2 ≤ c ∧ c ≤ 1/4 := by
  constructor
  · rintro ⟨R, hR⟩
    have upper (n : ℕ) : orbit c n ≤ R := by
      have h := hR n
      rw [← cast_orbit, Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    constructor
    · by_contra! h
      let δ := c^2 + 2*c
      have hδ : 0 < δ := by dsimp [δ]; nlinarith [mul_pos_of_neg_of_neg (show c < 0 by linarith) (show c+2 < 0 by linarith)]
      have grows (n : ℕ) : -c + (n : ℝ)*δ ≤ orbit c (n+2) := by
        induction n with
        | zero => simp [orbit]; linarith
        | succ n ih =>
          set x := orbit c (n+2)
          have hx : -c ≤ x := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le; linarith
          have hh := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x-c-1 by linarith)
          change -c + ((n+1 : ℕ) : ℝ)*δ ≤ x^2+c
          push_cast; dsimp [δ] at *; nlinarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((R+c)/δ)
      have hn' := (div_lt_iff₀ hδ).mp hn
      linarith [grows n, upper (n+2)]
    · by_contra! h
      have grows (n : ℕ) : (n : ℝ)*(c-1/4) ≤ orbit c n := by
        induction n with
        | zero => simp [orbit]
        | succ n ih =>
          simp only [Nat.cast_succ, orbit]
          nlinarith [sq_nonneg (orbit c n - 1/2)]
      obtain ⟨n, hn⟩ := exists_nat_gt (R/(c-1/4))
      have hn' := (div_lt_iff₀ (show 0 < c-1/4 by linarith)).mp hn
      linarith [grows n, upper n]
  · rintro ⟨hc, hc'⟩
    let b := (1 + Real.sqrt (1-4*c))/2
    have hs := Real.sq_sqrt (show 0 ≤ 1-4*c by linarith)
    have hs0 := Real.sqrt_nonneg (1-4*c)
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hb2 : b ≤ 2 := by dsimp [b]; nlinarith
    have hfix : b^2+c=b := by dsimp [b]; nlinarith
    have hl : -b ≤ c := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb2)]
    refine ⟨b, fun n => ?_⟩
    rw [← cast_orbit, Complex.norm_real, Real.norm_eq_abs, abs_le]
    induction n with
    | zero => simpa [orbit] using And.intro (neg_nonpos.mpr hb) hb
    | succ n ih =>
      simp only [orbit]
      constructor
      · nlinarith [sq_nonneg (orbit c n)]
      · nlinarith [mul_nonneg (show 0 ≤ b-orbit c n by linarith [ih.2])
                       (show 0 ≤ b+orbit c n by linarith [ih.1])]

open ComplexConjugate
open scoped Pointwise

private noncomputable def endpoint (a u : ℂ) : ℝ :=
  sSup {t : ℝ | a + (t : ℂ)*u ∈ mandelbrot}

private lemma real_endpoint (a u : ℝ) (hu : u ≠ 0) :
    endpoint (a : ℂ) (u : ℂ) = ((if 0 < u then 1/4 else -2) - a)/u := by
  let S := {t : ℝ | (a : ℂ) + (t : ℂ)*(u : ℂ) ∈ mandelbrot}
  have mem (t : ℝ) : t ∈ S ↔ -2 ≤ a+t*u ∧ a+t*u ≤ 1/4 := by
    simpa [S] using real_slice (a+t*u)
  change sSup S = _
  split_ifs with pos
  · apply IsGreatest.csSup_eq
    refine ⟨(mem _).mpr ?_, fun t ht => (le_div_iff₀ pos).mpr ?_⟩
    · field_simp; constructor <;> norm_num
    · linarith [(mem t).mp ht |>.2]
  · have neg : u < 0 := lt_of_le_of_ne (le_of_not_gt pos) hu
    apply IsGreatest.csSup_eq
    refine ⟨(mem _).mpr ?_, fun t ht => (le_div_iff_of_neg neg).mpr ?_⟩
    · field_simp; constructor <;> norm_num
    · linarith [(mem t).mp ht |>.1]

private lemma alg_rat_real (q : ℚ) : IsAlgebraic ℚ (q : ℝ) :=
  isAlgebraic_algebraMap (x := q)

private lemma alg_conj {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (conj z) :=
  h.algHom ((Complex.conjAe.restrictScalars ℚ).toAlgHom)

private lemma alg_cast {r : ℝ} : IsAlgebraic ℚ (r : ℂ) ↔ IsAlgebraic ℚ r :=
  isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective

private lemma alg_div {F : Type*} [Field F] [Algebra ℚ F] {a b : F}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a/b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ F).div_mem
    (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr hb))

private lemma alg_coords {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im := by
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    exact_mod_cast (isAlgebraic_algebraMap (A := ℂ) (x := (2 : ℚ)))
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X^2+1, ?_, by simp⟩
    intro hp
    have hh := congrArg (fun f : Polynomial ℚ => f.coeff 0) hp
    simp at hh
  constructor
  · apply alg_cast.mp; rw [Complex.re_eq_add_conj]
    exact alg_div (h.add (alg_conj h)) h2
  · apply alg_cast.mp; rw [Complex.im_eq_sub_conj]
    exact alg_div (h.sub (alg_conj h)) (h2.mul hI)

private lemma conj_mem {z : ℂ} : conj z ∈ mandelbrot ↔ z ∈ mandelbrot := by
  have commute (c : ℂ) (n : ℕ) :
      (fun z : ℂ => z^2+conj c)^[n] 0 = conj ((fun z : ℂ => z^2+c)^[n] 0) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add, map_pow]
  simp [mandelbrot, commute]

private lemma conj_endpoint (a u : ℂ) : endpoint (conj a) (conj u) = endpoint a u := by
  unfold endpoint
  congr 1
  ext t
  change (conj a + (t : ℂ) * conj u ∈ mandelbrot) ↔ _
  simpa using (conj_mem (z := a+(t : ℂ)*u))

private lemma scale_endpoint (a u : ℂ) {r : ℝ} (hr : 0 < r) :
    endpoint a u = r⁻¹ * endpoint a (u / (r : ℂ)) := by
  let S := {t : ℝ | a+(t : ℂ)*(u/(r : ℂ)) ∈ mandelbrot}
  have eqn : {t : ℝ | a+(t : ℂ)*u ∈ mandelbrot} = r⁻¹ • S := by
    ext t
    constructor
    · intro ht
      refine ⟨t*r, ?_, ?_⟩
      · change a+((t*r : ℝ) : ℂ)*(u/(r : ℂ)) ∈ mandelbrot
        change a+(t : ℂ)*u ∈ mandelbrot at ht
        have eqv : ((t*r : ℝ) : ℂ)*(u/(r : ℂ)) = (t : ℂ)*u := by
          push_cast; field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']
        rwa [eqv]
      · change r⁻¹ * (t*r) = t
        field_simp
    · rintro ⟨q,hq,rfl⟩
      change a+((r⁻¹*q : ℝ) : ℂ)*u ∈ mandelbrot
      change a+(q : ℂ)*(u/(r : ℂ)) ∈ mandelbrot at hq
      convert hq using 1 <;> push_cast <;> ring
  exact (congrArg sSup eqn).trans (Real.sSup_smul_of_nonneg (inv_nonneg.mpr hr.le) S)

private theorem reduce_ray {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) (solve : let param (t : ℝ) := a+(t:ℂ)*u
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun n : ℕ =>
    if n=0 then (1:ℂ) else ((‖(fun z : ℂ => z^2+c)^[n] 0‖^2 : ℝ):ℂ)) →
  (∀ n : ℕ, 0<n → ∀ z : ℂ, (fun x : ℂ => x^2+c)^[n] z=z →
    Transcendental ℚ (∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z))) →
  IsAlgebraic ℚ t) : IsAlgebraic ℚ (endpoint a u) := by
  classical
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
  have eqB (n : ℕ) : B n=sSup (MandelEscape.slice a u n) :=
    (MandelEscape.greatest_root hm nu n).csSup_eq
  have eb : B=(fun n => sSup (MandelEscape.slice a u n)) := funext eqB
  obtain ⟨decrease,lim⟩ := MandelEscape.outer_limit hm nu
  rw [←eb] at decrease lim
  have low : BddBelow (Set.range B) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [eqB]
    exact (MandelEscape.slice_max hm nu n).2 (MandelEscape.in_slice (by simpa using hm) n)
  have value : (⨅ n,B n)=endpoint a u := tendsto_nhds_unique (tendsto_atTop_ciInf decrease low) lim
  have allAlg (n : ℕ) : IsAlgebraic ℚ (B n) := by
    have hit := (MandelEscape.greatest_root hm nu n).1
    rw [←eqB] at hit
    exact MandelRadius.algebraic_of_radius aa au nu (by exact_mod_cast alg_rat_real 2) hit
  rw [←value]
  by_contra ht
  have indep := MandelRadius.independent_radii aa au nu (show Transcendental ℚ (⨅ n,B n) from ht)
  apply ht
  have strict : StrictAnti B := by
    apply strictAnti_nat_of_succ_lt
    intro n
    apply lt_of_le_of_ne (decrease (Nat.le_succ n))
    intro eq
    rw [eqB,eqB] at eq
    have h := (MandelEscape.stalled hm nu n eq).2
    change endpoint a u=sSup (MandelEscape.slice a u n) at h
    rw [←eqB,←value] at h
    exact ht (h.symm ▸ allAlg n)
  apply solve strict
  · intro n
    refine ⟨allAlg n,lt_of_le_of_ne (ciInf_le low n) (fun eq => ht (eq.symm ▸ allAlg n))⟩
  · convert indep using 2
    rename_i n
    cases n <;> simp only [Nat.succ_ne_zero,if_false,if_true,MandelRadius.radiusValue,MandelRadius.point] <;> rfl
  · intro n hn z hz mulAlg
    have ac := MandelMultiplier.algebraic_of_multiplier hn mulAlg hz rfl
    have eq : ((⨅ n,B n : ℝ):ℂ) = ((a+((⨅ n,B n : ℝ):ℂ)*u)-a)/u := by
      rw [add_sub_cancel_left,mul_div_cancel_right₀ _ nu]
    apply ht
    apply alg_cast.mp
    rw [eq]
    exact alg_div (ac.sub aa) au

/-- Horizontal slices strictly above the real axis, in the two unit directions. -/
def H1 : Prop := ∀ a : ℂ, IsAlgebraic ℚ a → a ∈ mandelbrot → 0 < a.im →
  ∀ u : ℂ, u = 1 ∨ u = -1 →
    let param (t : ℝ) := a+(t:ℂ)*u
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun n : ℕ =>
    if n=0 then (1:ℂ) else ((‖(fun z : ℂ => z^2+c)^[n] 0‖^2 : ℝ):ℂ)) →
  (∀ n : ℕ, 0<n → ∀ z : ℂ, (fun x : ℂ => x^2+c)^[n] z=z →
    Transcendental ℚ (∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z))) →
  IsAlgebraic ℚ t

/-- Nonhorizontal lines, oriented upwards with vertical component one. -/
def H2 : Prop := ∀ a u : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ u → a ∈ mandelbrot →
  u.im = 1 → let param (t : ℝ) := a+(t:ℂ)*u
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun n : ℕ =>
    if n=0 then (1:ℂ) else ((‖(fun z : ℂ => z^2+c)^[n] 0‖^2 : ℝ):ℂ)) →
  (∀ n : ℕ, 0<n → ∀ z : ℂ, (fun x : ℂ => x^2+c)^[n] z=z →
    Transcendental ℚ (∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z))) →
  IsAlgebraic ℚ t

theorem main : H1 → H2 → type_of% @OMA.S_mo_124216.main := by
  intro hor oblique a u ha hu haM hu0
  change IsAlgebraic ℚ (endpoint a u)
  have renorm (z w : ℂ) (r : ℝ) (hr : 0 < r) (halg : IsAlgebraic ℚ r)
      (h : IsAlgebraic ℚ (endpoint z (w/(r : ℂ)))) : IsAlgebraic ℚ (endpoint z w) := by
    rw [scale_endpoint z w hr, ← div_eq_inv_mul]
    exact alg_div h halg
  have upwards (z w : ℂ) (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w)
      (hm : z ∈ mandelbrot) (hi : 0 < w.im) : IsAlgebraic ℚ (endpoint z w) := by
    have hwi := (alg_coords hw).2
    apply renorm z w w.im hi hwi
    have un : w/(w.im:ℂ)≠0 := div_ne_zero (fun e => by simp [e] at hi) (by exact_mod_cast hi.ne')
    exact reduce_ray hz (alg_div hw (alg_cast.mpr hwi)) un hm
      (oblique z _ hz (alg_div hw (alg_cast.mpr hwi)) hm (by simp [hi.ne']))
  have horizontal (z : ℂ) (v : ℝ) (hz : IsAlgebraic ℚ z) (hv : IsAlgebraic ℚ v)
      (hm : z ∈ mandelbrot) (hi : 0 < z.im) (hne : v ≠ 0) :
      IsAlgebraic ℚ (endpoint z (v : ℂ)) := by
    rcases lt_or_gt_of_ne hne with hn|hp
    · apply renorm z v (-v) (by linarith) hv.neg
      have ee : (v:ℂ)/((-v:ℝ):ℂ) = -1 := by simp [hne]
      rw [ee]
      exact reduce_ray hz (by simpa using (alg_cast.mpr (alg_rat_real (-1)))) (by norm_num) hm (hor z hz hm hi _ (Or.inr rfl))
    · apply renorm z v v hp hv
      have ee : (v:ℂ)/(v:ℂ) = 1 := by simp [hne]
      rw [ee]
      exact reduce_ray hz (by simpa using (alg_cast.mpr (alg_rat_real 1))) one_ne_zero hm (hor z hz hm hi _ (Or.inl rfl))
  rcases lt_trichotomy u.im 0 with down|level|up
  · rw [← conj_endpoint]
    exact upwards _ _ (alg_conj ha) (alg_conj hu) (conj_mem.mpr haM) (by simpa using down)
  · have eu : (u.re : ℂ) = u := Complex.ext (by simp) (by simpa using level.symm)
    have ur : u.re ≠ 0 := fun h => hu0 (by rw [← eu,h]; simp)
    rw [← eu]
    rcases lt_trichotomy a.im 0 with below|realA|above
    · rw [← conj_endpoint, Complex.conj_ofReal]
      exact horizontal _ _ (alg_conj ha) (alg_coords hu).1 (conj_mem.mpr haM)
        (by simpa using below) ur
    · have ea : (a.re : ℂ) = a := Complex.ext (by simp) (by simpa using realA.symm)
      rw [← ea, real_endpoint _ _ ur]
      apply alg_div _ (alg_coords hu).1
      apply IsAlgebraic.sub _ (alg_coords ha).1
      split_ifs
      · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using alg_rat_real (1/4)
      · exact_mod_cast alg_rat_real (-2)
    · exact horizontal _ _ ha (alg_coords hu).1 haM above ur
  · exact upwards _ _ ha hu haM up

end OMA.R_mo_124216_R1
