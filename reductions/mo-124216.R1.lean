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

namespace MandelHeight
open Polynomial Function ComplexConjugate
open scoped Polynomial
private abbrev O := integralClosure ℤ ℂ
private noncomputable abbrev K := algebraicClosure ℚ ℂ
private noncomputable def orbit (c : ℂ) (n : ℕ) := (fun z : ℂ => z^2+c)^[n] 0
private theorem step (c : ℂ) (n : ℕ) : orbit c (n+1)=(orbit c n)^2+c :=
  iterate_succ_apply' _ _ _

/-- Clear the denominator of a monic critical-orbit polynomial at every level. -/
private noncomputable def scaled (a d : O) : ℕ → O[X]
  | 0 => X + C a
  | n+1 => (scaled a d n)^2 + (X+C a)*C (d^(2^(n+1)-1))

private theorem scaled_monic (a d : O) (n : ℕ) : (scaled a d n).IsMonicOfDegree (2^n) := by
  induction n with
  | zero => exact isMonicOfDegree_X_add_one a
  | succ n ih =>
    rw [scaled, pow_succ]
    apply (ih.pow 2).add_right
    have h := natDegree_mul_le (p := X+C a) (q := C (d^(2^(n+1)-1)))
    rw [natDegree_C, Nat.add_zero, natDegree_X_add_C] at h
    have hpos : 0 < 2^n := by positivity
    omega

private theorem scaled_eval (a d : O) (t c : ℂ) (rel : t+a.val=d.val*c) (n : ℕ) :
    aeval t (scaled a d n) = d.val^(2^n)*orbit c (n+1) := by
  induction n with
  | zero =>
    simp only [scaled,map_add,aeval_X,aeval_C,pow_zero,pow_one]
    change t+a.val=d.val*orbit c 1
    simpa [orbit] using rel
  | succ n ih =>
    rw [scaled,map_add,map_pow,ih,map_mul,map_add,aeval_X,aeval_C,aeval_C]
    change _ + (t+a.val)*(d.val^(2^(n+1)-1)) = _
    rw [rel,step c (n+1), mul_pow]
    have exp : 0<2^(n+1) := by positivity
    have hd : d.val*d.val^(2^(n+1)-1)=d.val^(2^(n+1)) := by
      rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    rw [show d.val*c*d.val^(2^(n+1)-1)=c*(d.val*d.val^(2^(n+1)-1)) by ring,hd,
      ←pow_mul,←pow_succ]
    ring

private theorem orbit_conj (c : ℂ) (n : ℕ) : orbit (conj c) n=conj (orbit c n) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [step,step,ih,map_add,map_pow]

private theorem integral_product {t c c' : ℂ} (a d b e : O)
    (h : t+a.val=d.val*c) (h' : t+b.val=e.val*c') (n : ℕ)
    (root : orbit c (n+1)*orbit c' (n+1)=4) : IsIntegral ℤ t := by
  let f : O[X] := scaled a d n * scaled b e n + C (-4*(d*e)^(2^n))
  have fm : f.Monic := by
    apply IsMonicOfDegree.monic (n:=2^n+2^n)
    apply ((scaled_monic a d n).mul (scaled_monic b e n)).add_right
    rw [natDegree_C]
    positivity
  apply isIntegral_trans (A:=O) t
  refine ⟨f,fm,?_⟩
  change aeval t f=0
  simp only [f,map_add,map_mul,aeval_C,scaled_eval a d t c h,scaled_eval b e t c' h']
  change _ + (-4*(d.val*e.val)^(2^n)) = _
  rw [mul_pow]
  linear_combination d.val^(2^n)*e.val^(2^n)*root

/-- All real escape-circle parameters on one algebraic line have a common
algebraic-integer denominator, independent of the number of iterations. -/
theorem uniform_denominator {a u : ℂ} (ha : IsAlgebraic ℚ a) (hu : IsAlgebraic ℚ u) (nu : u≠0) :
    ∃ m : ℤ, m≠0 ∧ ∀ (n : ℕ) (t : ℝ), ‖orbit (a+(t:ℂ)*u) (n+1)‖=2 →
      IsIntegral ℤ ((m:ℂ)*(t:ℂ)) := by
  classical
  let α : K := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let β : K := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  letI : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨m,nm,hm⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({α/β,β⁻¹} : Finset K)
  have hA := (hm (α/β) (by simp)).map (IsScalarTower.toAlgHom ℤ K ℂ)
  have hD := (hm β⁻¹ (by simp)).map (IsScalarTower.toAlgHom ℤ K ℂ)
  simp only [map_zsmul, map_div₀, map_inv₀, zsmul_eq_mul] at hA hD
  change IsIntegral ℤ ((m:ℂ)*(a/u)) at hA
  change IsIntegral ℤ ((m:ℂ)*u⁻¹) at hD
  let A : O := ⟨_,hA⟩
  let D : O := ⟨_,hD⟩
  let star (x : O) : O := ⟨conj x.val, x.2.map (Complex.conjAe.restrictScalars ℤ).toAlgHom⟩
  refine ⟨m,nm,?_⟩
  intro n t hit
  let c := a+(t:ℂ)*u
  have rel : (m:ℂ)*(t:ℂ)+A.val=D.val*c := by
    change (m:ℂ)*(t:ℂ)+(m:ℂ)*(a/u)=(m:ℂ)*u⁻¹*(a+(t:ℂ)*u)
    field_simp; ring
  apply integral_product (c:=c) (c':=conj c) A D (star A) (star D) rel _ n
  · rw [orbit_conj,Complex.mul_conj,←Complex.sq_norm]
    norm_cast
    change ‖orbit (a+(t:ℂ)*u) (n+1)‖^2=4
    rw [hit];norm_num
  · simpa [star] using congrArg conj rel

end MandelHeight

namespace MandelHouse
open Polynomial ComplexConjugate Function
open scoped Polynomial
private noncomputable abbrev K := algebraicClosure ℚ ℂ
private def point {R : Type*} [CommRing R] (c : R) : ℕ → R
  | 0 => 0
  | n+1 => (point c n)^2+c
private theorem point_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (n : ℕ) :
    φ (point c n)=point (φ c) n := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => simp only [point,map_add,map_pow,ih]
private theorem point_iter (c : ℂ) (n : ℕ) : point c n=(fun z : ℂ => z^2+c)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',point,ih]
private theorem big {c : ℂ} (hc : 2<‖c‖) (n : ℕ) : ‖c‖≤‖point c (n+1)‖ := by
  induction n with
  | zero => simp [point]
  | succ n ih =>
    have v := norm_sub_le (point c (n+2)) c
    rw [point,add_sub_cancel_right,norm_pow] at v
    rw [←show point c (n+2)=(point c (n+1))^2+c from rfl] at v
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) (show 0≤‖point c (n+1)‖+‖c‖ by positivity),
      mul_pos (norm_pos_iff.mpr (show c≠0 by rintro rfl;norm_num at hc)) (sub_pos.mpr hc)]

private noncomputable def starK (x : K) : K :=
  ⟨conj x.val,mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp x.2).algHom
    ((Complex.conjAe.restrictScalars ℚ).toAlgHom))⟩

private theorem bounded (x : K) : ∃ R : ℝ, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖≤R := by
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  obtain ⟨R,hR⟩ := (((minpoly ℚ x).rootSet_finite ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨R,fun σ => hR ⟨σ x,?_,rfl⟩⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral),?_⟩
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

/-- A common disk contains every image, under every rational embedding, of
any real root of a finite escape-circle equation on a fixed algebraic line. -/
theorem uniform_house (a u : K) (nu : u≠0) :
    ∃ R : ℝ, ∀ (t : K) (n : ℕ), conj t.val=t.val →
    ‖(fun z : ℂ => z^2+(a.val+t.val*u.val))^[n+1] 0‖=2 →
    ∀ σ : K →ₐ[ℚ] ℂ, ‖σ t‖≤R := by
  obtain ⟨B,hB⟩ := bounded u⁻¹
  obtain ⟨A,hA⟩ := bounded (a/u)
  obtain ⟨D,hD⟩ := bounded (starK u)⁻¹
  obtain ⟨C,hC⟩ := bounded ((starK a)/(starK u))
  refine ⟨max (2*B+A) (2*D+C),?_⟩
  intro t n ht hit σ
  let c := a+t*u
  let d := starK a+t*starK u
  have dc : d.val=conj c.val := by simp [d,c,starK,ht]
  have eq : point c (n+1) * point d (n+1)=4 := by
    apply Subtype.ext
    change (algebraMap K ℂ) (point c (n+1)) * (algebraMap K ℂ) (point d (n+1))=4
    rw [point_map,point_map]
    change point c.val (n+1)*point d.val (n+1)=4
    rw [dc,←point_map (starRingEnd ℂ),Complex.mul_conj,←Complex.sq_norm,point_iter]
    change ((‖(fun z : ℂ => z^2+(a.val+t.val*u.val))^[n+1] 0‖^2:ℝ):ℂ)=4
    rw [hit];norm_num
  have q := congrArg (fun x : K => σ x) eq
  simp only [map_mul,map_ofNat] at q
  change σ.toRingHom (point c (n+1))*σ.toRingHom (point d (n+1))=4 at q
  rw [point_map σ.toRingHom,point_map σ.toRingHom] at q
  have bound (x y : K) (ny : y≠0) (h : ‖σ (x+t*y)‖≤2) :
      ‖σ t‖≤2*‖σ y⁻¹‖+‖σ (x/y)‖ := by
    have e : t=(x+t*y)*y⁻¹-x/y := by field_simp;ring
    conv_lhs => rw [e,map_sub,map_mul]
    exact (norm_sub_le ..).trans (by rw [norm_mul]; gcongr)
  have ny : starK u≠0 := by
    intro h
    have eq := congrArg Subtype.val h
    change conj u.val=0 at eq
    exact nu (Subtype.ext ((map_eq_zero _).mp eq))
  by_cases h : ‖σ c‖≤2
  · exact le_max_of_le_left ((bound a u nu h).trans (by linarith [hA σ,hB σ]))
  apply le_max_of_le_right
  have h' : ‖σ d‖≤2 := by
    by_contra! hd
    have v := congrArg norm q
    rw [norm_mul] at v
    norm_num only [Complex.norm_ofNat] at v
    have x := big (lt_of_not_ge h) n
    have y := big hd n
    have hc : 2<‖σ c‖ := lt_of_not_ge h
    change ‖point (σ c) (n+1)‖ * ‖point (σ d) (n+1)‖ = 4 at v
    nlinarith [mul_pos (show 0<‖point (σ c) (n+1)‖-2 by linarith)
      (show 0<‖point (σ d) (n+1)‖+2 by positivity)]
  exact (bound _ _ ny h').trans (by linarith [hC σ,hD σ])

end MandelHouse

namespace MandelDegree
open Polynomial Filter Set
open scoped Polynomial IntermediateField NNReal
private noncomputable abbrev K := algebraicClosure ℚ ℂ

private theorem polynomial_cover (D : ℕ) (R : ℝ) :
    {x : K | IsIntegral ℤ x ∧ (minpoly ℤ x).natDegree ≤ D ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R} ⊆
    ⋃ p ∈ {p : ℤ[X] | p.natDegree ≤ D ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (max 1 R)^D},
      p.rootSet K := by
  classical
  let B : ℝ≥0 := ⟨max 1 R,le_trans zero_le_one (le_max_left ..)⟩
  rintro x ⟨hx,deg,h⟩
  let p := minpoly ℤ x
  refine Set.mem_iUnion₂.mpr ⟨p,⟨deg,?_⟩,mem_rootSet.mpr ⟨minpoly.ne_zero hx,minpoly.aeval ..⟩⟩
  let q := p.map (Int.castRingHom ℂ)
  have mono : q.Monic := (minpoly.monic hx).map _
  have roots (z : ℂ) (hz : z∈q.roots) : ‖z‖ ≤ R := by
    have h0 := (Polynomial.mem_roots mono.ne_zero).mp hz
    have hv : aeval z (minpoly ℚ x) = 0 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,aeval_map_algebraMap]
      simpa [q,p,Polynomial.IsRoot,eval_map,aeval_def] using h0
    obtain ⟨σ,eq⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun v : K => ⟨((algebraicClosure.isAlgebraic ℚ ℂ).isAlgebraic v).isIntegral,IsAlgClosed.splits _⟩) hv
    exact eq ▸ h σ
  change q.mahlerMeasure ≤ ((B^D:ℝ≥0):ℝ)
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,mono.leadingCoeff,norm_one,one_mul,NNReal.coe_pow]
  have prodBound (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖≤R) :
      (s.map (fun z => max 1 ‖z‖)).prod ≤ (B:ℝ)^s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
      apply mul_le_mul (max_le_max_left 1 (h a (by simp))) (ih (fun z hz => h z (by simp [hz])))
      · exact Multiset.prod_nonneg (fun v hv => by obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hv; positivity)
      · exact B.2
  apply (prodBound q.roots roots).trans
  apply pow_le_pow_right₀ (le_max_left ..)
  exact q.card_roots'.trans ((p.natDegree_map_le).trans deg)

private theorem finite_degree (D : ℕ) (R : ℝ) :
    Set.Finite {x : K | IsIntegral ℤ x ∧ (minpoly ℤ x).natDegree ≤ D ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R} := by
  classical
  let B : ℝ≥0 := ⟨max 1 R,le_trans zero_le_one (le_max_left ..)⟩
  let S := {p : ℤ[X] | p.natDegree ≤ D ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B^D}
  have fs : S.Finite := finite_mahlerMeasure_le D (B^D)
  exact (fs.biUnion (fun p _ => p.rootSet_finite K)).subset (polynomial_cover D R)

theorem tendsto_degrees (f : ℕ → K) (inj : Function.Injective f)
    (hi : ∀ n, IsIntegral ℤ (f n)) {R : ℝ} (hR : ∀ n (σ : K →ₐ[ℚ] ℂ), ‖σ (f n)‖ ≤ R) :
    Tendsto (fun n => (minpoly ℤ (f n)).natDegree) atTop atTop := by
  apply tendsto_atTop.2
  intro D
  obtain ⟨m,hm⟩ := ((finite_degree D R).preimage inj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop m] with n hn
  by_contra! small
  exact hn.not_ge (hm (show n∈f ⁻¹' {x : K | IsIntegral ℤ x ∧ (minpoly ℤ x).natDegree≤D ∧
    ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖≤R} from ⟨hi n,small.le,hR n⟩))

end MandelDegree

namespace MandelArithmetic
open Polynomial Filter IntermediateField
open scoped Polynomial IntermediateField
private noncomputable abbrev K := algebraicClosure ℚ ℂ

private theorem scale_degree {m : ℤ} (hm : m≠0) (t : K) (hi : IsIntegral ℤ ((m:K)*t)) :
    (minpoly ℤ ((m:K)*t)).natDegree=(minpoly ℚ t).natDegree := by
  let y := (m:K)*t
  have ha (x : K) := ((algebraicClosure.isAlgebraic ℚ ℂ).isAlgebraic x).isIntegral
  have ys : ℚ⟮y⟯=ℚ⟮t⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · exact (ℚ⟮t⟯).mul_mem ((ℚ⟮t⟯).intCast_mem m) (mem_adjoin_simple_self ℚ t)
    · have mn : (m:K)≠0 := by exact_mod_cast hm
      have eq : t=y/(m:K) := by dsimp [y];field_simp
      rw [eq]
      exact (ℚ⟮y⟯).div_mem (mem_adjoin_simple_self ℚ y) ((ℚ⟮y⟯).intCast_mem m)
  have p := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  rw [←(minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ),←p]
  change (minpoly ℚ y).natDegree=_
  calc
    _ = Module.finrank ℚ ℚ⟮y⟯ := (IntermediateField.adjoin.finrank (ha y)).symm
    _ = Module.finrank ℚ ℚ⟮t⟯ := congrArg (fun T : IntermediateField ℚ K => Module.finrank ℚ T) ys
    _ = _ := IntermediateField.adjoin.finrank (ha t)

/-- A fixed integer makes all finite escape-circle parameters integral.
For an injective sequence of such parameters their degrees tend to infinity. -/
theorem radii_arithmetic {a u : ℂ} (ha : IsAlgebraic ℚ a) (hu : IsAlgebraic ℚ u) (nu : u≠0)
    (b : ℕ → ℝ) (hb : ∀ n : ℕ, IsAlgebraic ℚ (b n))
    (hit : ∀ n : ℕ, ‖(fun z : ℂ => z^2+(a+(b n:ℂ)*u))^[n+1] 0‖=2)
    (inj : Function.Injective b) :
    (∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℕ, IsIntegral ℤ ((m:ℂ)*(b n:ℂ))) ∧
    Tendsto (fun n => (minpoly ℚ (b n)).natDegree) atTop atTop := by
  classical
  obtain ⟨m,nm,int⟩ := MandelHeight.uniform_denominator ha hu nu
  have hi (n : ℕ) := int n (b n) (hit n)
  refine ⟨⟨m,nm,hi⟩,?_⟩
  let A : K := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let U : K := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  let T (n : ℕ) : K := ⟨(b n:ℂ),mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr (hb n))⟩
  let F (n : ℕ) := (m:K)*T n
  have hf (n : ℕ) : IsIntegral ℤ (F n) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) Subtype.val_injective).mp (hi n)
  obtain ⟨R,hr⟩ := MandelHouse.uniform_house A U (fun h => nu (congrArg Subtype.val h))
  have bound (n : ℕ) (σ : K →ₐ[ℚ] ℂ) : ‖σ (F n)‖≤‖(m:ℂ)‖*R := by
    have h := hr (T n) n (by simp [T]) (hit n) σ
    simp only [F,map_mul,map_intCast,norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have one : Function.Injective F := by
    intro i j he
    have eq := mul_left_cancel₀ (by exact_mod_cast nm : (m:K)≠0) he
    apply inj
    exact Complex.ofReal_injective (congrArg Subtype.val eq)
  have d (n : ℕ) : (minpoly ℤ (F n)).natDegree=(minpoly ℚ (b n)).natDegree := by
    rw [scale_degree nm (T n) (hf n)]
    have h₁ := minpoly.algHom_eq (A:=ℚ) (algebraicClosure ℚ ℂ).val Subtype.val_injective (T n)
    have h₂ := minpoly.algebraMap_eq (A:=ℚ) (algebraMap ℝ ℂ).injective (b n)
    exact congrArg Polynomial.natDegree (h₁.symm.trans h₂)
  simpa only [←d] using MandelDegree.tendsto_degrees F one hf bound

end MandelArithmetic

namespace MandelTip
open Function Set Filter OMA.S_mo_124216
open scoped Topology

private noncomputable def orbit (a u : ℂ) (t : ℝ) (n : ℕ) :=
  (fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n] 0

private theorem step (a u : ℂ) (t : ℝ) (n : ℕ) :
    orbit a u t (n+1) = (orbit a u t n)^2+(a+(t:ℂ)*u) := iterate_succ_apply' _ _ _

private theorem linear (a u : ℂ) (b : ℝ) :
    HasDerivAt (fun t : ℝ => a+(t:ℂ)*u) u b := by
  simpa using (((hasDerivAt_id b).ofReal_comp.mul_const u).const_add a)

private theorem tip_deriv (a u : ℂ) (b : ℝ) (hit : a+(b:ℂ)*u=-2) (n : ℕ) :
    orbit a u b (n+2) = 2 ∧ ∃ d : ℝ, d ≤ -1 ∧
      HasDerivAt (fun t : ℝ => orbit a u t (n+2)) ((d:ℂ)*u) b := by
  induction n with
  | zero =>
    have one (t : ℝ) : orbit a u t 1 = a+(t:ℂ)*u := by simp [orbit]
    constructor
    · rw [Nat.zero_add,show 2=1+1 by rfl,step,one,hit];norm_num
    · refine ⟨-3,by norm_num,?_⟩
      have h := ((linear a u b).pow 2).add (linear a u b)
      simp only [hit] at h
      convert h using 1 <;> try rfl
      · funext t; change orbit a u t 2 = (a+(t:ℂ)*u)^2+(a+(t:ℂ)*u);rw [show 2=1+1 by rfl,step,one]
      · push_cast;ring
  | succ n ih =>
    obtain ⟨hv,d,hd,h⟩ := ih
    constructor
    · rw [show n+1+2=n+2+1 by omega,step,hv,hit];norm_num
    · refine ⟨4*d+1,by linarith,?_⟩
      have h' := (h.pow 2).add (linear a u b)
      simp only [hv] at h'
      convert h' using 1 <;> try rfl
      · funext t; rw [show n+1+2=n+2+1 by omega,step];rfl
      · push_cast;ring

private theorem negative_radius_deriv (a u : ℂ) (b : ℝ) (hit : a+(b:ℂ)*u=-2)
    (pos : 0 < u.re) (n : ℕ) : ∃ v : ℝ, v<0 ∧
    HasDerivAt (fun t : ℝ => Complex.normSq (orbit a u t (n+1))) v b := by
  have normDer {f : ℝ → ℂ} {w : ℂ} (h : HasDerivAt f w b) :
      HasDerivAt (fun t => Complex.normSq (f t))
        (2*(f b).re*w.re+2*(f b).im*w.im) b := by
    have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt b h
    have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt b h
    convert (r.pow 2).add (i.pow 2) using 1 <;> try rfl
    · funext t; change Complex.normSq (f t) = (f t).re^2 + (f t).im^2; simp [Complex.normSq_apply,pow_two]
    · simp [Function.comp_def]
  cases n with
  | zero =>
    have h := normDer (linear a u b)
    rw [hit] at h
    refine ⟨2*(-2:ℂ).re*u.re+2*(-2:ℂ).im*u.im,?_,?_⟩
    · exact (show 2*(-2:ℂ).re*u.re+2*(-2:ℂ).im*u.im<0 by norm_num;linarith)
    · simpa [orbit] using h
  | succ n =>
    obtain ⟨hv,d,hd,h⟩ := tip_deriv a u b hit n
    have h' := normDer h
    rw [hv] at h'
    exact ⟨_,by simp; nlinarith [mul_neg_of_neg_of_pos (show d < 0 by linarith) pos],h'⟩

/-- In every direction with positive real part, the finite escape sets have
points strictly beyond the left tip at every depth. -/
theorem beyond_tip {a u : ℂ} {b : ℝ} (hit : a+(b:ℂ)*u=-2) (pos : 0 < u.re) (n : ℕ) :
    ∃ t : ℝ, b<t ∧ ‖orbit a u t (n+1)‖<2 := by
  obtain ⟨v,hv,h⟩ := negative_radius_deriv a u b hit pos n
  have right := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  have ev := right.eventually_lt_const hv
  obtain ⟨t,ht,lt⟩ := (ev.and (self_mem_nhdsWithin : Ioi b ∈ 𝓝[>] b)).exists
  have dec : Complex.normSq (orbit a u t (n+1)) < Complex.normSq (orbit a u b (n+1)) := by
    rw [slope_def_field] at ht
    exact sub_neg.mp ((div_neg_iff.mp ht).resolve_left (fun h => (sub_pos.mpr lt).not_gt h.2) |>.1)
  have atTip : Complex.normSq (orbit a u b (n+1))=4 := by
    cases n with
    | zero => norm_num [orbit,hit,Complex.normSq_apply]
    | succ n => rw [(tip_deriv a u b hit n).1];norm_num [Complex.normSq_apply]
  refine ⟨t,lt,?_⟩
  rw [atTip,←Complex.sq_norm] at dec
  nlinarith [norm_nonneg (orbit a u t (n+1))]

private theorem exterior {a u : ℂ} {b t : ℝ} (nu : u≠0) (hit : a+(b:ℂ)*u=-2)
    (left : u.re ≤ 0) (ht : b<t) : 2<‖a+(t:ℂ)*u‖ := by
  let v := (((t-b:ℝ):ℂ)*u)
  have id : a+(t:ℂ)*u = -2+v := by rw [←hit];dsimp [v];push_cast;ring
  have neg : v.re ≤ 0 := by
    simpa [v] using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) left
  have nv : v≠0 := mul_ne_zero (by exact_mod_cast (sub_ne_zero.mpr ht.ne')) nu
  have pos := Complex.normSq_pos.mpr nv
  have norm := Complex.sq_norm (-2+v)
  norm_num [Complex.normSq_apply] at pos norm
  rw [id]
  by_contra! small
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2+‖-2+v‖ by positivity)]

end MandelTip

namespace MandelPrime
open Polynomial
open scoped Polynomial

private noncomputable def P (n : ℕ) : ℤ[X] := (fun z : ℤ[X] => z^2+X)^[n] 0
private theorem step (n : ℕ) : P (n+1)=(P n)^2+X := Function.iterate_succ_apply' _ _ _
private noncomputable def Q : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => (P n + C ((P n).eval (-2)))*Q n+1

private theorem factor (n : ℕ) : P n-C ((P n).eval (-2))=(X+2)*Q n := by
  induction n with
  | zero => simp [P,Q]
  | succ n h =>
    rw [step,Q]
    simp only [eval_add,eval_pow,eval_X,map_add,map_pow,map_neg,map_ofNat]
    linear_combination (P n+C ((P n).eval (-2)))*h

private theorem tip (n : ℕ) : (P (n+2)).eval (-2)=2 := by
  induction n with
  | zero => norm_num [P,Function.iterate_succ_apply']
  | succ n ih => rw [show n+1+2=n+2+1 by omega,step];simp [ih]

private abbrev F := ZMod 2
private noncomputable abbrev red := Int.castRingHom F
private noncomputable abbrev p (n : ℕ) : F[X] := (P n).map red
private noncomputable abbrev q (n : ℕ) : F[X] := (Q n).map red
theorem p_zero : p 0=0 := by simp [p,P]
theorem pstep (n : ℕ) : p (n+1)=(p n)^2+X := by simp [p,step]

private theorem zero_val (n : ℕ) : (p n).eval 0=0 := by
  induction n with
  | zero => simp [p,P]
  | succ n ih => rw [pstep];simp [ih]

private theorem red_tip (n : ℕ) : red ((P n).eval (-2))=0 := by
  cases n with
  | zero => simp [P]
  | succ n =>
    cases n with
    | zero => norm_num [P,red];exact CharP.cast_eq_zero _ 2
    | succ n => rw [tip];exact CharP.cast_eq_zero _ 2

private theorem red_factor (n : ℕ) : p n=X*q n := by
  have h := congrArg (Polynomial.map red) (factor n)
  simp only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_ofNat,red_tip,C_0,sub_zero] at h
  have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
  simpa only [two,add_zero] using h

private theorem q_at_zero (n : ℕ) : (q (n+1)).eval 0=1 := by
  change ((Q (n+1)).map red).eval 0=1
  rw [Q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,red_tip]
  simp only [C_0,add_zero,Polynomial.map_one,eval_add,eval_mul,eval_one]
  change (p n).eval 0 * _+1=1
  rw [zero_val,zero_mul,zero_add]

private theorem one_val (n : ℕ) : (p n).eval 1=(n:F) := by
  induction n with
  | zero => simp [p,P]
  | succ n ih =>
    rw [pstep];simp only [eval_add,eval_pow,eval_X,Nat.cast_succ,ih]
    have h (a : F) : a^2=a := ZMod.pow_card a
    rw [h]

private theorem frob (n : ℕ) : (p n)^2-p n=X^(2^n)-X := by
  induction n with
  | zero => simp [p,P]
  | succ n ih =>
    have h := congrArg (frobenius F[X] 2) ih
    simp only [map_sub,frobenius_def] at h
    rw [pstep,pow_succ 2 n,pow_mul]
    have two : (2:F[X])=0 := by exact CharP.cast_eq_zero _ 2
    linear_combination h + (p n)^2*X*two

private theorem degree_factor {m : ℕ} (prime : m.Prime) (odd : Odd m) {f : F[X]}
    (irr : Irreducible f) (dvd : f ∣ q m) : f.natDegree=m := by
  have dp : f ∣ p m := (red_factor m) ▸ dvd_mul_of_dvd_right dvd _
  have dh : f ∣ X^(2^m)-X := (frob m) ▸ dvd_sub (dvd_pow dp (by decide : 2≠0)) dp
  have card : Nat.card F=2 := by simp [F,Nat.card_eq_fintype_card]
  have dh' : f ∣ X^(Nat.card F)^m-X := by simpa only [card] using dh
  rcases (Nat.dvd_prime prime).mp (irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X dh') with one|done
  · exfalso
    have d1 := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show f.natDegree ∣ 1 by rw [one])
    rw [card,pow_one,show (X:F[X])^2-X=X*(X-1) by ring] at d1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
    rcases irr.prime.dvd_or_dvd d1 with forZero|forOne
    · have h := (irr.associated_of_dvd irreducible_X forZero).symm.dvd.trans dvd
      have z := X_dvd_iff.mp h
      have h0 : (q (n+1)).eval 0=0 := by simpa only [coeff_zero_eq_eval_zero] using z
      rw [q_at_zero] at h0
      exact one_ne_zero h0
    · have h := (irr.associated_of_dvd (irreducible_X_sub_C (1:F)) (by simpa using forOne)).symm.dvd.trans dvd
      have z := dvd_iff_isRoot.mp h
      have v := congrArg (Polynomial.eval (1:F)) (red_factor (n+1))
      simp only [eval_mul,eval_X,one_mul,one_val] at v
      obtain ⟨t,ht⟩ := odd
      change (q (n+1)).eval 1=0 at z
      change n+1=2*t+1 at ht
      rw [z,ht] at v
      have two : (2:F)=0 := CharP.cast_eq_zero _ 2
      simp [Nat.cast_add,Nat.cast_mul,two] at v
  · exact done

private theorem degrees {m : ℕ} (prime : m.Prime) (odd : Odd m) (f : F[X]) :
    f ∣ q m → m ∣ f.natDegree := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro dvd
    rw [natDegree_mul hi.ne_zero ha,degree_factor prime odd hi ((dvd_mul_right i a).trans dvd)]
    exact dvd_add dvd_rfl (ih ((dvd_mul_left a i).trans dvd))

theorem degree_square {m : ℕ} (prime : m.Prime) (odd : Odd m) {f : F[X]}
    (nz : f≠0) (dvd : f ∣ (p m)^2) :
    ∃ j k : ℕ, j ≤ 2 ∧ f.natDegree=j+m*k := by
  rw [red_factor m,mul_pow,pow_two (q m)] at dvd
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨s,t,hs,ht,hv'⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  rw [he,hv'] at nz ⊢
  have hst := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2
  obtain ⟨a,ha⟩ := degrees prime odd _ hs
  obtain ⟨b,hb⟩ := degrees prime odd _ ht
  refine ⟨u.natDegree,a+b,?_,?_⟩
  · simpa using natDegree_le_of_dvd hu (pow_ne_zero 2 (X_ne_zero (R := F)))
  · rw [natDegree_mul (mul_ne_zero_iff.mp nz).1 (mul_ne_zero_iff.mp nz).2,
        natDegree_mul hst.1 hst.2,ha,hb,mul_add]

private theorem monic_P (n : ℕ) : (P (n+1)).IsMonicOfDegree (2^n) := by
  induction n with
  | zero => simpa [P] using (isMonicOfDegree_X ℤ)
  | succ n ih =>
    rw [step,pow_succ 2 n]
    apply (ih.pow 2).add_right
    rw [natDegree_X]
    have h : 0<2^n := by positivity
    omega

private theorem critical_eval {E : Type} [Field E] [CharZero E] (x : E) (n : ℕ) :
    aeval x (P n)=(fun z : E => z^2+x)^[n] 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [step,map_add,map_pow,aeval_X,ih,Function.iterate_succ_apply']

/-- At odd prime depth, every root of the equation sending the critical point
to 2, apart from -2 itself, has algebraic degree a multiple of the depth. -/
theorem prime_depth_degree {E : Type} [Field E] [CharZero E] {x : E} {m : ℕ}
    (prime : m.Prime) (odd : Odd m) (hit : (fun z : E => z^2+x)^[m] 0=2) (ne : x≠ -2) :
    m ∣ (minpoly ℚ x).natDegree := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' prime.two_le
  have ev := (critical_eval x (n+2)).trans hit
  have mono := (monic_P (n+1)).sub (q := C (2:ℤ)) (by rw [natDegree_C];positivity)
  have hi : IsIntegral ℤ x := ⟨_,mono.monic,by
    change aeval x (P (n+2)-C 2)=0
    rw [map_sub,ev,aeval_C];norm_num⟩
  have hv := congrArg (aeval x) (factor (n+2))
  rw [tip] at hv
  simp only [map_sub,ev,aeval_C,map_mul,map_add,aeval_X,map_ofNat,sub_self] at hv
  have hQ : aeval x (Q (n+2))=0 := (mul_eq_zero.mp hv.symm).resolve_left (by
    intro h;apply ne;linear_combination h)
  have div := Polynomial.map_dvd red (minpoly.isIntegrallyClosed_dvd hi hQ)
  have h := degrees prime odd _ div
  rw [(minpoly.monic hi).natDegree_map] at h
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,(minpoly.monic hi).natDegree_map]
  exact h

end MandelPrime

namespace MandelGaussianDegree
open Polynomial
open scoped Polynomial
private abbrev F := ZMod 2
private abbrev red := Int.castRingHom F
private theorem irred_root {E : Type} [Field E] [CharZero E] (x : E) (f : ℤ[X]) :
    f≠0 → aeval x f=0 → ∃ g : ℤ[X], Irreducible g ∧ g ∣ f ∧ aeval x g=0 := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _ bad
    exact False.elim ((hu.map (aeval x)).ne_zero bad)
  | mul a i ha hi ih =>
    intro _ h
    rw [map_mul,mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨_,hi,dvd_mul_right _ _,h⟩
    · obtain ⟨g,hg,div,zero⟩ := ih ha h
      exact ⟨g,hg,div.trans (dvd_mul_left _ _),zero⟩

private theorem min_degree {E : Type} [Field E] [CharZero E] (x : E) {g : ℤ[X]}
    (irr : Irreducible g) (h : aeval x g=0) : (minpoly ℚ x).natDegree=g.natDegree := by
  have nz : g.natDegree≠0 := by
    intro z
    have v := eq_C_of_natDegree_eq_zero z
    have c : g.coeff 0=0 := by
      rw [v,aeval_C] at h
      change ((g.coeff 0 : ℤ):E)=0 at h
      exact_mod_cast h
    exact irr.ne_zero (by rw [v,c,C_0])
  let G := g.map (algebraMap ℤ ℚ)
  have irr' : Irreducible G := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (irr.isPrimitive nz)).mp irr
  have ev : aeval x G=0 := by
    dsimp only [G];rw [aeval_map_algebraMap];exact h
  have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨G,irr'.ne_zero,ev⟩).isIntegral
  have div := minpoly.dvd ℚ x ev
  have eq := (minpoly.irreducible hx).associated_of_dvd irr' div
  have d := le_antisymm (natDegree_le_of_dvd div irr'.ne_zero)
    (natDegree_le_of_dvd eq.symm.dvd (minpoly.ne_zero hx))
  rw [d]
  exact natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int _

private theorem descend {E : Type} [Field E] [CharZero E] (x : E) (f : ℤ[X])
    (h : aeval x f=0) (nz : f.map red≠0) (deg : (f.map red).natDegree=f.natDegree) :
    ∃ g : F[X], g≠0 ∧ g ∣ f.map red ∧ (minpoly ℚ x).natDegree=g.natDegree := by
  obtain ⟨u,irr,⟨v,eq⟩,root⟩ := irred_root x f (fun z => nz (by simp [z])) h
  rw [eq,Polynomial.map_mul] at nz ⊢
  have a := mul_ne_zero_iff.mp nz
  have hv : v≠0 := fun z => a.2 (by simp [z])
  rw [eq,Polynomial.map_mul,natDegree_mul a.1 a.2,natDegree_mul irr.ne_zero hv] at deg
  refine ⟨_,a.1,dvd_mul_right _ _,?_⟩
  rw [min_degree x irr root]
  have := u.natDegree_map_le (f := red)
  have := v.natDegree_map_le (f := red)
  omega

private theorem shift_square {m : ℕ} (prime : m.Prime) (odd : Odd m) (a : F) {g : F[X]} (nz : g≠0)
    (dvd : g ∣ ((MandelPrime.p m).comp (X+C a))^2) :
    ∃ j k : ℕ, j≤2 ∧ g.natDegree=j+m*k := by
  let T : F[X] := X+C a
  have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
  have inv : T.comp T=X := by
    simp only [T,add_comp,X_comp,C_comp,add_assoc,←two_mul,two,zero_mul,C_0,add_zero]
  have dec (u : F[X]) : (u.comp T).natDegree=u.natDegree := by simp [T,natDegree_comp]
  obtain ⟨v,eq⟩ := dvd
  have e := congrArg (fun f : F[X] => f.comp T) eq
  change (((MandelPrime.p m).comp T)^2).comp T=(g*v).comp T at e
  rw [pow_comp,comp_assoc,inv,comp_X,mul_comp] at e
  have n : g.comp T≠0 := fun ht => nz (by
    have h := congrArg (fun f : F[X] => f.comp T) ht
    simpa only [comp_assoc,inv,comp_X,zero_comp] using h)
  simpa only [dec] using MandelPrime.degree_square prime odd n (Dvd.intro (v.comp T) e.symm)

private noncomputable def pair (A B : ℤ[X]) (d : ℤ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (A,B)
  | n+1 =>
    let (r,s) := pair A B d n
    let h := C (d^(2^(n+1)-1))
    (r^2-s^2+h*A, 2*r*s+h*B)

private theorem sizes (A B : ℤ[X]) (d : ℤ) (ha : A.natDegree≤1) (hb : B.natDegree≤1) (n : ℕ) :
    (pair A B d n).1.natDegree ≤ 2^n ∧ (pair A B d n).2.natDegree ≤ 2^n := by
  induction n with
  | zero => simpa [pair] using And.intro ha hb
  | succ n ih =>
    let r := (pair A B d n).1
    let s := (pair A B d n).2
    let h := C (d^(2^(n+1)-1))
    change (r^2-s^2+h*A).natDegree ≤ _ ∧ (2*r*s+h*B).natDegree ≤ _
    have l : r.natDegree≤2^n := ih.1
    have k : s.natDegree≤2^n := ih.2
    have ha' : (h*A).natDegree≤1 := (natDegree_mul_le).trans (by simpa [h] using ha)
    have hb' : (h*B).natDegree≤1 := (natDegree_mul_le).trans (by simpa [h] using hb)
    have pos : 0<2^n := by positivity
    rw [pow_succ 2 n]
    constructor <;> apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le (r^2) (s^2)).trans
      simp only [natDegree_pow];omega
    · omega
    · apply natDegree_mul_le.trans
      have u : ((2:ℤ[X])*r).natDegree≤r.natDegree := by
        apply natDegree_mul_le.trans
        simp
      omega
    · omega

private theorem parity (A B : ℤ[X]) (d : ℤ) (hd : red d=1) (a : F)
    (line : A.map red+B.map red=X+C a) (n : ℕ) :
    (pair A B d n).1.map red+(pair A B d n).2.map red =
      (MandelPrime.p (n+1)).comp (X+C a) := by
  induction n with
  | zero =>
    have h := MandelPrime.p_zero
    simpa [pair,MandelPrime.pstep,h] using line
  | succ n ih =>
    let r := (pair A B d n).1
    let s := (pair A B d n).2
    let h := C (d^(2^(n+1)-1))
    change (r^2-s^2+h*A).map red+(2*r*s+h*B).map red=_
    have h1 : h.map red=1 := by unfold h;rw [Polynomial.map_C,map_pow,hd,one_pow,C_1]
    have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
    change r.map red+s.map red=_ at ih
    rw [MandelPrime.pstep (n+1),add_comp,pow_comp,X_comp,←ih,←line]
    simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      Polynomial.map_ofNat,h1,two,one_mul,zero_mul,zero_add]
    linear_combination -(s.map red)^2*two-r.map red*s.map red*two

private noncomputable def circle (A B : ℤ[X]) (d : ℤ) (n : ℕ) : ℤ[X] :=
  (pair A B d n).1^2+(pair A B d n).2^2-C (4*(d^(2^n))^2)

private theorem circle_mod (A B : ℤ[X]) (d : ℤ) (hd : red d=1) (a : F)
    (line : A.map red+B.map red=X+C a) (n : ℕ) :
    (circle A B d n).map red=((MandelPrime.p (n+1)).comp (X+C a))^2 := by
  rw [←parity A B d hd a line n]
  have four : red 4=0 := by change ((4:ℤ):ZMod 2)=0;decide
  have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
  unfold circle
  rw [Polynomial.map_sub,Polynomial.map_C,map_mul,four,zero_mul,C_0,sub_zero]
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
    map_mul,four,zero_mul,C_0,sub_zero]
  linear_combination -((pair A B d n).1.map red)*((pair A B d n).2.map red)*two

private theorem trace_degree (n : ℕ) : (MandelPrime.p (n+1)).IsMonicOfDegree (2^n) := by
  induction n with
  | zero =>
    have h := MandelPrime.p_zero
    simpa [MandelPrime.pstep,h] using (isMonicOfDegree_X F)
  | succ n ih =>
    rw [MandelPrime.pstep (n+1),pow_succ 2 n]
    apply (ih.pow 2).add_right
    rw [natDegree_X]
    have h : 0<2^n := by positivity
    omega

private theorem degree_at_circle (A B : ℤ[X]) (d : ℤ) (hd : red d=1) (a : F)
    (line : A.map red+B.map red=X+C a) (hA : A.natDegree≤1) (hB : B.natDegree≤1)
    (n : ℕ) (prime : (n+1).Prime) (odd : Odd (n+1)) (x : ℝ) (h : aeval x (circle A B d n)=0) :
    ∃ j k : ℕ, j≤2 ∧ (minpoly ℚ x).natDegree=j+(n+1)*k := by
  have cm := circle_mod A B d hd a line n
  have t := trace_degree n
  have deg : ((circle A B d n).map red).natDegree=2*2^n := by
    rw [cm,natDegree_pow,natDegree_comp,natDegree_X_add_C,t.natDegree_eq,mul_one]
  have nz : (circle A B d n).map red≠0 := by
    intro z
    rw [z,natDegree_zero] at deg
    have pos : 0<2^n := by positivity
    omega
  have keep : ((circle A B d n).map red).natDegree=(circle A B d n).natDegree := by
    apply le_antisymm (natDegree_map_le ..)
    rw [deg]
    have ⟨l,r⟩ := sizes A B d hA hB n
    unfold circle
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply natDegree_add_le_of_degree_le <;> rw [natDegree_pow] <;> omega
    · rw [natDegree_C]
      exact Nat.zero_le _
  obtain ⟨g,gn,div,eq⟩ := descend x _ h nz keep
  rw [cm] at div
  simpa only [eq] using shift_square prime odd a gn div

private noncomputable def orbit (c : ℂ) (n : ℕ) := (fun z : ℂ => z^2+c)^[n] 0

private theorem evaluate_pair (A B : ℤ[X]) (d : ℤ) (t : ℝ) (c : ℂ)
    (lin : (aeval t A:ℂ)+(aeval t B:ℂ)*Complex.I=(d:ℂ)*c) (n : ℕ) :
    (aeval t (pair A B d n).1:ℂ)+(aeval t (pair A B d n).2:ℂ)*Complex.I =
      (d:ℂ)^(2^n)*orbit c (n+1) := by
  induction n with
  | zero => simpa [pair,orbit] using lin
  | succ n ih =>
    let r := (pair A B d n).1
    let s := (pair A B d n).2
    let u := (aeval t r:ℂ)
    let v := (aeval t s:ℂ)
    let h := (d:ℂ)^(2^(n+1)-1)
    have sq : (u^2-v^2)+(2*u*v)*Complex.I = (u+v*Complex.I)^2 := by
      linear_combination -v^2*Complex.I_sq
    change u+v*Complex.I=(d:ℂ)^(2^n)*orbit c (n+1) at ih
    have gain : h*(d:ℂ)=(d:ℂ)^(2^(n+1)) := by
      dsimp [h];rw [←pow_succ]
      congr 1
      have z : 0<2^(n+1) := by positivity
      omega
    have next : orbit c (n+1+1)=(orbit c (n+1))^2+c := Function.iterate_succ_apply' _ _ _
    change (aeval t (r^2-s^2+C (d^(2^(n+1)-1))*A):ℂ)+
      (aeval t (2*r*s+C (d^(2^(n+1)-1))*B):ℂ)*Complex.I=_
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,aeval_C,eq_intCast]
    push_cast
    simp only [map_intCast,Complex.ofReal_intCast]
    change u^2-v^2+h*(aeval t A:ℂ)+(2*u*v+h*(aeval t B:ℂ))*Complex.I=_
    calc _ = ((u^2-v^2)+(2*u*v)*Complex.I)+h*((aeval t A:ℂ)+(aeval t B:ℂ)*Complex.I) := by ring
         _ = _ := by
           rw [sq,ih,lin,←mul_assoc h,gain,next,pow_succ 2 n,pow_mul];ring

private theorem circle_root (A B : ℤ[X]) (d : ℤ) (t : ℝ) (c : ℂ)
    (lin : (aeval t A:ℂ)+(aeval t B:ℂ)*Complex.I=(d:ℂ)*c) (n : ℕ)
    (hit : ‖orbit c (n+1)‖=2) : aeval t (circle A B d n)=0 := by
  let u := aeval t (pair A B d n).1
  let v := aeval t (pair A B d n).2
  have h := congrArg Complex.normSq (evaluate_pair A B d t c lin n)
  change Complex.normSq ((u:ℂ)+(v:ℂ)*Complex.I)=Complex.normSq ((d:ℂ)^(2^n)*orbit c (n+1)) at h
  have ho : Complex.normSq (orbit c (n+1))=4 := by rw [←Complex.sq_norm,hit];norm_num
  rw [map_mul,map_pow,ho] at h
  have hd : Complex.normSq (d:ℂ)=(d:ℝ)^2 := by simp [Complex.normSq_apply,pow_two]
  rw [hd] at h
  simp [Complex.normSq_apply] at h
  unfold circle
  rw [map_sub,aeval_C]
  simp only [map_add,map_pow,eq_intCast,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  push_cast
  change u^2+v^2-4*((d:ℝ)^(2^n))^2=0
  rw [←pow_mul, Nat.mul_comm (2^n),pow_mul]
  nlinarith only [h]

/-- Exact degree congruences for every escape-circle root on every Gaussian
rational line with odd common denominator and odd sum of direction numerators. -/
theorem gaussian_circle_degree (a b u v d : ℤ) (hd : Odd d) (hu : Odd (u+v))
    (z w : ℂ) (origin : (d:ℂ)*z=(a:ℂ)+(b:ℂ)*Complex.I)
    (direction : (d:ℂ)*w=(u:ℂ)+(v:ℂ)*Complex.I) (t : ℝ) (m : ℕ)
    (prime : m.Prime) (odd : Odd m) (hit : ‖(fun x : ℂ => x^2+(z+(t:ℂ)*w))^[m] 0‖=2) :
    ∃ j k : ℕ, j≤2 ∧ (minpoly ℚ t).natDegree=j+m*k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
  let A := C a + C u * X
  let B := C b + C v * X
  let o := red (a+b)
  have one (k : ℤ) (hk : Odd k) : red k=1 := by
    obtain ⟨l,hl⟩ := hk
    rw [hl,map_add,map_mul,map_one,map_ofNat]
    have two : (2:F)=0 := CharP.cast_eq_zero _ 2
    rw [two,zero_mul,zero_add]
  apply degree_at_circle A B d (one d hd) o _ _ _ n prime odd t
  · apply circle_root A B d t (z+(t:ℂ)*w) _ n hit
    dsimp only [A,B]
    simp only [map_add,map_mul,aeval_X,aeval_C,eq_intCast]
    push_cast
    simp only [map_intCast,Complex.ofReal_intCast]
    linear_combination -origin-(t:ℂ)*direction
  · dsimp only [A,B,o]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_add]
    have h := congrArg (C : F →+* F[X]) (one (u+v) hu)
    simp only [map_add,map_one] at h
    linear_combination X*h
  · apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_mul_le.trans
    simp
  · apply natDegree_add_le_of_degree_le (by simp)
    apply natDegree_mul_le.trans
    simp

end MandelGaussianDegree

namespace MandelQuadratic
open OMA.S_mo_124216 Function Polynomial Complex

private def orbit (t m : ℤ) : ℕ→ℤ×ℤ
  | 0 => (0,0)
  | n+1 =>
    let (a,b) := orbit t m n
    (a^2-m*b^2,2*a*b+t*b^2+1)

private def form (t m : ℤ) (v : ℤ×ℤ) := v.1^2+t*v.1*v.2+m*v.2^2

private theorem orbit_eval {c : ℂ} {t m : ℤ} (rel : c^2=(t:ℂ)*c-m) (n : ℕ) :
    (fun z : ℂ=>z^2+c)^[n] 0=((orbit t m n).1:ℂ)+(orbit t m n).2*c := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp only [orbit]
    push_cast
    linear_combination ((orbit t m n).2:ℂ)^2*rel

private theorem trace_norm {c : ℂ} {t m : ℤ} (im : c.im≠0) (rel : c^2=(t:ℂ)*c-m) :
    2*c.re=t ∧ Complex.normSq c=m := by
  have r := congrArg Complex.re rel
  have i := congrArg Complex.im rel
  simp [pow_two,Complex.mul_re,Complex.mul_im] at r i
  have p : (2*c.re-(t:ℝ))*c.im=0 := by linarith only [i]
  have e := (mul_eq_zero.mp p).resolve_right im
  refine ⟨by linarith,?_⟩
  rw [Complex.normSq_apply]
  nlinarith only [r,congrArg (fun a:ℝ=>a*c.re) e]

private theorem form_eq (c : ℂ) (t m : ℤ) (h : 2*c.re=t) (g : Complex.normSq c=m) (v : ℤ×ℤ) :
    Complex.normSq ((v.1:ℂ)+v.2*c)=(form t m v:ℝ) := by
  rw [Complex.normSq_apply] at g ⊢
  simp only [Complex.add_re,Complex.intCast_re,Complex.mul_re,Complex.intCast_im,zero_mul,sub_zero,
    Complex.add_im,Complex.mul_im,zero_add,add_zero,form]
  push_cast
  linear_combination ((v.2:ℝ)^2)*g - ((v.1:ℝ)*v.2)* (h.symm)

private theorem finite_orbits : ∀ (a : Fin 7) (b : Fin 5),
    let t : ℤ := (a.val:ℤ)-3
    let m : ℤ := b.val
    0 < m → t^2<4*m → (∀ n : Fin 6, form t m (orbit t m n.val) ≤ 4) → t=0 ∧ m=1 := by decide +kernel

/-- Among nonreal roots of monic quadratic polynomials with integer
coefficients, the only parameters in the Mandelbrot set are ±i. -/
private theorem five {c : ℂ} (im : c.im≠0)
    (disk : ∀ n : ℕ,n ≤ 5 → ‖(fun z : ℂ=>z^2+c)^[n] 0‖ ≤ 2)
    {t m : ℤ} (rel : c^2=(t:ℂ)*c-m) : c=I ∨ c= -I := by
  obtain ⟨tr,norm⟩ := trace_norm im rel
  have cb : ‖c‖ ≤ 2 := by simpa using disk 1 (by decide)
  have mag : (m:ℝ) ≤ 4 := by rw [←norm,Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg c]
  have mi : m ≤ 4 := by exact_mod_cast mag
  have discr : (t:ℝ)^2 < 4*m := by
    rw [←norm,Complex.normSq_apply,←tr]
    nlinarith [sq_pos_of_ne_zero im]
  have di : t^2<4*m := by exact_mod_cast discr
  have low : 0 < m := by nlinarith [sq_nonneg t]
  have lt : -3 ≤ t ∧ t ≤ 3 := by constructor <;> by_contra! h <;> nlinarith
  let a : Fin 7 := ⟨(t+3).toNat,by omega⟩
  let b : Fin 5 := ⟨m.toNat,by omega⟩
  have ta : (a.val:ℤ)-3=t := by dsimp [a];omega
  have mb : (b.val:ℤ)=m := by dsimp [b];omega
  have calc' := finite_orbits a b
  dsimp only at calc'
  rw [ta,mb] at calc'
  obtain ⟨rfl,rfl⟩ := calc' low di (fun n=>by
    have bound := disk n (by omega)
    rw [orbit_eval rel] at bound
    have num := form_eq c t m tr norm (orbit t m n.val)
    rw [Complex.normSq_eq_norm_sq] at num
    exact_mod_cast (show (form t m (orbit t m n.val):ℝ) ≤ 4 by
      nlinarith only [bound,num,norm_nonneg (((orbit t m n.val).1:ℂ)+(orbit t m n.val).2*c)]))
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa [Complex.I_sq] using rel

/-- The critical orbit repeats. -/
private def repeats (c : ℂ) := ∃ i j : ℕ,i<j ∧ (fun z : ℂ=>z^2+c)^[i] 0=(fun z : ℂ=>z^2+c)^[j] 0

private theorem bounded_repeat {c : ℂ} (rep : repeats c) : c∈mandelbrot := by
  obtain ⟨i,j,lt,eq⟩ := rep
  let f := fun z : ℂ=>z^2+c
  let R := ∑ n∈Finset.range j,‖f^[n] 0‖
  refine ⟨R,fun n=>?_⟩
  change ‖f^[n] 0‖ ≤ R
  induction n using Nat.strong_induction_on with | h n ih =>
    by_cases small : n<j
    · exact Finset.single_le_sum (fun x _=>norm_nonneg (f^[x] 0)) (Finset.mem_range.mpr small)
    · have same : f^[n-j+i] 0=f^[n] 0 := by
        have e : n-j+j=n := Nat.sub_add_cancel (le_of_not_gt small)
        conv_rhs => rw [←e]
        simp only [Function.iterate_add_apply]
        exact congrArg (f^[n-j]) eq
      rw [←same];exact ih _ (by omega)

private noncomputable def critPoly : ℕ→ℤ[X]
  | 0 => 0
  | n+1 => (critPoly n)^2+X

private theorem poly_eval (c : ℂ) (n : ℕ) : aeval c (critPoly n)=(fun z : ℂ=>z^2+c)^[n] 0 := by
  induction n with
  | zero => simp [critPoly]
  | succ n ih => simp [critPoly,ih,iterate_succ_apply']

private theorem poly_degree (n : ℕ) : (critPoly (n+1)).IsMonicOfDegree (2^n) := by
  induction n with
  | zero => simpa [critPoly] using (show (X:ℤ[X]).IsMonicOfDegree 1 from ⟨natDegree_X,monic_X⟩)
  | succ n ih =>
    rw [critPoly,pow_succ]
    apply (ih.pow 2).add_right
    rw [natDegree_X]
    have : 0<2^n := by positivity
    omega

private theorem integral_repeat {c : ℂ} (rep : repeats c) : IsIntegral ℤ c := by
  obtain ⟨i,j,lt,eq⟩ := rep
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  refine ⟨critPoly (k+1)-critPoly i,((poly_degree k).sub ?_).monic,?_⟩
  · cases i with
    | zero => simp [critPoly]
    | succ m => rw [(poly_degree m).natDegree_eq];exact Nat.pow_lt_pow_right (by decide) (by omega)
  · change aeval c (critPoly (k+1)-critPoly i)=0
    rw [map_sub,poly_eval,poly_eval,eq,sub_self]

private theorem padded_poly {c : ℂ} {n : ℕ} (integral : IsIntegral ℤ c) (deg : (minpoly ℚ c).natDegree ≤ n) :
    ∃ Q : ℤ[X], Q=X^(n-(minpoly ℤ c).natDegree)*minpoly ℤ c ∧ Q.IsMonicOfDegree n ∧ aeval c Q=0 := by
  let P := minpoly ℤ c
  have d : P.natDegree ≤ n := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at deg
  let Q := X^(n-P.natDegree)*P
  refine ⟨Q,rfl,⟨?_,(monic_X_pow _).mul (minpoly.monic integral)⟩,?_⟩
  · change (X^(n-P.natDegree)*P).natDegree=n
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (minpoly.ne_zero integral),natDegree_X_pow]
    change n-P.natDegree+P.natDegree=n
    omega
  · simp [Q,P,minpoly.aeval]

private theorem quad_eval {Q : ℤ[X]} (mon : Q.IsMonicOfDegree 2) (z : ℂ) :
    aeval z Q=z^2+(Q.coeff 1:ℂ)*z+Q.coeff 0 := by
  rw [aeval_eq_sum_range' (n:=3) (by rw [mon.natDegree_eq];decide)]
  have leading : Q.coeff 2=1 := by rw [←mon.natDegree_eq,coeff_natDegree,mon.monic.leadingCoeff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,leading,
    Algebra.smul_def,eq_intCast,Int.cast_one,pow_zero,pow_one,one_mul,mul_one]
  ring

theorem nonreal_degree_two {c : ℂ} (integral : IsIntegral ℤ c) (deg : (minpoly ℚ c).natDegree ≤ 2)
    (im : c.im≠0) (disk : ∀ n : ℕ,n ≤ 5 → ‖(fun z : ℂ=>z^2+c)^[n] 0‖ ≤ 2) : c=I ∨ c= -I := by
  obtain ⟨Q,_,mon,root⟩ := padded_poly integral deg
  rw [quad_eval mon] at root
  apply five im disk (t:= -Q.coeff 1) (m:=Q.coeff 0)
  push_cast;linear_combination root

private theorem other_repeat {c d : ℂ} {n : ℕ} (ic : IsIntegral ℤ c) (rep : repeats c) {Q : ℤ[X]}
    (closed : Q=X^(n-(minpoly ℤ c).natDegree)*minpoly ℤ c) (root : aeval d Q=0) : repeats d := by
  by_cases zero : d=0
  · subst d;exact ⟨0,1,by decide,by simp⟩
  have minD : aeval d (minpoly ℤ c)=0 := by
    rw [closed,map_mul,map_pow,aeval_X] at root
    exact (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ zero)
  obtain ⟨i,j,lt,rep⟩ := rep
  let R := critPoly i-critPoly j
  have rc : aeval c R=0 := by simp [R,poly_eval,rep]
  have dv : minpoly ℚ c∣R.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ c (by rwa [aeval_map_algebraMap])
  have rd : aeval d (minpoly ℚ c)=0 := by rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,aeval_map_algebraMap];exact minD
  obtain ⟨T,hT⟩ := dv
  have rr : aeval d R=0 := by rw [←aeval_map_algebraMap ℚ d R,hT,map_mul,rd,zero_mul]
  exact ⟨i,j,lt,sub_eq_zero.mp (by simpa [R,poly_eval] using rr)⟩

private theorem real_table : ∀ (u : Fin 5) (v : Fin 5),
    let t : ℤ := (u.val:ℤ)-4
    let m : ℤ := v.val
    4*m ≤ t^2 → 0 ≤ m+2*t+4 → ∃ k l : Fin 3, t = -((k.val:ℤ)+l.val) ∧ m=(k.val:ℤ)*l.val := by decide +kernel

private theorem real_roots {r s : ℝ} {t m : ℤ} (rL : -2 ≤ r) (rH : r ≤ 1/4)
    (sL : -2 ≤ s) (sH : s ≤ 1/4) (sum : r+s=t) (prod : r*s=m) : r=0 ∨ r= -1 ∨ r= -2 := by
  have tr : -4 ≤ t ∧ t ≤ 0 := by
    constructor
    · exact_mod_cast (show (-4:ℝ) ≤ (t:ℝ) by linarith)
    · by_contra! h
      have hh : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
      linarith
  have mr : 0 ≤ m ∧ m ≤ 4 := by
    constructor
    · by_contra! h
      have hh : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith only [prod,hh,mul_nonneg (sub_nonneg.mpr rH) (sub_nonneg.mpr sL),
        mul_nonneg (sub_nonneg.mpr sH) (sub_nonneg.mpr rL),sum,rL,sL,
        mul_nonneg (sub_nonneg.mpr rH) (sub_nonneg.mpr sH),mul_nonneg (sub_nonneg.mpr rL) (sub_nonneg.mpr sL)]
    · exact_mod_cast (show (m:ℝ) ≤ 4 by
        rcases le_total r 0 with rn|rp <;> rcases le_total s 0 with sn|sp
        · nlinarith [mul_le_mul (by linarith : -r ≤ 2) (by linarith : -s ≤ 2) (by linarith : 0 ≤ -s) (by norm_num : (0:ℝ) ≤ 2)]
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg rn sp]
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos rp sn]
        · nlinarith [mul_le_mul rH sH sp (by norm_num : (0:ℝ) ≤ 1/4)])
  have disc : 4*m ≤ t^2 := by exact_mod_cast (show 4*(m:ℝ) ≤ (t:ℝ)^2 by rw [←sum,←prod];nlinarith [sq_nonneg (r-s)])
  have edge : 0 ≤ m+2*t+4 := by exact_mod_cast (show (0:ℝ) ≤ (m:ℝ)+2*(t:ℝ)+4 by rw [←sum,←prod];nlinarith [mul_nonneg (sub_nonneg.mpr rL) (sub_nonneg.mpr sL)])
  let u : Fin 5 := ⟨(t+4).toNat,by omega⟩
  let v : Fin 5 := ⟨m.toNat,by omega⟩
  have h := real_table u v
  dsimp only at h
  rw [show (u.val:ℤ)-4=t by dsimp [u];omega,show (v.val:ℤ)=m by dsimp [v];omega] at h
  obtain ⟨k,l,tk,mk⟩ := h disc edge
  have tk' : (t:ℝ)= -((k.val:ℝ)+l.val) := by exact_mod_cast tk
  have mk' : (m:ℝ)=(k.val:ℝ)*l.val := by exact_mod_cast mk
  have fact : (r+k.val)*(r+l.val)=0 := by
    linear_combination r*(sum.trans tk')-(prod.trans mk')
  rcases mul_eq_zero.mp fact with hk|hl
  · fin_cases k <;> norm_num at hk <;> grind
  · fin_cases l <;> norm_num at hl <;> grind

private theorem simple_repeat (c : ℂ) (h : c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I) : repeats c := by
  have imaginary (z : ℂ) (sq : z^2= -1) : repeats z := by
    refine ⟨2,4,by decide,?_⟩
    have r : z^2=((0:ℤ):ℂ)*z-(1:ℤ) := by simpa using sq
    rw [orbit_eval r,orbit_eval r]
    have eq : orbit 0 1 2=orbit 0 1 4 := by decide
    rw [eq]
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,1,by decide,by simp⟩
  · exact ⟨0,2,by decide,by norm_num [Function.iterate_succ_apply']⟩
  · exact ⟨2,3,by decide,by norm_num [Function.iterate_succ_apply']⟩
  · exact imaginary _ (by simp)
  · exact imaginary _ (by simp)

/-- Classification of postcritically finite quadratic maps with parameter
degree at most two. -/
theorem classification (realBounds : ∀ r : ℝ,(r:ℂ)∈mandelbrot → -2 ≤ r ∧ r ≤ 1/4)
    (c : ℂ) (deg : (minpoly ℚ c).natDegree ≤ 2) :
    (∃ i j : ℕ,i<j ∧ (fun z : ℂ=>z^2+c)^[i] 0=(fun z : ℂ=>z^2+c)^[j] 0) ↔
    c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I := by
  refine ⟨fun rep=>?_,simple_repeat _⟩
  have ic := integral_repeat rep
  have mc := bounded_repeat rep
  by_cases im : c.im=0
  · obtain ⟨Q,closed,mon,root⟩ := padded_poly ic deg
    let t := -Q.coeff 1
    let m := Q.coeff 0
    let s : ℝ := t-c.re
    have cr : (c.re:ℂ)=c := Complex.ext (by simp) (by simp [im])
    have rr : c.re^2+(Q.coeff 1:ℝ)*c.re+Q.coeff 0=0 := by
      rw [quad_eval mon] at root
      exact_mod_cast (show (c.re:ℂ)^2+(Q.coeff 1:ℂ)*c.re+Q.coeff 0=0 by rw [cr];exact root)
    have sum : c.re+s=(t:ℝ) := by dsimp [s];ring
    have prod : c.re*s=(m:ℝ) := by dsimp [s,t,m];push_cast;linear_combination -rr
    have sr : aeval (s:ℂ) Q=0 := by
      rw [quad_eval mon]
      exact_mod_cast (show s^2+(Q.coeff 1:ℝ)*s+Q.coeff 0=0 by dsimp [s,t];push_cast;linear_combination rr)
    obtain ⟨rL,rH⟩ := realBounds _ (cr ▸ mc)
    obtain ⟨sL,sH⟩ := realBounds _ (bounded_repeat (other_repeat ic rep closed sr))
    rcases real_roots rL rH sL sH sum prod with zero|one|two
    · exact Or.inl (by rw [←cr,zero];norm_num)
    · exact Or.inr (Or.inl (by rw [←cr,one];norm_num))
    · exact Or.inr (Or.inr (Or.inl (by rw [←cr,two];norm_num)))
  · exact Or.inr (Or.inr (Or.inr (nonreal_degree_two ic deg im (fun n _=>(MandelEscape.disk_criterion c).1 mc n))))

end MandelQuadratic

namespace MandelCubic
open OMA.S_mo_124216 Function Polynomial Complex

private abbrev V := ℤ × ℤ × ℤ

private def step (a b d : ℤ) (q : V) : V :=
  let (x,y,z) := q
  let w := 2*y*z-a*z^2
  (x^2-d*w, 2*x*y+1-b*w-d*z^2, y^2+2*x*z-a*w-b*z^2)

private def orbit (a b d : ℤ) : ℕ → V
  | 0 => (0,0,0)
  | n+1 => step a b d (orbit a b d n)

private def value (q : V) (s : ℂ) := (q.1:ℂ)+q.2.1*s+q.2.2*s^2

private def trace (a b : ℤ) (q : V) := 3*q.1-a*q.2.1+(a^2-2*b)*q.2.2

private theorem orbit_eval {a b d : ℤ} {s : ℂ} (root : s^3+a*s^2+b*s+d=0) (n : ℕ) :
    (fun z : ℂ => z^2+s)^[n] 0 = value (orbit a b d n) s := by
  induction n with
  | zero => simp [orbit,value]
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    change (value (orbit a b d n) s)^2+s=value (step a b d (orbit a b d n)) s
    obtain ⟨x,y,z⟩ := orbit a b d n
    dsimp [value,step]
    push_cast
    linear_combination (2*(y:ℂ)*z-(a:ℂ)*z^2+z^2*s)*root

private def passes (a b d : ℤ) : ℕ → V → Bool
  | 0,_ => true
  | n+1,q => decide (|trace a b q| ≤ 6) && passes a b d n (step a b d q)

private def linearFactors (a b d : ℤ) : Prop :=
  ∃ i j k : Fin 3, a=(i.val:ℤ)+j.val+k.val ∧
    b=(i.val:ℤ)*j.val+(i.val:ℤ)*k.val+(j.val:ℤ)*k.val ∧ d=(i.val:ℤ)*j.val*k.val

private def gaussianFactor (a b d : ℤ) : Prop := ∃ i : Fin 3, a=(i.val:ℤ) ∧ b=1 ∧ d=(i.val:ℤ)

private def exceptional (a b d : ℤ) : Prop :=
  (a=1 ∧ b= -1 ∧ d=1) ∨ (a=2 ∧ b=1 ∧ d=1) ∨ (a=2 ∧ b=2 ∧ d=2)

private instance (a b d : ℤ) : Decidable (linearFactors a b d) := by unfold linearFactors; infer_instance
private instance (a b d : ℤ) : Decidable (gaussianFactor a b d) := by unfold gaussianFactor; infer_instance
private instance (a b d : ℤ) : Decidable (exceptional a b d) := by unfold exceptional; infer_instance

/-- Pairwise product sum and product for the three values of this quadratic
polynomial on the roots of the monic cubic. These are the second and third
elementary symmetric functions of the multiplication matrix. -/
private def symmetric (a b d : ℤ) (q : V) : ℤ × ℤ :=
  let (x,y,z) := q
  let g := -d*z
  let h := x-b*z
  let j := y-a*z
  let l := -d*j
  let m := -b*j-d*z
  let o := h-a*j
  (x*h+x*o+h*o-g*y-l*z-m*j,
   x*(h*o-j*m)-g*(y*o-m*z)+l*(y*j-h*z))

private theorem symmetric_eval {a b d : ℤ} {c s t : ℂ} (q : V)
    (sum : c+s+t= -(a:ℂ)) (pair : c*s+c*t+s*t=(b:ℂ)) (prod : c*s*t= -(d:ℂ)) :
    value q c * value q s + value q c * value q t + value q s * value q t =
      ((symmetric a b d q).1:ℂ) ∧
    value q c * value q s * value q t = ((symmetric a b d q).2:ℂ) := by
  have A : (a:ℂ)= -(c+s+t) := by rw [sum,neg_neg]
  have D : (d:ℂ)= -(c*s*t) := by rw [prod,neg_neg]
  obtain ⟨x,y,z⟩ := q
  dsimp [value,symmetric]
  push_cast
  rw [A,←pair,D]
  constructor <;> ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem table (i : Fin 13) : ∀ (j : Fin 25) (k : Fin 17),
    let a := (i.val:ℤ)-6
    let b := (j.val:ℤ)-12
    let d := (k.val:ℤ)-8
    passes a b d 6 (0,0,0)=true →
    |(symmetric a b d (orbit a b d 5)).1|≤12 →
    |(symmetric a b d (orbit a b d 5)).2|≤8 →
    linearFactors a b d ∨ gaussianFactor a b d ∨ exceptional a b d := by
  fin_cases i <;> decide +kernel

private theorem passes_of_bound {a b d : ℤ}
    (h : ∀ n : ℕ, n ≤ 5 → |trace a b (orbit a b d n)| ≤ 6) (m n : ℕ) (within : n+m≤6) :
    passes a b d m (orbit a b d n)=true := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simpa [passes,h n (by omega),orbit] using ih (n+1) (by omega)

private theorem three_roots (a b d c : ℂ) (hc : c^3+a*c^2+b*c+d=0) :
    ∃ s t : ℂ, c+s+t= -a ∧ c*s+c*t+s*t=b ∧ c*s*t= -d ∧
      s^3+a*s^2+b*s+d=0 ∧ t^3+a*t^2+b*t+d=0 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((a+c)^2-4*(b+c*(a+c))) (by decide : 0<2)
  let s := (-(a+c)+v)/2
  let t := (-(a+c)-v)/2
  have sum : c+s+t= -a := by dsimp [s,t];ring
  have pair : c*s+c*t+s*t=b := by dsimp [s,t];linear_combination -hv/4
  have prod : c*s*t= -d := by dsimp [s,t];linear_combination hc-c*hv/4
  refine ⟨s,t,sum,pair,prod,?_,?_⟩
  · linear_combination s^2*sum-s*pair+prod
  · linear_combination t^2*sum-t*pair+prod

private theorem trace_eq {a b : ℤ} {c s t : ℂ} (q : V)
    (sum : c+s+t= -(a:ℂ)) (pair : c*s+c*t+s*t=(b:ℂ)) :
    (trace a b q:ℂ)=value q c+value q s+value q t := by
  have sq : c^2+s^2+t^2=(a:ℂ)^2-2*b := by
    linear_combination (c+s+t-(a:ℂ))*sum-2*pair
  dsimp [trace,value]
  push_cast
  linear_combination -(q.2.1:ℂ)*sum-(q.2.2:ℂ)*sq

private theorem trace_bound {a b d : ℤ} {c s t : ℂ} (h0 : c^3+a*c^2+b*c+d=0)
    (h1 : s^3+a*s^2+b*s+d=0) (h2 : t^3+a*t^2+b*t+d=0)
    (sum : c+s+t= -(a:ℂ)) (pair : c*s+c*t+s*t=(b:ℂ))
    (n : ℕ) (c0 : ‖(fun z : ℂ => z^2+c)^[n] 0‖≤2)
    (c1 : ‖(fun z : ℂ => z^2+s)^[n] 0‖≤2) (c2 : ‖(fun z : ℂ => z^2+t)^[n] 0‖≤2) :
    |trace a b (orbit a b d n)| ≤ 6 := by
  have tri (x y z : ℂ) : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ := norm_add₃_le
  have aux := tri (value (orbit a b d n) c) (value (orbit a b d n) s) (value (orbit a b d n) t)
  rw [←trace_eq _ sum pair,←orbit_eval h0,←orbit_eval h1,←orbit_eval h2] at aux
  have h : ‖(trace a b (orbit a b d n):ℂ)‖ ≤ 6 := by
    linarith
  rw [Complex.norm_intCast] at h
  exact_mod_cast h

private theorem coeff_bounds {a b d : ℤ} {c s t : ℂ}
    (sum : c+s+t= -(a:ℂ)) (pair : c*s+c*t+s*t=(b:ℂ)) (prod : c*s*t= -(d:ℂ))
    (hc : ‖c‖≤2) (hs : ‖s‖≤2) (ht : ‖t‖≤2) :
    |a|≤6 ∧ |b|≤12 ∧ |d|≤8 := by
  have mul {x y : ℂ} (hx : ‖x‖≤2) (hy : ‖y‖≤2) : ‖x*y‖≤4 := by
    rw [norm_mul];exact (mul_le_mul hx hy (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have tri (x y z : ℂ) : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ := norm_add₃_le
  have ha := tri c s t
  have hb := tri (c*s) (c*t) (s*t)
  rw [sum,norm_neg] at ha
  rw [pair] at hb
  have A : ‖(a:ℂ)‖≤6 := by linarith
  have B : ‖(b:ℂ)‖≤12 := by linarith [mul hc hs,mul hc ht,mul hs ht]
  have D : ‖(d:ℂ)‖≤8 := by
    rw [←norm_neg,←prod,norm_mul]
    exact (mul_le_mul (mul hc hs) ht (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Complex.norm_intCast] at A B D
  exact_mod_cast And.intro A (And.intro B D)

private theorem cubic_eval {Q : ℤ[X]} (mon : Q.IsMonicOfDegree 3) (z : ℂ) :
    aeval z Q=z^3+(Q.coeff 2:ℂ)*z^2+(Q.coeff 1:ℂ)*z+Q.coeff 0 := by
  rw [aeval_eq_sum_range' (n:=4) (by rw [mon.natDegree_eq];decide)]
  have leading : Q.coeff 3=1 := by rw [←mon.natDegree_eq,coeff_natDegree,mon.monic.leadingCoeff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,leading,
    Algebra.smul_def,eq_intCast,Int.cast_one,pow_zero,pow_one,one_mul,mul_one]
  ring

private def listed (c : ℂ) :=
  (c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I) ∨
  c^3+c^2-c+1=0 ∨ c^3+2*c^2+c+1=0 ∨ c^3+2*c^2+2*c+2=0

private theorem from_table {a b d : ℤ} {c : ℂ} (root : c^3+a*c^2+b*c+d=0)
    (out : linearFactors a b d ∨ gaussianFactor a b d ∨ exceptional a b d) : listed c := by
  have small {k : Fin 3} (h : c+(k.val:ℂ)=0) : listed c := by
    left
    fin_cases k <;> norm_num at h <;> grind
  rcases out with ⟨i,j,k,rfl,rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩ | ex
  · have fact : (c+i.val)*(c+j.val)*(c+k.val)=0 := by push_cast at root;linear_combination root
    rcases mul_eq_zero.mp fact with ij|k'
    · rcases mul_eq_zero.mp ij with i'|j'
      · exact small i'
      · exact small j'
    · exact small k'
  · have fact : (c+i.val)*(c^2+1)=0 := by push_cast at root;linear_combination root
    rcases mul_eq_zero.mp fact with i'|sq
    · exact small i'
    · left;right;right;right
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [Complex.I_sq];linear_combination sq
  · right
    rcases ex with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · left;norm_num at root;linear_combination root
    · right;left;norm_num at root;linear_combination root
    · right;right;norm_num at root;linear_combination root

private def conjugateTest (c : ℂ) := ∀ z : ℂ, aeval z (minpoly ℤ c)=0 →
  ∀ n : ℕ, n≤5 → ‖(fun x : ℂ => x^2+z)^[n] 0‖≤2

private theorem certified {c : ℂ} (ic : IsIntegral ℤ c) (deg : (minpoly ℚ c).natDegree ≤ 3)
    (test : conjugateTest c) : listed c := by
  obtain ⟨Q,closed,mon,root⟩ := MandelQuadratic.padded_poly ic deg
  let a := Q.coeff 2
  let b := Q.coeff 1
  let d := Q.coeff 0
  have hc : c^3+a*c^2+b*c+d=0 := (cubic_eval mon c ▸ root)
  obtain ⟨s,t,sm,pr,pd,hs,ht⟩ := three_roots a b d c hc
  have bounded (z : ℂ) (hz : z^3+a*z^2+b*z+d=0) (n : ℕ) (hn : n≤5) :
      ‖(fun x : ℂ => x^2+z)^[n] 0‖≤2 := by
    by_cases zero : z=0
    · subst z
      exact (MandelEscape.disk_criterion 0).mp
        (MandelQuadratic.bounded_repeat (MandelQuadratic.simple_repeat 0 (Or.inl rfl))) n
    have eq := (cubic_eval mon z).trans hz
    rw [closed,map_mul,map_pow,aeval_X] at eq
    exact test z ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ zero)) n hn
  have disk (z : ℂ) (hz : z^3+a*z^2+b*z+d=0) : ‖z‖≤2 := by
    simpa using bounded z hz 1 (by decide)
  have H (n : ℕ) (hn : n≤5) := trace_bound hc hs ht sm pr n
    (bounded _ hc n hn) (bounded _ hs n hn) (bounded _ ht n hn)
  obtain ⟨A,B,D⟩ := coeff_bounds sm pr pd (disk _ hc) (disk _ hs) (disk _ ht)
  rw [abs_le] at A B D
  let i : Fin 13 := ⟨(a+6).toNat,by omega⟩
  let j : Fin 25 := ⟨(b+12).toNat,by omega⟩
  let k : Fin 17 := ⟨(d+8).toNat,by omega⟩
  have chk := table i j k
  dsimp only at chk
  rw [show (i.val:ℤ)-6=a by dsimp [i];omega,show (j.val:ℤ)-12=b by dsimp [j];omega,
    show (k.val:ℤ)-8=d by dsimp [k];omega] at chk
  let q := orbit a b d 5
  have bound5 (z : ℂ) (hz : z^3+a*z^2+b*z+d=0) : ‖value q z‖≤2 := by
    rw [←orbit_eval hz];exact bounded z hz 5 (by decide)
  obtain ⟨e2,e3⟩ := symmetric_eval q sm pr pd
  have tr := trace_eq q sm pr
  have bd := coeff_bounds (a:= -trace a b q) (b:=(symmetric a b d q).1) (d:= -(symmetric a b d q).2)
    (by simpa using tr.symm) e2 (by simpa using e3) (bound5 c hc) (bound5 s hs) (bound5 t ht)
  exact from_table hc (chk (passes_of_bound H 6 0 (by decide)) bd.2.1 (by simpa using bd.2.2))

private theorem test_of_repeat {c : ℂ} (rep : MandelQuadratic.repeats c) : conjugateTest c := by
  have ic := MandelQuadratic.integral_repeat rep
  intro z hz n _
  have src : aeval z (X^(3-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
  exact (MandelEscape.disk_criterion z).mp (MandelQuadratic.bounded_repeat (MandelQuadratic.other_repeat ic rep rfl src)) n

private theorem sufficient {c : ℂ} (h : listed c) : MandelQuadratic.repeats c := by
  have same {a b d : ℤ} {i j : ℕ} (root : c^3+a*c^2+b*c+d=0) (lt : i<j)
      (eq : orbit a b d i=orbit a b d j) : MandelQuadratic.repeats c := by
    refine ⟨i,j,lt,?_⟩
    rw [orbit_eval root,orbit_eval root,eq]
  rcases h with low|h|h|h
  · exact MandelQuadratic.simple_repeat _ low
  · exact same (a:=1) (b:= -1) (d:=1) (i:=3) (j:=5) (by norm_num;linear_combination h) (by decide) (by decide)
  · exact same (a:=2) (b:=1) (d:=1) (i:=0) (j:=3) (by norm_num;linear_combination h) (by decide) (by decide)
  · exact same (a:=2) (b:=2) (d:=2) (i:=3) (j:=4) (by norm_num;linear_combination h) (by decide) (by decide)

/-- Postcritically finite quadratic maps whose parameter has degree at most three. -/
theorem classification (c : ℂ) (deg : (minpoly ℚ c).natDegree ≤ 3) :
    (∃ i j : ℕ, i<j ∧ (fun z : ℂ => z^2+c)^[i] 0 = (fun z : ℂ => z^2+c)^[j] 0) ↔
    (c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I) ∨
    c^3+c^2-c+1=0 ∨ c^3+2*c^2+c+1=0 ∨ c^3+2*c^2+2*c+2=0 :=
  ⟨fun h => certified (MandelQuadratic.integral_repeat h) deg (test_of_repeat h), sufficient⟩

/-- Five steps on the conjugates decide postcritical finiteness in degree at most three. -/
theorem five_step_test {c : ℂ} (ic : IsIntegral ℤ c) (deg : (minpoly ℚ c).natDegree≤3) :
    (∃ i j : ℕ, i<j ∧ (fun z : ℂ => z^2+c)^[i] 0 = (fun z : ℂ => z^2+c)^[j] 0) ↔
    ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∀ n : ℕ, n≤5 → ‖(fun x : ℂ => x^2+z)^[n] 0‖≤2 :=
  ⟨test_of_repeat, fun h => sufficient (certified ic deg h)⟩

/-- Both nontrivial cube roots of unity stay in the escape disk through
time four and have squared norm thirteen at time five. -/
theorem cube_root_escape {z : ℂ} (hz : z^2+z+1=0) :
    (∀ n : ℕ, n≤4 → ‖(fun x : ℂ => x^2+z)^[n] 0‖≤2) ∧
      ‖(fun x : ℂ => x^2+z)^[5] 0‖^2=13 := by
  have rel : z^2=((-1:ℤ):ℂ)*z-(1:ℤ) := by norm_num;linear_combination hz
  have nz : z.im≠0 := by
    intro h
    have e : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [h])
    have r : z.re^2+z.re+1=0 := by exact_mod_cast (show (z.re:ℂ)^2+z.re+1=0 by rw [e];exact hz)
    nlinarith [sq_nonneg (2*z.re+1)]
  obtain ⟨tr,no⟩ := MandelQuadratic.trace_norm nz rel
  have eq (n : ℕ) : ‖(fun x : ℂ => x^2+z)^[n] 0‖^2 =
      (MandelQuadratic.form (-1) 1 (MandelQuadratic.orbit (-1) 1 n):ℝ) := by
    rw [MandelQuadratic.orbit_eval rel,←Complex.normSq_eq_norm_sq]
    exact MandelQuadratic.form_eq z _ _ tr no _
  constructor
  · intro n hn
    have tab : ∀ k : Fin 5, MandelQuadratic.form (-1) 1 (MandelQuadratic.orbit (-1) 1 k.val)≤4 := by decide
    have bd : (MandelQuadratic.form (-1) 1 (MandelQuadratic.orbit (-1) 1 n):ℝ)≤4 := by
      exact_mod_cast tab ⟨n,by omega⟩
    nlinarith [eq n,sq_nonneg (‖(fun x : ℂ => x^2+z)^[n] 0‖-2)]
  · rw [eq]
    exact_mod_cast (show MandelQuadratic.form (-1) 1 (MandelQuadratic.orbit (-1) 1 5)=13 by decide)

/-- The fifth iteration cannot be omitted, even when every conjugate is tested. -/
theorem four_steps_insufficient :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (minpoly ℚ c).natDegree≤2 ∧
      (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∀ n : ℕ, n≤4 → ‖(fun x : ℂ => x^2+z)^[n] 0‖≤2) ∧
      ¬ (∃ i j : ℕ, i<j ∧ (fun x : ℂ => x^2+c)^[i] 0=(fun x : ℂ => x^2+c)^[j] 0) := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  let c := (-1+v)/2
  have root : c^2+c+1=0 := by dsimp [c];linear_combination hv/4
  let Q : ℤ[X] := X^2+X+1
  have degree : Q.IsMonicOfDegree 2 := by
    have hx : (X:ℤ[X]).IsMonicOfDegree 1 := ⟨natDegree_X,monic_X⟩
    have h2 : (X^2:ℤ[X]).IsMonicOfDegree 2 := by simpa using hx.pow 2
    exact (h2.add_right (show (X:ℤ[X]).natDegree<2 by simp)).add_right (by simp)
  have evalQ (z : ℂ) : aeval z Q=z^2+z+1 := by simp [Q]
  have ev := (evalQ c).trans root
  have ic : IsIntegral ℤ c := ⟨Q,degree.monic,ev⟩
  have dv := minpoly.isIntegrallyClosed_dvd ic ev
  have deg : (minpoly ℚ c).natDegree≤2 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,←degree.natDegree_eq]
    exact natDegree_le_of_dvd dv degree.monic.ne_zero
  refine ⟨c,ic,deg,?_,?_⟩
  · intro z hz
    obtain ⟨T,hT⟩ := dv
    have eq : aeval z Q=0 := by rw [hT,map_mul,hz,zero_mul]
    exact (cube_root_escape ((evalQ z) ▸ eq)).1
  · intro rep
    have b : ‖(fun x : ℂ => x^2+c)^[5] 0‖ ≤ 2 :=
      (MandelEscape.disk_criterion c).mp (MandelQuadratic.bounded_repeat rep) 5
    nlinarith [(cube_root_escape root).2,norm_nonneg ((fun x : ℂ => x^2+c)^[5] 0),
      mul_nonneg (sub_nonneg.mpr b) (by positivity : 0≤2+‖(fun x : ℂ => x^2+c)^[5] 0‖)]
end MandelCubic

namespace MandelUniform
open Polynomial IntermediateField Function
open scoped Polynomial IntermediateField NNReal
private noncomputable abbrev K := algebraicClosure ℚ ℂ
private abbrev points (D : ℕ) := {x : K | IsIntegral ℤ x ∧ (minpoly ℤ x).natDegree ≤ D ∧
    ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖≤2}

/-- An explicit horizon for degree D obtained by counting algebraic integers
whose complex conjugates all lie in the closed disk of radius two. -/
private abbrev horizon (D : ℕ) := D * ∏ j : Fin (D+1), (2*(D.choose j*2^D)+1)

private theorem bounded_count (D : ℕ) : (points D).ncard≤horizon D := by
  classical
  let S := {p : ℤ[X] | p.natDegree≤D ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure≤(2:ℝ)^D}
  have fs : S.Finite := Polynomial.finite_mahlerMeasure_le D ((2:ℝ≥0)^D)
  have sub : points D ⊆ ⋃ p ∈ S, p.rootSet K := by
    simpa [points,S] using MandelDegree.polynomial_cover D 2
  have b := Set.ncard_le_ncard sub (fs.biUnion (fun p _=>p.rootSet_finite K))
  have cap : S.ncard≤∏ j : Fin (D+1), (2*(D.choose j*2^D)+1) := by
    have floor (j : Fin (D+1)) : ⌊(D.choose j:ℝ≥0)*(2:ℝ≥0)^D⌋₊=D.choose j*2^D := by
      rw [show (D.choose j:ℝ≥0)*2^D=((D.choose j*2^D:ℕ):ℝ≥0) by norm_cast,Nat.floor_natCast]
    simpa [S,floor] using Polynomial.card_mahlerMeasure_le_prod D ((2:ℝ≥0)^D)
  unfold horizon
  apply b.trans
  apply (fs.ncard_biUnion_le _).trans
  rw [finsum_mem_eq_finite_toFinset_sum _ fs]
  calc
    _ ≤ ∑ _p ∈ fs.toFinset, D := Finset.sum_le_sum fun p h=>
      (p.ncard_rootSet_le K).trans ((fs.mem_toFinset.mp h).1)
    _ = D * S.ncard := by simp [Set.ncard_eq_toFinset_card S fs,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left D cap

private theorem orbit_degree (a : K) (ic : IsIntegral ℤ a) (n : ℕ) :
    IsIntegral ℤ (MandelHouse.point a n) ∧
    (minpoly ℤ (MandelHouse.point a n)).natDegree≤(minpoly ℚ a).natDegree := by
  let L := ℚ⟮a⟯
  let y := MandelHouse.point a n
  have ints (i : ℕ) : IsIntegral ℤ (MandelHouse.point a i) := by
    induction i with
    | zero => exact isIntegral_zero
    | succ i ih => exact (ih.pow 2).add ic
  have mem (i : ℕ) : MandelHouse.point a i∈L := by
    induction i with
    | zero => exact L.zero_mem
    | succ i ih => exact L.add_mem (L.pow_mem ih 2) (mem_adjoin_simple_self ℚ a)
  have ia := ic.tower_top (A:=ℚ)
  letI : FiniteDimensional ℚ L := adjoin.finiteDimensional ia
  let v : L := ⟨y,mem n⟩
  have eq : minpoly ℚ y=minpoly ℚ v := (minpoly.algHom_eq L.val L.val.injective v)
  refine ⟨ints n,?_⟩
  rw [←(minpoly.monic (ints n)).natDegree_map (algebraMap ℤ ℚ),
    ←minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (ints n)]
  change (minpoly ℚ y).natDegree≤_
  rw [eq,←adjoin.finrank ia]
  exact minpoly.natDegree_le _

private theorem collision (D : ℕ) (a : K) (ic : IsIntegral ℤ a) (deg : (minpoly ℚ a).natDegree≤D)
    (bound : ∀ n : ℕ,n≤horizon D → ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (MandelHouse.point a n)‖≤2) :
    ∃ i j : ℕ,i<j ∧ j≤horizon D ∧ MandelHouse.point a i=MandelHouse.point a j := by
  classical
  letI := (MandelDegree.finite_degree D 2).fintype
  let f (i : Fin (horizon D+1)) : points D :=
    ⟨MandelHouse.point a i,(orbit_degree a ic i).1,((orbit_degree a ic i).2.trans deg),
      bound i (by omega)⟩
  have small : Fintype.card (points D)<Fintype.card (Fin (horizon D+1)) := by
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Nat.lt_succ_of_le (bounded_count D)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  have eq' : MandelHouse.point a i=MandelHouse.point a j := congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,eq'⟩
  · exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,eq'.symm⟩

/-- The finite test for all algebraic degrees needs only the final iterate
of each conjugate. A successful test gives a repetition by that same time. -/
theorem terminal_test {c : ℂ} (ic : IsIntegral ℤ c) {D : ℕ} (deg : (minpoly ℚ c).natDegree≤D) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ => x^2+z)^[horizon D] 0‖≤2) ↔
    ∃ i j : ℕ, i<j ∧ j≤horizon D ∧
      (fun x : ℂ => x^2+c)^[i] 0=(fun x : ℂ => x^2+c)^[j] 0 := by
  constructor
  · intro last
    let a : K := ⟨c,mem_algebraicClosure_iff.mpr ((ic.tower_top (A:=ℚ)).isAlgebraic)⟩
    let inc := (algebraicClosure ℚ ℂ).val
    have ia : IsIntegral ℤ a := (isIntegral_algHom_iff (inc.restrictScalars ℤ) inc.injective).mp ic
    have rat : minpoly ℚ c=minpoly ℚ a := minpoly.algHom_eq inc inc.injective a
    have integ : minpoly ℤ c=minpoly ℤ a := minpoly.algHom_eq (inc.restrictScalars ℤ) inc.injective a
    have bound (n : ℕ) (hn : n≤horizon D) (σ : K →ₐ[ℚ] ℂ) : ‖σ (MandelHouse.point a n)‖≤2 := by
      have hz : aeval (σ a) (minpoly ℤ c)=0 := by
        rw [integ,show σ a=(σ.restrictScalars ℤ) a from rfl,aeval_algHom_apply,minpoly.aeval,map_zero]
      change ‖σ.toRingHom (MandelHouse.point a n)‖≤2
      rw [MandelHouse.point_map σ.toRingHom,MandelHouse.point_iter]
      rcases hk : horizon D with _|k
      · have e : n=0 := by omega
        simp [e]
      · have endpt := last (σ a) hz
        rw [hk] at endpt
        have slice := (MandelEscape.mem_slice_iff (σ a) 0 0 k).mpr (by simpa [MandelEscape.crit] using endpt)
        have h := slice (⟨n,by omega⟩ : Fin (k+2))
        simpa [MandelEscape.crit] using h
    obtain ⟨i,j,h,jb,eq⟩ := collision D a ia (rat ▸ deg) bound
    refine ⟨i,j,h,jb,?_⟩
    simpa only [MandelHouse.point_map,MandelHouse.point_iter,show inc.toRingHom a=c from rfl] using congrArg inc.toRingHom eq
  · rintro ⟨i,j,lt,_,eq⟩ z hz
    have src : aeval z (X^(0-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
    exact (MandelEscape.disk_criterion z).mp (MandelQuadratic.bounded_repeat
      (MandelQuadratic.other_repeat ic ⟨i,j,lt,eq⟩ rfl src)) _

/-- A bounded-degree integral parameter is postcritically finite exactly
when every conjugate passes the terminal escape test. -/
theorem finite_orbit_iff {c : ℂ} (ic : IsIntegral ℤ c) {D : ℕ} (deg : (minpoly ℚ c).natDegree≤D) :
    (∃ i j : ℕ, i<j ∧ (fun x : ℂ => x^2+c)^[i] 0=(fun x : ℂ => x^2+c)^[j] 0) ↔
    ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ => x^2+z)^[horizon D] 0‖≤2 := by
  constructor
  · intro rep z hz
    have src : aeval z (X^(0-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
    exact (MandelEscape.disk_criterion z).mp
      (MandelQuadratic.bounded_repeat (MandelQuadratic.other_repeat ic rep rfl src)) _
  · intro ht
    obtain ⟨i,j,h,_,e⟩ := (terminal_test ic deg).mp ht
    exact ⟨i,j,h,e⟩
/-- One equality of explicit iterates detects every postcritically finite
parameter of bounded degree, without requiring its integrality as input. -/
theorem single_equation {c : ℂ} {D : ℕ} (deg : (minpoly ℚ c).natDegree≤D) :
    (∃ i j : ℕ, i<j ∧ (fun x : ℂ => x^2+c)^[i] 0=(fun x : ℂ => x^2+c)^[j] 0) ↔
    (fun x : ℂ => x^2+c)^[(horizon D).factorial+horizon D] 0 =
      (fun x : ℂ => x^2+c)^[horizon D] 0 := by
  let B := horizon D
  let f := fun x : ℂ=>x^2+c
  constructor
  · intro rep
    have ic := MandelQuadratic.integral_repeat rep
    obtain ⟨i,j,lt,le,eq⟩ := (terminal_test ic deg).mp ((finite_orbit_iff ic deg).mp rep)
    have per : IsPeriodicPt f (j-i) (f^[i] 0) := by
      change f^[j-i] (f^[i] 0)=f^[i] 0
      rw [←iterate_add_apply,Nat.sub_add_cancel lt.le]
      exact eq.symm
    have long := (per.trans_dvd (Nat.dvd_factorial (by omega) (show j-i≤B by dsimp [B];omega))).apply_iterate (B-i)
    change f^[(B.factorial)+B] 0=f^[B] 0
    rw [iterate_add_apply]
    have hi : i≤B := lt.le.trans le
    rwa [←iterate_add_apply,Nat.sub_add_cancel hi] at long
  · intro eq
    exact ⟨B,B.factorial+B,by have := Nat.factorial_pos B;omega,eq.symm⟩
/-- For each degree bound, a single monic integer polynomial cuts out the
postcritically finite locus among all parameters of that degree or less. -/
theorem polynomial_test (D : ℕ) : ∃ P : ℤ[X],
    P.IsMonicOfDegree (2^((horizon D).factorial+horizon D-1)) ∧
    ∀ c : ℂ, (minpoly ℚ c).natDegree≤D →
      ((∃ i j : ℕ, i<j ∧ (fun x : ℂ => x^2+c)^[i] 0=(fun x : ℂ => x^2+c)^[j] 0) ↔ aeval c P=0) := by
  let B := horizon D
  let m := B.factorial+B-1
  have pos := Nat.factorial_pos B
  have e : m+1=B.factorial+B := by dsimp [m];omega
  refine ⟨MandelQuadratic.critPoly (m+1)-MandelQuadratic.critPoly B,
    (MandelQuadratic.poly_degree m).sub ?_,?_⟩
  · rcases h : B with _|k
    · simp [MandelQuadratic.critPoly]
    · rw [(MandelQuadratic.poly_degree k).natDegree_eq]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  · intro c deg
    rw [map_sub,MandelQuadratic.poly_eval,MandelQuadratic.poly_eval,sub_eq_zero,e]
    exact single_equation deg
end MandelUniform

namespace MandelTotallyReal
open Polynomial Function IntermediateField
open scoped Polynomial IntermediateField NumberField

private abbrev realConjugates (c : ℂ) := ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∃ r : ℝ,z=(r:ℂ)
private abbrev certificate {R : Type*} [CommRing R] (x : R) := x^3*(x+1)^2*(x+2)

private theorem small_value {r : ℝ} (lo : -2≤r) (hi : r≤27/50) : |certificate r|<1 := by
  by_cases neg : r≤0
  · let u := (r+1)^2
    have u0 : 0≤u := sq_nonneg _
    have u1 : u≤1 := by dsimp [u];nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (by linarith : 0≤r+2)]
    have q : 0≤u*(1-u) := mul_nonneg u0 (by linarith)
    have bound : u*(1-u)≤1/4 := by nlinarith [sq_nonneg (u-1/2)]
    have id : certificate r= -(r^2*(u*(1-u))) := by dsimp [certificate,u];ring
    rw [id,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) q)]
    rcases eq_or_lt_of_le lo with h|h
    · rw [←h];norm_num [u,←h]
    · have sq : r^2<4 := by nlinarith [mul_pos (by linarith : 0<r+2) (by linarith : 0<2-r)]
      nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr bound)]
  · have r0 : 0≤r := by linarith
    rw [abs_of_nonneg (show 0≤certificate r by dsimp [certificate];positivity)]
    calc
      _ ≤ (27/50:ℝ)^3*(27/50+1)^2*(27/50+2) := by unfold certificate;gcongr
      _ < 1 := by norm_num

private theorem real_bounds {r : ℝ} (last : ‖(fun x : ℂ=>x^2+(r:ℂ))^[4] 0‖≤2) :
    -2≤r ∧ r≤27/50 := by
  have slice := (MandelEscape.mem_slice_iff (r:ℂ) 0 0 3).mpr (by simpa [MandelEscape.crit] using last)
  have first := slice (⟨1,by decide⟩ : Fin 5)
  have ab : |r|≤2 := by simpa [MandelEscape.crit,Real.norm_eq_abs] using first
  refine ⟨(abs_le.mp ab).1,?_⟩
  by_contra! large
  have rr : 0≤r := by linarith
  have hmono (n : ℕ) : (fun x:ℝ=>x^2+27/50)^[n] 0≤(fun x:ℝ=>x^2+r)^[n] 0 ∧
      0≤(fun x:ℝ=>x^2+27/50)^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact ⟨add_le_add (pow_le_pow_left₀ ih.2 ih.1 2) large.le,by positivity⟩
  have last' : |(fun x:ℝ=>x^2+r)^[4] 0|≤2 := by
    have m := MandelHouse.point_map Complex.ofRealHom r 4
    change ((MandelHouse.point r 4:ℝ):ℂ)=MandelHouse.point (r:ℂ) 4 at m
    rw [←MandelHouse.point_iter,←m,Complex.norm_real,Real.norm_eq_abs] at last
    simpa [MandelHouse.point,Function.iterate_succ_apply',Real.norm_eq_abs] using last
  have h := (hmono 4).1.trans (le_abs_self _)
  have e : (2:ℝ)<(fun x:ℝ=>x^2+27/50)^[4] 0 := by norm_num [iterate_succ_apply']
  linarith

/-- An integer polynomial that is strictly smaller than one in modulus at
every conjugate of an algebraic integer must vanish there. -/
theorem small_conjugates {c : ℂ} (ic : IsIntegral ℤ c) (F : ℤ[X])
    (h : ∀ z : ℂ,aeval z (minpoly ℤ c)=0 → ‖aeval z F‖<1) : aeval c F=0 := by
  let K := ℚ⟮c⟯
  letI : FiniteDimensional ℚ K := adjoin.finiteDimensional (ic.tower_top (A:=ℚ))
  letI : NumberField K := {}
  let a : K := ⟨c,mem_adjoin_simple_self ℚ c⟩
  let inc := K.val.restrictScalars ℤ
  have ia : IsIntegral ℤ a := (isIntegral_algHom_iff inc inc.injective).mp ic
  let aO : NumberField.RingOfIntegers K := ⟨a,ia⟩
  let b := aeval aO F
  have val : (b:K)=aeval a F := by
    let incl := (integralClosure ℤ K).val
    exact (aeval_algHom_apply incl aO F).symm
  have zero : b=0 := by
    by_contra non
    obtain ⟨σ,big⟩ := NumberField.exists_conjugate_one_le_norm non
    let φ := σ.toRatAlgHom.restrictScalars ℤ
    have poly : minpoly ℤ c=minpoly ℤ a := minpoly.algHom_eq inc inc.injective a
    have root : aeval (σ a) (minpoly ℤ c)=0 := by
      rw [poly,show σ a=φ a from rfl,aeval_algHom_apply,minpoly.aeval,map_zero]
    have small := h (σ a) root
    change ‖aeval (φ a) F‖<1 at small
    rw [aeval_algHom_apply] at small
    rw [val] at big
    exact small.not_ge big
  have az : aeval a F=0 := val.symm.trans (congrArg Subtype.val zero)
  change aeval (inc a) F=0
  rw [aeval_algHom_apply,az,map_zero]

/-- No algebraic integers other than 0, −1 and −2 have all conjugates
in the real interval [−2, 27/50]. An integral auxiliary polynomial is
strictly smaller than one there in absolute value. -/
theorem interval_integers {c : ℂ} (ic : IsIntegral ℤ c)
    (bound : ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∃ r : ℝ, z=(r:ℂ) ∧ -2≤r ∧ r≤27/50) :
    c=0 ∨ c= -1 ∨ c= -2 := by
  let F : ℤ[X] := X^3*(X+1)^2*(X+2)
  have eval (z : ℂ) : aeval z F=certificate z := by simp only [F,certificate,map_mul,map_pow,map_add,aeval_X,map_one,map_ofNat]
  have z : certificate c=0 := by
    rw [←eval]
    apply small_conjugates ic
    intro z hz
    obtain ⟨r,rfl,lo,hi⟩ := bound z hz
    rw [eval,show certificate (r:ℂ)=((certificate r:ℝ):ℂ) by dsimp [certificate];push_cast;rfl,
      Complex.norm_real,Real.norm_eq_abs]
    exact small_value lo hi
  rcases mul_eq_zero.mp z with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (by simpa using h)
    · have e : c+1=0 := by simpa using h
      right;left;linear_combination e
  · right;right;linear_combination h

/-- For totally real algebraic integers, the fourth critical iterate of each
conjugate decides postcritical finiteness, in every algebraic degree. -/
theorem four_step_test {c : ℂ} (ic : IsIntegral ℤ c) (real : realConjugates c) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ=>x^2+z)^[4] 0‖≤2) ↔ c=0 ∨ c= -1 ∨ c= -2 := by
  constructor
  · intro last
    apply interval_integers ic
    intro z hz
    obtain ⟨r,rfl⟩ := real z hz
    exact ⟨r,rfl,real_bounds (last _ hz)⟩
  · intro h z hz
    have rep := MandelQuadratic.simple_repeat c (h.imp_right (fun h=>h.imp_right Or.inl))
    have src : aeval z (X^(0-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
    exact (MandelEscape.disk_criterion z).mp
      (MandelQuadratic.bounded_repeat (MandelQuadratic.other_repeat ic rep rfl src)) 4

/-- The complete list of totally real postcritically finite parameters. -/
theorem classification {c : ℂ} (real : realConjugates c) :
    (∃ i j : ℕ,i<j ∧ (fun z : ℂ=>z^2+c)^[i] 0=(fun z : ℂ=>z^2+c)^[j] 0) ↔ c=0 ∨ c= -1 ∨ c= -2 := by
  constructor
  · intro rep
    have ic := MandelQuadratic.integral_repeat rep
    apply (four_step_test ic real).mp
    intro z hz
    have src : aeval z (X^(0-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
    exact (MandelEscape.disk_criterion z).mp
      (MandelQuadratic.bounded_repeat (MandelQuadratic.other_repeat ic rep rfl src)) 4
  · intro h
    exact MandelQuadratic.simple_repeat c (h.imp_right (fun h=>h.imp_right Or.inl))

/-- The positive root of X²+X−1 and its other real conjugate both pass
three steps, although the positive root has infinite critical orbit. -/
theorem three_steps_insufficient : ∃ c : ℂ, IsIntegral ℤ c ∧ realConjugates c ∧
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∀ j : ℕ,j≤3 → ‖(fun x : ℂ=>x^2+z)^[j] 0‖≤2) ∧
    ¬(∃ i j : ℕ,i<j ∧ (fun x : ℂ=>x^2+c)^[i] 0=(fun x : ℂ=>x^2+c)^[j] 0) := by
  let a : ℝ := (Real.sqrt 5-1)/2
  let b : ℝ := (-Real.sqrt 5-1)/2
  have sq : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
  have ab : a+b= -1 := by dsimp [a,b];ring
  have prod : a*b= -1 := by dsimp [a,b];nlinarith
  have ap : 0<a := by dsimp [a];nlinarith [Real.sqrt_nonneg 5]
  have bounds : -2≤a ∧ a≤1 ∧ -2≤b ∧ b≤1 := by dsimp [a,b];constructor <;> (repeat' constructor) <;> nlinarith [Real.sqrt_nonneg 5]
  let Q : ℤ[X] := X^2+X-1
  have mono : Q.Monic := by
    have hx : (X:ℤ[X]).IsMonicOfDegree 1 := ⟨natDegree_X,monic_X⟩
    have h2 : (X^2:ℤ[X]).IsMonicOfDegree 2 := by simpa using hx.pow 2
    exact ((h2.add_right (show (X:ℤ[X]).natDegree<2 by simp)).sub (by simp)).monic
  have ev (z : ℂ) : aeval z Q=(z-(a:ℂ))*(z-(b:ℂ)) := by
    have sm : (a:ℂ)+(b:ℂ)= -1 := by exact_mod_cast ab
    have pd : (a:ℂ)*(b:ℂ)= -1 := by exact_mod_cast prod
    simp [Q];linear_combination z*sm-pd
  have root : aeval (a:ℂ) Q=0 := by simp [ev]
  have ic : IsIntegral ℤ (a:ℂ) := ⟨Q,mono,root⟩
  obtain ⟨T,eq⟩ := minpoly.isIntegrallyClosed_dvd ic root
  have which (z : ℂ) (hz : aeval z (minpoly ℤ (a:ℂ))=0) :
      ∃ r : ℝ,z=(r:ℂ) ∧ -2≤r ∧ r≤1 ∧ z^2+z=1 := by
    have rz : aeval z Q=0 := by rw [eq,map_mul,hz,zero_mul]
    have poly : z^2+z=1 := by simpa [Q,sub_eq_zero] using rz
    rw [ev,mul_eq_zero] at rz
    rcases rz with h|h
    · exact ⟨a,sub_eq_zero.mp h,bounds.1,bounds.2.1,poly⟩
    · exact ⟨b,sub_eq_zero.mp h,bounds.2.2.1,bounds.2.2.2,poly⟩
  have reals : realConjugates (a:ℂ) := by
    intro z hz
    obtain ⟨r,hr,_⟩ := which z hz
    exact ⟨r,hr⟩
  refine ⟨a,ic,reals,?_,?_⟩
  · intro z hz j hj
    obtain ⟨r,rfl,lo,hi,poly⟩ := which z hz
    have realpoly : r^2+r=1 := by exact_mod_cast poly
    have u : |r|≤2 := abs_le.mpr ⟨lo,by linarith⟩
    have v : |1+r|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have normAdd : ‖(1:ℂ)+(r:ℂ)‖≤2 := by
      rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs];exact v
    interval_cases j <;> simp [iterate_succ_apply',poly,Real.norm_eq_abs,u,normAdd]
  · intro rep
    rcases (classification reals).mp rep with h|h|h
    · have : a=0 := by exact_mod_cast h
      linarith
    · have : a= -1 := by exact_mod_cast h
      linarith
    · have : a= -2 := by exact_mod_cast h
      linarith
end MandelTotallyReal

namespace MandelAxes
open Polynomial Function Complex ComplexConjugate

private abbrev imagConjugates (c : ℂ) := ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → z.re=0
private abbrev axes (c : ℂ) := ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → z.re=0 ∨ z.im=0

/-- The second disk test on the imaginary axis already makes the auxiliary
polynomial X(X²+1) strictly smaller than one. -/
private theorem imag_small {z : ℂ} (hz : z.re=0) (bound : ‖z^2+z‖≤2) : ‖z*(z^2+1)‖<1 := by
  let a := z.im^2
  have a0 : 0≤a := sq_nonneg _
  have first : ‖z^2+z‖^2=a^2+a := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two,Complex.mul_re,Complex.mul_im,hz,a] <;> ring
  have second : ‖z*(z^2+1)‖^2=a*(a-1)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two,Complex.mul_re,Complex.mul_im,hz,a] <;> ring
  have upper : a<8/5 := by
    by_contra! ge
    have sq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤8/5) ge
    nlinarith [mul_self_le_mul_self (norm_nonneg _) bound]
  have m : a*(a-1)^2<1 := by
    rcases lt_or_ge a 1 with lt|ge
    · have b : (a-1)^2≤1 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos a0 (by linarith : a-2≤0)]
      exact (mul_le_mul_of_nonneg_left b a0).trans_lt (by simpa using lt)
    · have b := mul_self_le_mul_self (by linarith : 0≤a-1) (by linarith : a-1≤3/5)
      have e := mul_le_mul b upper.le a0 (by norm_num)
      nlinarith
  nlinarith [norm_nonneg (z*(z^2+1)),sq_nonneg (‖z*(z^2+1)‖-1)]

private theorem roots_of_small {c : ℂ} (ic : IsIntegral ℤ c)
    (h : ∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖z*(z^2+1)‖<1) : c=0 ∨ c=I ∨ c= -I := by
  let F : ℤ[X] := X*(X^2+1)
  have v := MandelTotallyReal.small_conjugates ic F (by simpa [F] using h)
  have eq : c*(c^2+1)=0 := by simpa [F] using v
  rcases mul_eq_zero.mp eq with z|s
  · exact Or.inl z
  · right;apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [I_sq];linear_combination s

private theorem repeat_of_imaginary {c : ℂ} (h : c=0 ∨ c=I ∨ c= -I) : MandelQuadratic.repeats c :=
  MandelQuadratic.simple_repeat c (h.imp_right fun z=>Or.inr (Or.inr z))

private theorem conjugate_disk {c z : ℂ} (ic : IsIntegral ℤ c) (rep : MandelQuadratic.repeats c)
    (hz : aeval z (minpoly ℤ c)=0) (n : ℕ) : ‖(fun x : ℂ=>x^2+z)^[n] 0‖≤2 := by
  have src : aeval z (X^(0-(minpoly ℤ c).natDegree)*minpoly ℤ c)=0 := by simp [hz]
  exact (MandelEscape.disk_criterion z).mp
    (MandelQuadratic.bounded_repeat (MandelQuadratic.other_repeat ic rep rfl src)) n

/-- With purely imaginary conjugates, degree is unrestricted and the second
iterate alone decides finiteness. The exact list is 0, i and −i. -/
theorem two_step_test {c : ℂ} (ic : IsIntegral ℤ c) (imag : imagConjugates c) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖z^2+z‖≤2) ↔ c=0 ∨ c=I ∨ c= -I := by
  refine ⟨fun h=>roots_of_small ic fun z hz=>imag_small (imag z hz) (h z hz),?_⟩
  intro h z hz
  simpa [iterate_succ_apply'] using conjugate_disk ic (repeat_of_imaginary h) hz 2

private theorem conjugate_neg {c : ℂ} (ic : IsIntegral ℤ c) {u : ℂ}
    (root : aeval u (minpoly ℤ c)=0) (im : u.re=0) :
    ∀ z : ℂ,aeval z (minpoly ℤ c)=0 → aeval (-z) (minpoly ℤ c)=0 := by
  have test (w : ℂ) : IsConjRoot ℚ c w ↔ aeval w (minpoly ℤ c)=0 := by
    rw [isConjRoot_iff_aeval_eq_zero (ic.tower_top (A:=ℚ)),minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,
      aeval_map_algebraMap]
  have neg : conj u= -u := by apply Complex.ext <;> simp [im]
  have same : IsConjRoot ℚ u (-u) := neg ▸ isConjRoot_of_algEquiv u (Complex.conjAe.restrictScalars ℚ)
  intro z hz
  have uc := (test u).2 root
  exact (test _).mp ((uc.trans same).trans ((uc.symm.trans ((test z).2 hz)).neg))

private theorem terminal {z : ℂ} {j : ℕ} (le : j≤4) (bound : ‖(fun x : ℂ=>x^2+z)^[4] 0‖≤2) :
    ‖(fun x : ℂ=>x^2+z)^[j] 0‖≤2 := by
  have s := (MandelEscape.mem_slice_iff z 0 0 3).mpr (by simpa [MandelEscape.crit] using bound)
  simpa [MandelEscape.crit] using s (⟨j,by omega⟩ : Fin 5)

/-- If every conjugate lies on the real or imaginary axis, the fourth
iterate detects exactly five parameters, even when both axes occur. -/
theorem four_step_test {c : ℂ} (ic : IsIntegral ℤ c) (axis : axes c) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ=>x^2+z)^[4] 0‖≤2) ↔
    c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I := by
  constructor
  · intro bound
    by_cases all : MandelTotallyReal.realConjugates c
    · exact ((MandelTotallyReal.four_step_test ic all).mp bound).imp_right fun h=>h.imp_right Or.inl
    · have imag : ∃ z : ℂ,aeval z (minpoly ℤ c)=0 ∧ z.re=0 := by
        by_contra! h
        apply all
        intro z hz
        exact ⟨z.re,by apply Complex.ext <;> simp [(axis z hz).resolve_left (h z hz)]⟩
      obtain ⟨u,hu,ui⟩ := imag
      have neg := conjugate_neg ic hu ui
      apply Or.imp_right (fun h=>Or.inr (Or.inr h))
      apply roots_of_small ic
      intro z hz
      rcases axis z hz with imag|real
      · apply imag_small imag
        simpa [iterate_succ_apply'] using terminal (j:=2) (by decide) (bound z hz)
      · have rz : z=(z.re:ℂ) := by apply Complex.ext <;> simp [real]
        let r := z.re
        have pos := (MandelTotallyReal.real_bounds (rz ▸ bound z hz)).2
        have v := bound (-z) (neg z hz)
        rw [rz,←Complex.ofReal_neg] at v
        have low := (MandelTotallyReal.real_bounds v).2
        have small : |z.re|≤27/50 := abs_le.mpr ⟨by linarith,pos⟩
        have mag : ‖z‖≤27/50 := by
          calc
            _ = ‖(z.re:ℂ)‖ := congrArg norm rz
            _ ≤ _ := by simpa [Real.norm_eq_abs] using small
        calc
          ‖z*(z^2+1)‖ = ‖z‖*‖z^2+1‖ := norm_mul _ _
          _ ≤ ‖z‖*(‖z^2‖+‖(1:ℂ)‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
          _ ≤ (27/50)*( (27/50)^2+1) := by rw [norm_pow,norm_one];gcongr
          _ < 1 := by norm_num
  · intro h z hz
    exact conjugate_disk ic (MandelQuadratic.simple_repeat c h) hz 4

theorem classification {c : ℂ} (axis : axes c) :
    (∃ i j : ℕ,i<j ∧ (fun z : ℂ=>z^2+c)^[i] 0=(fun z : ℂ=>z^2+c)^[j] 0) ↔
    c=0 ∨ c= -1 ∨ c= -2 ∨ c=I ∨ c= -I := by
  constructor
  · intro rep
    have ic := MandelQuadratic.integral_repeat rep
    exact (four_step_test ic axis).mp fun _ hz=>conjugate_disk ic rep hz 4
  · exact MandelQuadratic.simple_repeat c
/-- Both conjugates of i√2 pass the first disk test, but its critical
orbit is infinite. Thus the two-step test on this axis is optimal. -/
theorem one_step_insufficient : ∃ c : ℂ, IsIntegral ℤ c ∧ imagConjugates c ∧
    (∀ z : ℂ,aeval z (minpoly ℤ c)=0 → ‖z‖≤2) ∧ ¬MandelQuadratic.repeats c := by
  let c : ℂ := (Real.sqrt 2:ℂ)*I
  have hc : c^2= -2 := by
    have eq : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    dsimp [c];rw [mul_pow,I_sq,eq];ring
  let Q : ℤ[X] := X^2+2
  have mono : Q.Monic := by
    have hx : (X:ℤ[X]).IsMonicOfDegree 1 := ⟨natDegree_X,monic_X⟩
    have h2 : (X^2:ℤ[X]).IsMonicOfDegree 2 := by simpa using hx.pow 2
    exact (h2.add_right (by norm_num)).monic
  have root : aeval c Q=0 := by simp [Q,hc,map_ofNat]
  have ic : IsIntegral ℤ c := ⟨Q,mono,root⟩
  obtain ⟨T,et⟩ := minpoly.isIntegrallyClosed_dvd ic root
  have which (z : ℂ) (hz : aeval z (minpoly ℤ c)=0) : z=c ∨ z= -c := by
    have v : aeval z Q=0 := by rw [et,map_mul,hz,zero_mul]
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hc];simp [Q,map_ofNat] at v;linear_combination v
  have imag : imagConjugates c := by
    intro z hz
    rcases which z hz with h|h <;> simp [h,c]
  refine ⟨c,ic,imag,?_,?_⟩
  · intro z hz
    have norm := congrArg norm hc
    have nn : ‖c‖^2=2 := by simpa using norm
    have small : ‖c‖≤2 := by nlinarith [norm_nonneg c]
    rcases which z hz with h|h <;> simpa only [h,norm_neg] using small
  · intro rep
    have test (z : ℂ) (hz : aeval z (minpoly ℤ c)=0) : ‖z^2+z‖≤2 := by
      simpa [iterate_succ_apply'] using conjugate_disk ic rep hz 2
    rcases (two_step_test ic imag).mp test with h|h|h <;> rw [h] at hc <;> norm_num [I_sq] at hc
end MandelAxes

namespace MandelUnity
open Polynomial Function Complex IntermediateField
open scoped IntermediateField NumberField

private theorem norm_third {z : ℂ} (unit : ‖z‖=1) :
    ‖(z^2+z)^2+z‖^2=1+4*z.re+12*z.re^2+8*z.re^3 := by
  let v := (z^2+z)^2+z
  have fac : v=z*(z*(z+1)^2+1) := by dsimp [v];ring
  have circle : z.re*z.re+z.im*z.im=1 := by
    simpa [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,unit]
  have identity : ‖v‖^2=1+4*z.re+12*z.re^2+8*z.re^3 := by
    rw [fac,norm_mul,unit,one_mul,Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,add_zero]
    linear_combination (z.im^4+z.im^2*(2*z.re^2+4*z.re+3)+z.re^4+4*z.re^3+7*z.re^2+2*z.re)*circle
  exact identity

private theorem arc_escape {z : ℂ} (unit : ‖z‖=1) (arc : 3/10≤z.re) :
    2<‖(fun x : ℂ=>x^2+z)^[4] 0‖ := by
  let v := (z^2+z)^2+z
  have identity := norm_third unit
  change ‖v‖^2=_ at identity
  have pos : 0≤z.re := by linarith
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/10) arc
  have big : 3<‖v‖^2 := by nlinarith [pow_nonneg pos 3]
  have h := norm_sub_le (v^2+z) z
  rw [add_sub_cancel_right,norm_pow,unit] at h
  have e : 2<‖v^2+z‖ := by linarith
  simpa [v,iterate_succ_apply'] using e

private theorem principal_arc {n : ℕ} (hn : 5≤n) :
    3/10≤(exp (2*Real.pi*I/n)).re := by
  have h5 : (5:ℝ)≤n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := by linarith
  have e : 2*(Real.pi:ℂ)*I/n=((2*Real.pi/(n:ℝ):ℝ):ℂ)*I := by push_cast;ring
  rw [e,exp_ofReal_mul_I_re]
  have le : 2*Real.pi/(n:ℝ)≤2*Real.pi/5 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h5
  have cos_bound := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤2*Real.pi/(n:ℝ))
    (by linarith [Real.pi_pos] : 2*Real.pi/5≤Real.pi) le
  apply le_trans _ cos_bound
  rw [show 2*Real.pi/5=2*(Real.pi/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have lo : 11/5≤Real.sqrt 5 := by
    by_contra! lt
    nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg 5) lt]
  nlinarith

private theorem listed_repeat {c : ℂ} (h : c= -1 ∨ c=I ∨ c= -I) : MandelQuadratic.repeats c :=
  MandelQuadratic.simple_repeat c (Or.inr (h.imp_right Or.inr))

private theorem primitive_conjugate {c z : ℂ} {n : ℕ} (hn : 0<n)
    (hc : IsPrimitiveRoot c n) (hz : IsPrimitiveRoot z n) : aeval z (minpoly ℤ c)=0 := by
  rw [←cyclotomic_eq_minpoly hc hn,cyclotomic_eq_minpoly hz hn,minpoly.aeval]

private theorem cube_relation {c z : ℂ} (hc : IsPrimitiveRoot c 3)
    (hz : aeval z (minpoly ℤ c)=0) : z^2+z+1=0 := by
  rw [←cyclotomic_eq_minpoly hc (by decide),cyclotomic_three] at hz
  simpa using hz

private abbrev iter (z : ℂ) (k : ℕ) := (fun x : ℂ=>x^2+z)^[k] 0

private theorem prim_of_root {c z : ℂ} {n : ℕ} (hn : 0<n) (hc : IsPrimitiveRoot c n)
    (root : aeval z (minpoly ℤ c)=0) : IsPrimitiveRoot z n := by
  rw [←cyclotomic_eq_minpoly hc hn] at root
  apply (isRoot_cyclotomic_iff_charZero hn).mp
  simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using root

private theorem passes_earlier {z : ℂ} {j m : ℕ} (le : j ≤ (m + 1)) (b : ‖iter z (m+1)‖≤2) :
    ‖iter z j‖≤2 := by
  have s := (MandelEscape.mem_slice_iff z 0 0 m).mpr (by simpa [MandelEscape.crit,iter] using b)
  simpa [MandelEscape.crit,iter] using s (⟨j,by omega⟩ : Fin (m+2))

private theorem two_pass {z : ℂ} (one : ‖z‖=1) : ‖iter z 2‖≤2 := by
  have h := norm_add_le (z^2) z
  norm_num [iter,iterate_succ_apply',norm_pow,one] at h ⊢
  exact h

private theorem fifth_three_pass {z : ℂ} (prim : IsPrimitiveRoot z 5) : ‖iter z 3‖≤2 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have root := prim.isRoot_cyclotomic (by decide : 0<5)
  have rel : 1+z+z^2+z^3+z^4=0 := by
    simpa [IsRoot.def,cyclotomic_prime,Finset.sum_range_succ] using root
  have form : iter z 3=z^3-1 := by
    simp only [iter,iterate_succ_apply',iterate_zero_apply,id_eq,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_add]
    linear_combination rel
  rw [form]
  calc
    _ ≤ ‖z^3‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow,prim.norm'_eq_one (by decide),norm_one];norm_num

private theorem half_arc_three {z : ℂ} (one : ‖z‖=1) (half : 1/2≤z.re) : 2<‖iter z 3‖ := by
  have eq := norm_third one
  have ge := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) half
  change 2<‖(fun x : ℂ=>x^2+z)^[3] 0‖
  simp [iterate_succ_apply']
  by_contra! b
  nlinarith [mul_self_le_mul_self (norm_nonneg _) b,pow_nonneg (by linarith : 0≤z.re) 3]

private theorem principal_half {n : ℕ} (hn : 6≤n) : 1/2≤(exp (2*Real.pi*I/n)).re := by
  have h6 : (6:ℝ)≤n := by exact_mod_cast hn
  have e : 2*(Real.pi:ℂ)*I/n=((2*Real.pi/(n:ℝ):ℝ):ℂ)*I := by push_cast;ring
  rw [e,exp_ofReal_mul_I_re,←Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  calc
    _ ≤ 2*Real.pi/6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h6
    _ = Real.pi/3 := by ring

/-- The first index for which some conjugate leaves the radius-two disk
is 5 at order 3, 4 at order 5, and 3 at every other escaping order. -/
theorem first_escape_by_order {c : ℂ} {n : ℕ} (hn : 0<n) (hc : IsPrimitiveRoot c n)
    (h2 : n≠2) (h4 : n≠4) :
    let k := if n=3 then 5 else if n=5 then 4 else 3
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∀ j : ℕ,j<k → ‖iter z j‖≤2) ∧
      ∃ z : ℂ, aeval z (minpoly ℤ c)=0 ∧ 2<‖iter z k‖ := by
  by_cases h3 : n=3
  · subst n
    simp only [if_true]
    constructor
    · intro z hz j hj
      exact (MandelCubic.cube_root_escape (cube_relation hc hz)).1 j (by omega)
    · refine ⟨c,minpoly.aeval ℤ c,?_⟩
      have sq := (MandelCubic.cube_root_escape (cube_relation hc (minpoly.aeval ℤ c))).2
      by_contra! le
      nlinarith [mul_self_le_mul_self (norm_nonneg _) le]
  by_cases h5 : n=5
  · subst n
    simp only [if_neg h3,if_true]
    constructor
    · intro z hz j hj
      exact passes_earlier (m:=2) (by omega) (fifth_three_pass (prim_of_root hn hc hz))
    · let z := exp (2*Real.pi*I/5)
      have prim : IsPrimitiveRoot z 5 := by simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
      exact ⟨z,primitive_conjugate hn hc prim,arc_escape (prim.norm'_eq_one (by decide))
        (by simpa [z] using principal_arc (n:=5) (by decide))⟩
  simp only [if_neg h3,if_neg h5]
  constructor
  · intro z hz j hj
    exact passes_earlier (m:=1) (by omega) (two_pass ((prim_of_root hn hc hz).norm'_eq_one hn.ne'))
  · by_cases h1 : n=1
    · subst n
      have eq : c=1 := by simpa using hc.pow_eq_one
      exact ⟨c,minpoly.aeval ℤ c,half_arc_three (hc.norm'_eq_one hn.ne') (by norm_num [eq])⟩
    · let z := exp (2*Real.pi*I/n)
      have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp _ hn.ne'
      exact ⟨z,primitive_conjugate hn hc prim,half_arc_three (prim.norm'_eq_one hn.ne')
        (principal_half (by omega))⟩

private theorem small_order_list {c : ℂ} {n : ℕ} (hc : IsPrimitiveRoot c n)
    (ord : n=2 ∨ n=4) : c= -1 ∨ c=I ∨ c= -I := by
  rcases ord with rfl|rfl
  · have h := minpoly.aeval ℤ c
    rw [←cyclotomic_eq_minpoly hc (by decide),cyclotomic_two] at h
    left
    simp at h
    linear_combination h
  · have e : (c^2)^2=1^2 := by simpa [←pow_mul] using hc.pow_eq_one
    have sq := (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (hc.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans I_sq.symm))

/-- Exact criterion for every order and every iterate index, including
the two orders at which all conjugates stay in the disk forever. -/
theorem all_conjugates_at_step {c : ℂ} {n : ℕ} (hn : 0<n) (hc : IsPrimitiveRoot c n) (j : ℕ) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖iter z j‖≤2) ↔
    n=2 ∨ n=4 ∨ j<(if n=3 then 5 else if n=5 then 4 else 3) := by
  by_cases ord : n=2 ∨ n=4
  · exact iff_of_true (fun _ hz=>MandelAxes.conjugate_disk (hc.isIntegral hn)
      (listed_repeat (small_order_list hc ord)) hz j) (ord.imp_right Or.inl)
  have h2 : n≠2 := fun h=>ord (Or.inl h)
  have h4 : n≠4 := fun h=>ord (Or.inr h)
  simp only [h2,h4,false_or]
  obtain ⟨early,z,hz,esc⟩ := first_escape_by_order hn hc h2 h4
  constructor
  · intro b
    by_contra! late
    cases j with
    | zero => split_ifs at late <;> omega
    | succ j => exact esc.not_ge (passes_earlier late (b z hz))
  · intro h z hz
    exact early z hz j h

/-- At every order, testing the fifth critical iterate at the primitive
conjugates recognizes exactly the postcritically finite roots of unity. -/
theorem five_step_test {c : ℂ} {n : ℕ} (hn : 0<n) (hc : IsPrimitiveRoot c n) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ=>x^2+z)^[5] 0‖≤2) ↔
    c= -1 ∨ c=I ∨ c= -I := by
  constructor
  · intro bound
    apply small_order_list hc
    rcases (all_conjugates_at_step hn hc 5).mp bound with a|b|late
    · exact Or.inl a
    · exact Or.inr b
    · split_ifs at late <;> omega
  · intro h z hz
    exact MandelAxes.conjugate_disk (hc.isIntegral hn) (listed_repeat h) hz 5

theorem classification {c : ℂ} {n : ℕ} (hn : 0<n) (hc : IsPrimitiveRoot c n) :
    MandelQuadratic.repeats c ↔ c= -1 ∨ c=I ∨ c= -I := by
  refine ⟨fun rep=>(five_step_test hn hc).mp (fun z hz=>?_),listed_repeat⟩
  exact MandelAxes.conjugate_disk (hc.isIntegral hn) rep hz 5

/-- Every conjugate of a primitive cube root passes the first four tests. -/
theorem four_steps_insufficient : ∃ c : ℂ, IsPrimitiveRoot c 3 ∧
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ∀ k : ℕ,k≤4 → ‖(fun x : ℂ=>x^2+z)^[k] 0‖≤2) ∧
    ¬MandelQuadratic.repeats c := by
  let c := exp (2*Real.pi*I/3)
  have hc : IsPrimitiveRoot c 3 := by simpa [c] using Complex.isPrimitiveRoot_exp 3 (by decide)
  refine ⟨c,hc,fun z hz=>(MandelCubic.cube_root_escape (cube_relation hc hz)).1,?_⟩
  intro rep
  have self := MandelAxes.conjugate_disk (hc.isIntegral (by decide)) rep (minpoly.aeval ℤ c) 5
  have eq := (MandelCubic.cube_root_escape (cube_relation hc (minpoly.aeval ℤ c))).2
  nlinarith [mul_self_le_mul_self (norm_nonneg _) self]
private theorem primitive_in_disk {c : ℂ} (ic : IsIntegral ℤ c) (nz : c≠0)
    (disk : ∀ z : ℂ,aeval z (minpoly ℤ c)=0 → ‖z‖≤1) :
    ∃ n : ℕ, 0<n ∧ IsPrimitiveRoot c n := by
  let K := ℚ⟮c⟯
  letI : FiniteDimensional ℚ K := adjoin.finiteDimensional (ic.tower_top (A:=ℚ))
  letI : NumberField K := {}
  let a : K := ⟨c,mem_adjoin_simple_self ℚ c⟩
  let inc := K.val.restrictScalars ℤ
  have ia : IsIntegral ℤ a := (isIntegral_algHom_iff inc inc.injective).mp ic
  have an : a≠0 := fun h=>nz (congrArg Subtype.val h)
  obtain ⟨m,hm,one⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ an ia (by
    intro σ
    apply disk
    let φ := σ.toRatAlgHom.restrictScalars ℤ
    have eq : minpoly ℤ c=minpoly ℤ a := minpoly.algHom_eq inc inc.injective a
    rw [eq,show σ a=φ a from rfl,aeval_algHom_apply,minpoly.aeval,map_zero])
  have pow : c^m=1 := congrArg (algebraMap K ℂ) one
  exact IsPrimitiveRoot.exists_pos pow (by omega)

/-- For an algebraic integer whose conjugates are all in the closed unit
disk, the fifth-iterate test at its conjugates has exactly four solutions. -/
theorem closed_disk_test {c : ℂ} (ic : IsIntegral ℤ c)
    (disk : ∀ z : ℂ,aeval z (minpoly ℤ c)=0 → ‖z‖≤1) :
    (∀ z : ℂ, aeval z (minpoly ℤ c)=0 → ‖(fun x : ℂ=>x^2+z)^[5] 0‖≤2) ↔
    c=0 ∨ c= -1 ∨ c=I ∨ c= -I := by
  constructor
  · intro b
    by_cases z : c=0
    · exact Or.inl z
    · obtain ⟨n,hn,prim⟩ := primitive_in_disk ic z disk
      exact Or.inr ((five_step_test hn prim).mp b)
  · intro h z hz
    exact MandelAxes.conjugate_disk ic
      (MandelQuadratic.simple_repeat c (h.imp_right fun v=>v.imp_right Or.inr)) hz 5

theorem closed_disk_classification {c : ℂ}
    (disk : ∀ z : ℂ,aeval z (minpoly ℤ c)=0 → ‖z‖≤1) :
    MandelQuadratic.repeats c ↔ c=0 ∨ c= -1 ∨ c=I ∨ c= -I := by
  constructor
  · intro rep
    have ic := MandelQuadratic.integral_repeat rep
    exact (closed_disk_test ic disk).mp fun z hz=>MandelAxes.conjugate_disk ic rep hz 5
  · intro h
    exact MandelQuadratic.simple_repeat c (h.imp_right fun v=>v.imp_right Or.inr)

end MandelUnity

namespace MandelQuartic
open OMA.S_mo_124216 Function Polynomial Complex
private abbrev V := ℤ×ℤ×ℤ×ℤ

/-- Square the residue class modulo the parameter polynomial, then add X. -/
private def step (a b c d:ℤ) (q:V) : V :=
  let (u,v,w,s) := q
  let h := s*s
  let j := 2*w*s-a*h
  let k := w*w+2*v*s-a*j-b*h
  (u*u-d*k,2*u*v+1-c*k-d*j,v*v+2*u*w-b*k-c*j-d*h,2*u*s+2*v*w-a*k-b*j-c*h)

private def orbit (a b c d:ℤ) : ℕ→V
  | 0 => (0,0,0,0)
  | n+1 => step a b c d (orbit a b c d n)

private def value (q:V) (x:ℂ) := (q.1:ℂ)+q.2.1*x+q.2.2.1*x^2+q.2.2.2*x^3
private def tr (a b c:ℤ) (q:V) :=
  4*q.1-a*q.2.1+(a^2-2*b)*q.2.2.1+(-a^3+3*a*b-3*c)*q.2.2.2

private def passes (a b c d:ℤ) : ℕ→V→Bool
  | 0,_ => true
  | n+1,q => decide (|tr a b c q|≤8) && passes a b c d n (step a b c d q)

private def prod (a b c d:ℤ) (q r:V) : V :=
  let (u,v,w,s) := q
  let (U,Vv,W,S) := r
  let h := s*S
  let j := w*S+s*W-a*h
  let k := v*S+w*W+s*Vv-a*j-b*h
  (u*U-d*k,u*Vv+v*U-c*k-d*j,u*W+v*Vv+w*U-b*k-c*j-d*h,u*S+v*W+w*Vv+s*U-a*k-b*j-c*h)

private def cube (a b c d:ℤ) (q:V) := prod a b c d (prod a b c d q q) q

private theorem prod_eval {a b c d:ℤ} {x:ℂ} (hx:x^4+a*x^3+b*x^2+c*x+d=0) (q r:V) :
    value q x*value r x=value (prod a b c d q r) x := by
  obtain ⟨u,v,w,s⟩ := q
  obtain ⟨U,Vv,W,S⟩ := r
  dsimp [value,prod];push_cast
  linear_combination ((s:ℂ)*S*x^2+(w*S+s*W-a*(s*S))*x+
    (v*S+w*W+s*Vv-a*(w*S+s*W-a*(s*S))-b*(s*S)))*hx

private def shiftB (a:ℤ) := a^2-a
private def shiftC (a b:ℤ) := -a^3+3*a*b
private def shiftD (a b c:ℤ) := (2-a)*(-a^3+3*a*b-3*c)+(1-b)*(a^2-2*b)-(1-c)*a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Every surviving polynomial has a root at 0, −1, −2 or i. -/
private theorem table (i:Fin 17) : ∀j:Fin 9,
    let a := (i.val:ℤ)-8
    let b := shiftB a/2+(j.val:ℤ)-4
    |b|≤24 → |a^2-2*b|≤16 → ∀k:Fin 23, let c := shiftC a b/3+(k.val:ℤ)-11
    |c|≤32 → |-a^3+3*a*b-3*c|≤32 → ∀l:Fin 5, let d := shiftD a b c/4+(l.val:ℤ)-2
    |d|≤16 → passes a b c d 6 (0,0,0,0)=true →
    |tr a b c (cube a b c d (orbit a b c d 4))|≤32 →
    |tr a b c (cube a b c d (orbit a b c d 5))|≤32 →
    d=0 ∨ 1-a+b-c+d=0 ∨ 16-8*a+4*b-2*c+d=0 ∨ (1-b+d=0 ∧ c=a) := by
  fin_cases i <;> decide +kernel

private theorem orbit_eval {a b c d:ℤ} {x:ℂ} (hx:x^4+a*x^3+b*x^2+c*x+d=0) (n:ℕ) :
    (fun z:ℂ=>z^2+x)^[n] 0=value (orbit a b c d n) x := by
  induction n with
  | zero => simp [orbit,value]
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    change (value (orbit a b c d n) x)^2+x=value (step a b c d (orbit a b c d n)) x
    obtain ⟨u,v,w,s⟩ := orbit a b c d n
    dsimp [step,value]
    push_cast
    linear_combination ((s:ℂ)^2*x^2+(2*w*s-a*s^2)*x+(w^2+2*v*s-a*(2*w*s-a*s^2)-b*s^2))*hx

private theorem four_roots (a b c d x:ℂ) (hx:x^4+a*x^3+b*x^2+c*x+d=0) :
    ∃ y z w:ℂ, x+y+z+w= -a ∧ x*y+x*z+x*w+y*z+y*w+z*w=b ∧
      x*y*z+x*y*w+x*z*w+y*z*w= -c ∧ x*y*z*w=d ∧
      (∀ v∈({y,z,w}:Set ℂ),v^4+a*v^3+b*v^2+c*v+d=0) := by
  let A := a+x
  let B := b+x*A
  let Cc := c+x*B
  let f:ℂ[X] := X^3+Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C Cc
  have df : f.degree=3 := by dsimp [f];compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (by rw [df];decide)
  have ry : y^3+A*y^2+B*y+Cc=0 := by simpa [Polynomial.IsRoot,f] using hy
  obtain ⟨z,w,sm,pa,mu,rz,rw'⟩ := MandelCubic.three_roots A B Cc y ry
  dsimp [A,B,Cc] at sm pa mu ry rz rw'
  refine ⟨y,z,w,?_,?_,?_,?_,?_⟩
  · linear_combination sm
  · linear_combination x*sm+pa
  · linear_combination x*pa+mu
  · linear_combination x*mu-hx
  · have root (v:ℂ) (h:v^3+(a+x)*v^2+(b+x*(a+x))*v+(c+x*(b+x*(a+x)))=0) :
        v^4+a*v^3+b*v^2+c*v+d=0 := by linear_combination (v-x)*h+hx
    intro v hv
    rcases hv with rfl|rfl|rfl
    · exact root _ ry
    · exact root _ rz
    · exact root _ rw'

private theorem observed {a b c d:ℤ} {x y z w:ℂ}
    (sm:x+y+z+w= -(a:ℂ)) (pa:x*y+x*z+x*w+y*z+y*w+z*w=(b:ℂ))
    (th:x*y*z+x*y*w+x*z*w+y*z*w= -(c:ℂ)) (pd:x*y*z*w=(d:ℂ))
    (hx:‖x‖≤2) (hy:‖y‖≤2) (hz:‖z‖≤2) (hw:‖w‖≤2) :
    |a|≤8 ∧ |b|≤24 ∧ |c|≤32 ∧ |d|≤16 ∧ |a^2-2*b|≤16 ∧ |-a^3+3*a*b-3*c|≤32 ∧
    ∀ (q:V) (R:ℕ), ‖value q x‖≤R → ‖value q y‖≤R → ‖value q z‖≤R → ‖value q w‖≤R → |tr a b c q|≤4*R := by
  have aa : (a:ℂ)= -(x+y+z+w) := by linear_combination sm
  have cc : (c:ℂ)= -(x*y*z+x*y*w+x*z*w+y*z*w) := by linear_combination th
  have ss : ((a^2-2*b:ℤ):ℂ)=x^2+y^2+z^2+w^2 := by push_cast;rw [aa,←pa];ring
  have tt : ((-a^3+3*a*b-3*c:ℤ):ℂ)=x^3+y^3+z^3+w^3 := by push_cast;rw [aa,←pa,cc];ring
  have castBound (i:ℤ) (n:ℕ) (h:‖(i:ℂ)‖≤(n:ℝ)) : |i|≤(n:ℤ) := by
    rw [Complex.norm_intCast] at h;exact_mod_cast h
  refine ⟨castBound a 8 ?_,castBound b 24 ?_,castBound c 32 ?_,castBound d 16 ?_,
    castBound _ 16 ?_,castBound _ 32 ?_,?_⟩
  · rw [aa,norm_neg]
    calc
      _ ≤ ‖x‖+‖y‖+‖z‖+‖w‖ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ ((2:ℝ))+((2:ℝ))+((2:ℝ))+((2:ℝ)) := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num
  · rw [←pa]
    calc
      _ ≤ ‖x*y‖+‖x*z‖+‖x*w‖+‖y*z‖+‖y*w‖+‖z*w‖ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)
      _ ≤ ((2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ)) := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num
  · rw [cc,norm_neg]
    calc
      _ ≤ ‖x*y*z‖+‖x*y*w‖+‖x*z*w‖+‖y*z*w‖ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ ((2:ℝ)*(2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ)*(2:ℝ))+((2:ℝ)*(2:ℝ)*(2:ℝ)) := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num
  · rw [←pd]
    calc
      _ ≤ ‖x*y*z*w‖ := le_rfl
      _ ≤ ((2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)) := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num
  · rw [ss]
    calc
      _ ≤ ‖x^2‖+‖y^2‖+‖z^2‖+‖w^2‖ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ (2:ℝ)^2+(2:ℝ)^2+(2:ℝ)^2+(2:ℝ)^2 := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num
  · rw [tt]
    calc
      _ ≤ ‖x^3‖+‖y^3‖+‖z^3‖+‖w^3‖ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ (2:ℝ)^3+(2:ℝ)^3+(2:ℝ)^3+(2:ℝ)^3 := by
        try simp only [norm_mul,norm_pow]
        gcongr
      _ = _ := by norm_num

  · intro q R qx qy qz qw
    have id : (tr a b c q:ℂ)=value q x+value q y+value q z+value q w := by
      unfold tr value
      push_cast at ss tt ⊢
      rw [ss,tt,aa]
      ring
    apply castBound _ (4*R)
    rw [id,Nat.cast_mul,Nat.cast_ofNat]
    have le : ‖value q x+value q y+value q z+value q w‖≤‖value q x‖+‖value q y‖+‖value q z‖+‖value q w‖ := norm_add₄_le
    linarith only [le,qx,qy,qz,qw]

private theorem quartic_eval {Q:ℤ[X]} (mon:Q.IsMonicOfDegree 4) (v:ℂ) :
    aeval v Q=v^4+(Q.coeff 3:ℂ)*v^3+(Q.coeff 2:ℂ)*v^2+(Q.coeff 1:ℂ)*v+Q.coeff 0 := by
  rw [aeval_eq_sum_range' (n:=5) (by rw [mon.natDegree_eq];decide)]
  have lead : Q.coeff 4=1 := by rw [←mon.natDegree_eq,coeff_natDegree,mon.monic.leadingCoeff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,lead,Algebra.smul_def,eq_intCast,
    Int.cast_one,pow_zero,pow_one,one_mul,mul_one]
  ring

/-- A parameter of exact degree four has a conjugate that escapes by step
five, if the parameter is integral. -/
theorem escapes {x:ℂ} (ic:IsIntegral ℤ x) (deg:(minpoly ℚ x).natDegree=4) :
    ∃v:ℂ,aeval v (minpoly ℤ x)=0 ∧ ∃n:ℕ,n≤5 ∧ 2<‖(fun z:ℂ=>z^2+v)^[n] 0‖ := by
  classical
  by_contra! bound
  let Q := minpoly ℤ x
  have mon : Q.IsMonicOfDegree 4 := ⟨by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at deg,minpoly.monic ic⟩
  let a := Q.coeff 3
  let b := Q.coeff 2
  let c := Q.coeff 1
  let d := Q.coeff 0
  let f (v:ℂ) := v^4+a*v^3+b*v^2+c*v+d
  have ev (v:ℂ) : aeval v Q=f v := quartic_eval mon v
  have root : f x=0 := (ev x).symm.trans (minpoly.aeval ℤ x)
  obtain ⟨y,z,w,sm,pa,th,pd,other⟩ := four_roots a b c d x root
  have ry : f y=0 := other y (by simp)
  have rz : f z=0 := other z (by simp)
  have rw' : f w=0 := other w (by simp)
  have disk (v:ℂ) (hv:f v=0) : ‖v‖≤2 := by simpa using bound v ((ev v).trans hv) 1 (by decide)
  obtain ⟨ha,hb,hc,hd,h2,h3,htr⟩ := observed sm pa th pd (disk _ root) (disk _ ry) (disk _ rz) (disk _ rw')
  let q := orbit a b c d
  have measured (n:ℕ) (hn:n≤5) (v:ℂ) (hv:f v=0) : ‖value (q n) v‖≤2 :=
    orbit_eval hv n ▸ bound v ((ev v).trans hv) n hn
  have pass (m n:ℕ) (lim:n+m≤6) : passes a b c d m (q n)=true := by
    induction m generalizing n with
    | zero => rfl
    | succ m ih =>
      have meas := measured n (by omega)
      have t : |tr a b c (q n)|≤8 := htr (q n) 2 (meas x root) (meas y ry) (meas z rz) (meas w rw')
      change (decide (|tr a b c (q n)|≤8) && passes a b c d m (q (n+1)))=true
      simp only [decide_eq_true t,Bool.true_and];exact ih _ (by omega)
  have mt (n:ℕ) (hn:n≤5) : |tr a b c (q n)|≤8 := htr (q n) 2 (measured n hn x root)
    (measured n hn y ry) (measured n hn z rz) (measured n hn w rw')
  have tb : |shiftB a-2*b|≤8 := by
    have et : tr a b c (q 2)=shiftB a-2*b := by dsimp [q,orbit,tr,step,shiftB];ring
    exact et ▸ mt 2 (by decide)
  have tc : |shiftC a b-3*c|≤32 := h3
  have td : |shiftD a b c-4*d|≤8 := by
    have et : tr a b c (q 3)=shiftD a b c-4*d := by dsimp [q,orbit,tr,step,shiftD];ring
    exact et ▸ mt 3 (by decide)
  rw [abs_le] at ha tb tc td
  let i:Fin 17 := ⟨(a+8).toNat,by omega⟩
  let j:Fin 9 := ⟨(b-shiftB a/2+4).toNat,by omega⟩
  let k:Fin 23 := ⟨(c-shiftC a b/3+11).toNat,by omega⟩
  let l:Fin 5 := ⟨(d-shiftD a b c/4+2).toNat,by omega⟩
  have ai : (i.val:ℤ)-8=a := by dsimp [i];omega
  have bj : shiftB a/2+(j.val:ℤ)-4=b := by dsimp [j];omega
  have ck : shiftC a b/3+(k.val:ℤ)-11=c := by dsimp [k];omega
  have dl : shiftD a b c/4+(l.val:ℤ)-2=d := by dsimp [l];omega
  have tab := table i j
  simp only [ai,bj] at tab
  have tab' := tab hb h2 k
  simp only [ck] at tab'
  have tab'' := tab' hc h3 l
  simp only [dl] at tab''
  have cubeBound (n:ℕ) (hn:n≤5) : |tr a b c (cube a b c d (q n))|≤32 := by
    have val (v:ℂ) (hv:f v=0) : ‖value (cube a b c d (q n)) v‖≤(8:ℕ) := by
      rw [cube,←prod_eval hv,←prod_eval hv,←pow_two,←pow_succ,norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (measured n hn v hv) 3).trans (by norm_num)
    exact htr _ 8 (val x root) (val y ry) (val z rz) (val w rw')
  have out := tab'' hd (pass 6 0 (by decide)) (cubeBound 4 (by decide)) (cubeBound 5 (by decide))
  have low (v:ℂ) (hv:f v=0) (R:ℚ[X]) (nz:R≠0) (rd:R.natDegree<4) (kills:aeval v R=0) : False := by
    have vx : aeval v (minpoly ℚ x)=0 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,aeval_map_algebraMap]
      exact (ev v).trans hv
    have same := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (ic.tower_top (A:=ℚ))) vx
      (minpoly.monic (ic.tower_top (A:=ℚ)))
    have le := natDegree_le_of_dvd (minpoly.dvd ℚ v kills) nz
    rw [←same,deg] at le
    omega
  have rat (v:ℤ) (hv:f v=0) : False :=
    low (v:ℂ) hv (X-C (v:ℚ)) (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C];decide) (by simp)
  rcases out with h|h|h|⟨h,g⟩
  · apply rat 0
    simp [f,h]
  · apply rat (-1)
    dsimp [f];push_cast;exact_mod_cast (by linear_combination h : (-1:ℤ)^4+a*(-1)^3+b*(-1)^2+c*(-1)+d=0)
  · apply rat (-2)
    dsimp [f];push_cast;exact_mod_cast (by linear_combination h : (-2:ℤ)^4+a*(-2)^3+b*(-2)^2+c*(-2)+d=0)
  · apply low I _ (X^2+1) (by intro eq;have := congrArg (fun P:ℚ[X]=>P.coeff 2) eq;norm_num [Polynomial.coeff_one] at this)
      (by compute_degree!) (by simp)
    dsimp [f]
    have h' : (1:ℂ)-b+d=0 := by exact_mod_cast h
    rw [g,show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,
      show I^3= -I by rw [pow_succ,Complex.I_sq,neg_one_mul],Complex.I_sq]
    linear_combination h'

/-- There are no degree-four postcritically finite parameters. -/
theorem no_degree_four {x:ℂ} (deg:(minpoly ℚ x).natDegree=4) : ¬MandelQuadratic.repeats x := by
  intro rep
  have ic := MandelQuadratic.integral_repeat rep
  obtain ⟨v,hv,n,_,bad⟩ := escapes ic deg
  exact bad.not_ge (MandelAxes.conjugate_disk ic rep hv n)

/-- In degree at most four the complete list is the degree-three list. -/
theorem classification (x:ℂ) (deg:(minpoly ℚ x).natDegree≤4) :
    MandelQuadratic.repeats x ↔ MandelCubic.listed x := by
  by_cases low:(minpoly ℚ x).natDegree≤3
  · exact MandelCubic.classification x low
  exact ⟨fun rep=>(no_degree_four (by omega) rep).elim,MandelCubic.sufficient⟩

/-- Checking the first five iterates of all algebraic conjugates is enough
through degree four. The order-three unity example makes five optimal. -/
theorem five_step_test {x:ℂ} (ic:IsIntegral ℤ x) (deg:(minpoly ℚ x).natDegree≤4) :
    MandelQuadratic.repeats x ↔
      ∀ v:ℂ,aeval v (minpoly ℤ x)=0 → ∀ n:ℕ,n≤5 → ‖(fun z:ℂ=>z^2+v)^[n] 0‖≤2 := by
  constructor
  · intro h v hv n _
    exact MandelAxes.conjugate_disk ic h hv n
  · intro test
    by_cases low:(minpoly ℚ x).natDegree≤3
    · exact (MandelCubic.five_step_test ic low).mpr test
    obtain ⟨v,hv,n,hn,bad⟩ := escapes ic (by omega)
    exact (bad.not_ge (test v hv n hn)).elim

end MandelQuartic

namespace MandelReductionCycle
open Function Polynomial
open MandelQuadratic
variable {F:Type} [Field F] [CharP F 2]

private abbrev fn {R:Type} [CommRing R] (c:R) (x:R) := x^2+c
private abbrev orb {R:Type} [CommRing R] (c:R) (n:ℕ) := (fn c)^[n] 0

private theorem evaluate {R:Type} [CommRing R] [Algebra ℤ R] (x:R) (n:ℕ) :
    aeval x (critPoly n)=orb x n := by
  induction n with
  | zero => simp [critPoly,orb]
  | succ n ih =>
    rw [critPoly,map_add,map_pow,aeval_X,ih]
    exact (iterate_succ_apply' (fn x) n 0).symm

private noncomputable def factor (i j:ℕ) : ℕ→ℤ[X]
  | 0 => 1
  | n+1 => factor i j n*(critPoly (i+n)+critPoly (j+n))

private theorem difference (i j m:ℕ) : critPoly (i+m)-critPoly (j+m)=
    (critPoly i-critPoly j)*factor i j m := by
  induction m with
  | zero => simp [factor]
  | succ m ih =>
    rw [Nat.add_succ,Nat.add_succ,critPoly,critPoly,factor,←mul_assoc,←ih]
    ring

private theorem transfer {x:ℂ} (ic:IsIntegral ℤ x) {w:F} (root:aeval w (minpoly ℤ x)=0)
    {P:ℤ[X]} (eq:aeval x P=0) : aeval w P=0 := by
  obtain ⟨Q,e⟩ := minpoly.isIntegrallyClosed_dvd ic eq
  rw [e,map_mul,root,zero_mul]

/-- Distinct points on a common periodic part of the critical orbit stay
distinct at every residue root of the minimal polynomial in characteristic two. -/
theorem collision_iff {x:ℂ} (ic:IsIntegral ℤ x) {w:F} (root:aeval w (minpoly ℤ x)=0)
    {i j m:ℕ} (pos:0 < m) (pi:orb x (i+m)=orb x i) (pj:orb x (j+m)=orb x j) :
    orb x i=orb x j ↔ orb w i=orb w j := by
  constructor
  · intro eq
    apply sub_eq_zero.mp
    simpa only [map_sub,evaluate] using transfer ic root (P:=critPoly i-critPoly j)
      (by rw [map_sub,evaluate,evaluate,eq,sub_self])
  · intro eq
    by_contra ne
    have delta := congrArg (aeval x) (difference i j m)
    simp only [map_sub,map_mul,evaluate,pi,pj] at delta
    have one : aeval x (factor i j m)=1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr ne) (by simpa only [mul_one] using delta.symm)
    have still := transfer ic root (P:=factor i j m-1) (by simp [one])
    have zero (k:ℕ) : aeval w (factor i j (k+1))=0 := by
      induction k with
      | zero =>
        simp only [factor,map_mul,map_one,Nat.add_zero,map_add,evaluate,eq,one_mul]
        rw [←two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
      | succ k ih => rw [factor,map_mul,ih,zero_mul]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [map_sub,map_one,zero,zero_sub,neg_eq_zero] at still
    exact one_ne_zero still

private theorem inj (w:F) : Function.Injective (fn w) := by
  intro u v eq
  have sq : u^2=v^2 := add_right_cancel eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  · have dbl : v+v=0 := by rw [←two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
    exact h.trans (neg_eq_iff_add_eq_zero.mpr dbl)

/-- Every period of the eventual critical cycle is detected exactly by
the orbit of zero at any characteristic-two residue root. -/
theorem period_iff {x:ℂ} (ic:IsIntegral ℤ x) {w:F} (root:aeval w (minpoly ℤ x)=0)
    {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i)) (n:ℕ) :
    IsPeriodicPt (fn x) n (orb x i) ↔ IsPeriodicPt (fn w) n 0 := by
  have add (R:Type) [CommRing R] (z:R) (j k:ℕ) : orb z (j+k)=(fn z)^[k] (orb z j) := by
    rw [Nat.add_comm,orb,iterate_add_apply]
  have pi : orb x (i+m)=orb x i := (add _ x i m).trans per
  have pj : orb x (i+n+m)=orb x (i+n) := by
    rw [show i+n+m=i+m+n by omega,add _ x (i+m) n,pi,←add]
  have equiv := collision_iff ic root pos pj pi
  change (fn x)^[n] (orb x i)=orb x i ↔ orb w n=0
  rw [←add,equiv,Nat.add_comm i n,add _ w n i]
  exact (inj w).iterate i |>.eq_iff

private theorem shift {R:Type} [Field R] [CharP R 2] (u v:R) (m:ℕ) :
    (fn u)^[m] v=v^(2^m)+orb u m := by
  induction m with
  | zero => simp [orb]
  | succ m ih =>
    rw [iterate_succ_apply',ih,pow_succ,pow_mul,show orb u (m+1)=fn u (orb u m) from iterate_succ_apply' _ _ _]
    unfold fn
    rw [add_sq,show (2:R)=0 from CharP.cast_eq_zero R 2];ring

/-- Over a residue field of order 2^s, the critical cycle length divides 2s. -/
theorem period_dvd_twice [Fintype F] {s:ℕ} (card:Fintype.card F=2^s)
    {x:ℂ} (ic:IsIntegral ℤ x) {w:F} (root:aeval w (minpoly ℤ x)=0)
    {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i)) :
    minimalPeriod (fn x) (orb x i)∣2*s := by
  apply isPeriodicPt_iff_minimalPeriod_dvd.mp
  apply (period_iff ic root pos per _).mpr
  change (fn w)^[2*s] 0=0
  rw [two_mul,iterate_add_apply,shift w ((fn w)^[s] 0),←card,FiniteField.pow_card]
  change orb w s+orb w s=0
  rw [←two_mul,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_mul]
end MandelReductionCycle

namespace MandelReductionCycle
open Polynomial Function IntermediateField
open MandelQuadratic
private abbrev A := AlgebraicClosure (ZMod 2)

private theorem double_period (K:Type) [Field K] [CharP K 2] [Fintype K] (w:K) {s:ℕ}
    (card:Fintype.card K=2^s) : orb w (2*s)=0 := by
  change (fn w)^[2*s] 0=0
  rw [two_mul,iterate_add_apply,shift w ((fn w)^[s] 0),←card,FiniteField.pow_card]
  change orb w s+orb w s=0
  rw [←two_mul,show (2:K)=0 from CharP.cast_eq_zero K 2,zero_mul]

private theorem residue {x:ℂ} (ic:IsIntegral ℤ x) :
    ∃(s:ℕ) (w:A), 0<s ∧ s≤(minpoly ℚ x).natDegree ∧ aeval w (minpoly ℤ x)=0 ∧ orb w (2*s)=0 := by
  classical
  let Q := minpoly ℤ x
  let R := Q.map (algebraMap ℤ (ZMod 2))
  have mon : R.Monic := (minpoly.monic ic).map _
  have deg : R.natDegree=(minpoly ℚ x).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic]
    exact ((minpoly.monic ic).natDegree_map _).trans ((minpoly.monic ic).natDegree_map _).symm
  have pos : 0<R.natDegree := deg ▸ minpoly.natDegree_pos (ic.tower_top (A:=ℚ))
  let P := R.map (algebraMap (ZMod 2) A)
  have dn : P.natDegree=R.natDegree := mon.natDegree_map _
  obtain ⟨w,hr⟩ := IsAlgClosed.exists_root P (by
    intro h
    have z := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    change P.natDegree=0 at z
    omega)
  have hw : aeval w R=0 := by simpa [P,Polynomial.IsRoot,eval_map,aeval_def] using hr
  have full : aeval w Q=0 := by simpa only [R,aeval_map_algebraMap] using hw
  have iw : IsIntegral (ZMod 2) w := ⟨R,mon,hw⟩
  let K := (ZMod 2)⟮w⟯
  letI : FiniteDimensional (ZMod 2) K := adjoin.finiteDimensional iw
  letI : Fintype K := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) K).equivFun.symm.toEquiv
  let s := Module.finrank (ZMod 2) K
  have cs : Fintype.card K=2^s := by rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  have sd : s≤R.natDegree := by
    change Module.finrank (ZMod 2) (ZMod 2)⟮w⟯≤_
    rw [adjoin.finrank iw]
    exact natDegree_le_of_dvd (minpoly.dvd (ZMod 2) w hw) mon.ne_zero
  let v:K := ⟨w,mem_adjoin_simple_self _ _⟩
  have eq (n:ℕ) : K.val (orb v n)=orb w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change K.val ((fn v)^[n+1] 0)=(fn w)^[n+1] 0
      rw [iterate_succ_apply',iterate_succ_apply']
      exact congrArg₂ (·+·) (congrArg (·^2) ih) rfl
  exact ⟨s,w,Module.finrank_pos,sd.trans_eq deg,full,(eq _).symm.trans (congrArg K.val (double_period K v cs))⟩

private noncomputable abbrev normInt (Q P:ℤ[X]) := resultant Q P

private theorem norm_product (K:Type) [Field K] [IsAlgClosed K] (Q P:ℤ[X]) (mon:Q.Monic) :
    (normInt Q P:K)=(((Q.map (algebraMap ℤ K)).roots.map (fun w=>aeval w P)).prod) := by
  classical
  let f := algebraMap ℤ K
  have eq := resultant_eq_prod_eval (Q.map f) (P.map f) P.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [mon.natDegree_map,(mon.map f).leadingCoeff,one_pow,one_mul,resultant_map_map] at eq
  simpa only [eval_map,aeval_def,f,eq_intCast,normInt] using eq

private theorem norm_mul' (Q U V:ℤ[X]) (mon:Q.Monic) :
    normInt Q (U*V)=normInt Q U*normInt Q V := by
  apply (Int.cast_injective (α:=ℂ))
  simp only [Int.cast_mul,norm_product ℂ _ _ mon,map_mul,Multiset.prod_map_mul]

private theorem even_norm {Q P:ℤ[X]} (mon:Q.Monic) {w:A}
    (root:aeval w Q=0) (van:aeval w P=0) : (2:ℤ)∣normInt Q P := by
  have qw : w∈(Q.map (algebraMap ℤ A)).roots :=
    (mem_roots (mon.map _).ne_zero).mpr (by simpa [IsRoot,eval_map,aeval_def] using root)
  have kill : (normInt Q P:A)=0 := by
    rw [norm_product A Q P mon,Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨w,qw,van⟩
  exact (CharP.intCast_eq_zero_iff A 2 (normInt Q P)).mp kill

private theorem abs_norm {x:ℂ} (ic:IsIntegral ℤ x) (P:ℤ[X])
    (bound:∀v:ℂ,aeval v (minpoly ℤ x)=0 → ‖aeval v P‖≤4) :
    |normInt (minpoly ℤ x) P|≤(4:ℤ)^(minpoly ℚ x).natDegree := by
  let Q := minpoly ℤ x
  let S := (Q.map (algebraMap ℤ ℂ)).roots
  have pro (T:Multiset ℂ) (h:∀v∈T,‖aeval v P‖≤4) :
      ‖(T.map (fun w=>aeval w P)).prod‖≤4^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
      exact mul_le_mul (h v (by simp)) (ih (fun a ha=>h a (by simp [ha]))) (norm_nonneg _) (by norm_num)
  have b := pro S (fun v hv=>bound v (by
    have := (mem_roots ((minpoly.monic ic).map (algebraMap ℤ ℂ)).ne_zero).mp hv
    simpa [Q,IsRoot,eval_map,aeval_def] using this))
  have card : S.card=(minpoly ℚ x).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic]
    change (Q.map _).roots.card=_
    rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm]
    exact ((minpoly.monic ic).natDegree_map _).trans ((minpoly.monic ic).natDegree_map _).symm
  rw [←norm_product ℂ Q P (minpoly.monic ic),Complex.norm_intCast,card] at b
  exact_mod_cast b

private theorem vanishes {x:ℂ} (ic:IsIntegral ℤ x) (P:ℤ[X]) (h:normInt (minpoly ℤ x) P=0) : aeval x P=0 := by
  let Q := minpoly ℤ x
  have z : (normInt Q P:ℂ)=0 := by exact_mod_cast h
  rw [norm_product ℂ Q P (minpoly.monic ic),Multiset.prod_eq_zero_iff] at z
  obtain ⟨v,hv,zv⟩ := Multiset.mem_map.mp z
  have rootQ : aeval v Q=0 := by
    have := (mem_roots ((minpoly.monic ic).map (algebraMap ℤ ℂ)).ne_zero).mp hv
    simpa [IsRoot,eval_map,aeval_def] using this
  let R := P.map (algebraMap ℤ ℚ)
  have vx : aeval v (minpoly ℚ x)=0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,aeval_map_algebraMap];exact rootQ
  have same := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (ic.tower_top (A:=ℚ))) vx
    (minpoly.monic (ic.tower_top (A:=ℚ)))
  have dv := minpoly.dvd ℚ v (p:=R) (by rwa [aeval_map_algebraMap])
  obtain ⟨T,eq⟩ := same ▸ dv
  rw [←aeval_map_algebraMap ℚ x P,show P.map (algebraMap ℤ ℚ)=R from rfl,eq,map_mul,minpoly.aeval,zero_mul]
end MandelReductionCycle

namespace MandelReductionCycle
open Polynomial Function
open MandelQuadratic

/-- Over a degree-d parameter the critical orbit enters a cycle by time 2d
and its eventual cycle length divides 2s for some 1 ≤ s ≤ d.
It suffices to check the escape disk on the conjugates through time 4d. -/
theorem linear_collision {x:ℂ} (ic:IsIntegral ℤ x) {D:ℕ} (deg:(minpoly ℚ x).natDegree≤D)
    (bound:∀v:ℂ,aeval v (minpoly ℤ x)=0 → ∀j:ℕ,j≤4*D → ‖orb v j‖≤2) :
    ∃s:ℕ,0<s ∧ s≤(minpoly ℚ x).natDegree ∧ orb x (2*D+2*s)=orb x (2*D) := by
  obtain ⟨s,w,hs,sd,root,per⟩ := residue ic
  let m := 2*s
  let Q := minpoly ℤ x
  let U (k:ℕ) := critPoly (k+m)-critPoly k
  let V (k:ℕ) := critPoly (k+m)+critPoly k
  have same (k:ℕ) : orb w (k+m)=orb w k := by
    change (fn w)^[k+m] 0=_
    rw [iterate_add_apply,show (fn w)^[m] 0=0 from per]
  have vm (k:ℕ) : (2:ℤ)∣normInt Q (V k) := by
    apply even_norm (minpoly.monic ic) root
    dsimp only [V]
    rw [map_add,evaluate,evaluate,same,←two_mul,show (2:A)=0 from CharP.cast_eq_zero A 2,zero_mul]
  have grows (k:ℕ) : (2:ℤ)^(k+1)∣normInt Q (U k) := by
    induction k with
    | zero =>
      change (2:ℤ)∣normInt Q (U 0)
      apply even_norm (minpoly.monic ic) root
      dsimp only [U]
      rw [map_sub,evaluate,evaluate,same,sub_self]
    | succ k ih =>
      have step : U (k+1)=U k*V k := by
        unfold U V
        rw [show k+1+m=k+m+1 by omega,critPoly,critPoly]
        ring
      rw [step,norm_mul' _ _ _ (minpoly.monic ic),pow_succ]
      exact mul_dvd_mul ih (vm k)
  let k := 2*D
  have sz := abs_norm ic (U k) (by
    intro v hv
    dsimp only [U]
    rw [map_sub,evaluate,evaluate]
    have a := bound v hv (k+m) (by dsimp [k,m];omega)
    have b := bound v hv k (by dsimp [k];omega)
    linarith only [norm_sub_le (orb v (k+m)) (orb v k),a,b])
  have z : normInt Q (U k)=0 := by
    by_contra nz
    have lower := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr (grows k))
    have upper : (4:ℤ)^(minpoly ℚ x).natDegree≤4^D := pow_le_pow_right₀ (by decide) deg
    have power : (2:ℤ)^(k+1)=2*4^D := by rw [pow_succ',show (2:ℤ)^k=(2^2)^D from pow_mul _ _ _,show (2:ℤ)^2=4 by decide]
    rw [power] at lower
    have pos : 0<(4:ℤ)^D := pow_pos (by decide) _
    change |normInt Q (U k)|≤_ at sz
    omega
  refine ⟨s,hs,sd,sub_eq_zero.mp ?_⟩
  simpa only [U,map_sub,evaluate,k,m] using vanishes ic (U k) z

/-- A single disk check at time 4D on every conjugate decides whether an
algebraic integer of degree at most D is postcritically finite. -/
theorem four_degree_test {x:ℂ} (ic:IsIntegral ℤ x) {D:ℕ} (deg:(minpoly ℚ x).natDegree≤D) :
    repeats x ↔ ∀v:ℂ,aeval v (minpoly ℤ x)=0 → ‖orb v (4*D)‖≤2 := by
  constructor
  · exact fun rep v hv=>MandelAxes.conjugate_disk ic rep hv _
  · intro last
    have bound (v:ℂ) (hv:aeval v (minpoly ℤ x)=0) (j:ℕ) (hj:j≤4*D) : ‖orb v j‖≤2 := by
      have fin := last v hv
      rcases h : 4*D with _|r
      · have : j=0 := by omega
        simp [this,orb]
      · rw [h] at fin
        have slice := (MandelEscape.mem_slice_iff v 0 0 r).mpr (by simpa [MandelEscape.crit,orb,fn] using fin)
        simpa [MandelEscape.crit,orb,fn] using slice (⟨j,by omega⟩:Fin (r+2))
    obtain ⟨s,hs,_,eq⟩ := linear_collision ic deg bound
    exact ⟨2*D,2*D+2*s,by omega,eq.symm⟩

/-- A degree-only exact recognition test, using at most 4D iterates
and no integrality hypothesis. -/
theorem short_equation {x:ℂ} {D:ℕ} (deg:(minpoly ℚ x).natDegree≤D) :
    repeats x ↔ ∃s:ℕ,0<s ∧ s≤D ∧ orb x (2*D+2*s)=orb x (2*D) := by
  constructor
  · intro rep
    have ic := integral_repeat rep
    obtain ⟨s,hs,sd,eq⟩ := linear_collision ic deg (fun v hv j _=>MandelAxes.conjugate_disk ic rep hv j)
    exact ⟨s,hs,sd.trans deg,eq⟩
  · rintro ⟨s,hs,_,eq⟩
    exact ⟨2*D,2*D+2*s,by omega,eq.symm⟩
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic
private noncomputable abbrev red (P:ℤ[X]) := P.map (algebraMap ℤ (ZMod 2))

/-- All irreducible factors at two detect the same eventual cycle. Their
degrees divide the exact period, and the period divides twice each degree. -/
theorem factor_degree {x:ℂ} (ic:IsIntegral ℤ x) {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i))
    {h:(ZMod 2)[X]} (irr:Irreducible h) (div:h∣red (minpoly ℤ x)) :
    let n := minimalPeriod (fn x) (orb x i)
    h.natDegree∣n ∧ n∣2*h.natDegree ∧ h∣red (critPoly n) := by
  classical
  let n := minimalPeriod (fn x) (orb x i)
  letI : Fact (Irreducible h) := ⟨irr⟩
  let K := AdjoinRoot h
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  let w := AdjoinRoot.root h
  let b := AdjoinRoot.powerBasis irr.ne_zero
  letI : Fintype K := Fintype.ofEquiv _ b.basis.equivFun.symm.toEquiv
  have card : Fintype.card K=2^h.natDegree := by
    rw [Fintype.card_congr b.basis.equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  have vanish : aeval w (minpoly ℤ x)=0 := by
    rw [←aeval_map_algebraMap (ZMod 2) w,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero];exact div
  have modper := (period_iff ic vanish pos per n).mp (isPeriodicPt_minimalPeriod _ _)
  have ret : orb w n=0 := modper
  have divides : h∣red (critPoly n) := by
    rw [←AdjoinRoot.mk_eq_zero,←AdjoinRoot.aeval_eq]
    simpa only [red,aeval_map_algebraMap,evaluate] using ret
  have fixed : w^(2^n)=w := by
    have h1 : orb w (n+1)=w := by rw [show orb w (n+1)=fn w (orb w n) from iterate_succ_apply' _ _ _,ret];simp [fn]
    have h2 : orb w (n+1)=(fn w)^[n] w := by simp [orb,iterate_succ_apply,fn]
    rw [h2,shift,ret,add_zero] at h1
    exact h1
  have poly : h∣X^(Nat.card (ZMod 2))^n-X := by
    rw [←AdjoinRoot.mk_eq_zero,←AdjoinRoot.aeval_eq,map_sub,map_pow,aeval_X,Nat.card_eq_fintype_card,ZMod.card]
    exact sub_eq_zero.mpr fixed
  exact ⟨irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X poly,period_dvd_twice card ic vanish pos per,divides⟩

/-- The exact period divides twice the parameter degree. The entire reduced
minimal polynomial divides the D-th power of the period polynomial. -/
theorem period_degree {x:ℂ} (ic:IsIntegral ℤ x) {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i)) :
    let n := minimalPeriod (fn x) (orb x i)
    let D := (minpoly ℚ x).natDegree
    n∣2*D ∧ red (minpoly ℤ x)∣(red (critPoly n))^D := by
  let Q := red (minpoly ℤ x)
  let n := minimalPeriod (fn x) (orb x i)
  let T := red (critPoly n)
  have nz : Q≠0 := ((minpoly.monic ic).map _).ne_zero
  have dg : Q.natDegree=(minpoly ℚ x).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic]
    exact ((minpoly.monic ic).natDegree_map _).trans ((minpoly.monic ic).natDegree_map _).symm
  have claim (P:(ZMod 2)[X]) : P∣Q → n∣2*P.natDegree ∧ P∣T^P.natDegree := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => intro bad;exact (nz (zero_dvd_iff.mp bad)).elim
    | unit u hu =>
      intro _
      rw [natDegree_eq_zero_of_isUnit hu,mul_zero,pow_zero]
      exact ⟨dvd_zero _,hu.dvd⟩
    | mul a h ha irr ih =>
      intro dv
      have loc := factor_degree ic pos per irr ((dvd_mul_right h a).trans dv)
      obtain ⟨na,td⟩ := ih ((dvd_mul_left a h).trans dv)
      have hd := irr.natDegree_pos
      rw [natDegree_mul irr.ne_zero ha,mul_add,pow_add]
      exact ⟨dvd_add loc.2.1 na,mul_dvd_mul (loc.2.2.trans (dvd_pow_self _ hd.ne')) td⟩
  simpa only [←dg] using claim Q dvd_rfl

/-- A single equality, at times 2D and 4D, decides postcritical finiteness
in exact degree D. -/
theorem single_linear {x:ℂ} (positive:0<(minpoly ℚ x).natDegree) :
    let D := (minpoly ℚ x).natDegree
    repeats x ↔ orb x (4*D)=orb x (2*D) := by
  let D := (minpoly ℚ x).natDegree
  constructor
  · intro rep
    obtain ⟨s,hs,_,eq⟩ := (short_equation (D:=D) le_rfl).mp rep
    have per : IsPeriodicPt (fn x) (2*s) (orb x (2*D)) := by
      change (fn x)^[2*s] ((fn x)^[2*D] 0)=_
      rw [←iterate_add_apply,Nat.add_comm];exact eq
    have div := (period_degree (integral_repeat rep) (by omega : 0 < 2*s) per).1
    have big := isPeriodicPt_iff_minimalPeriod_dvd.mpr div
    change (fn x)^[2*D] ((fn x)^[2*D] 0)=_ at big
    rw [←iterate_add_apply] at big
    convert big using 2 <;> omega
  · intro eq
    change 0<D at positive
    exact ⟨2*D,4*D,by omega,eq.symm⟩
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic
private noncomputable abbrev delta (m k:ℕ) := critPoly (k+m)-critPoly k

private theorem delta_step (m k:ℕ) :
    delta m (k+1)=delta m k*(delta m k+C 2*critPoly k) := by
  unfold delta
  rw [show k+1+m=k+m+1 by omega,critPoly,critPoly]
  simp only [map_ofNat]
  ring

private theorem delta_mod (m k:ℕ) : red (delta m k)=(red (critPoly m))^(2^k) := by
  induction k with
  | zero => simp [delta,critPoly,red]
  | succ k ih =>
    change Polynomial.map _ (delta m (k+1))=_
    rw [delta_step,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
    change red (delta m k)*(red (delta m k)+C (2:ZMod 2)*_)=_
    rw [show (2:ZMod 2)=0 by decide,C_0,zero_mul,add_zero,ih,pow_succ,pow_mul,pow_two]

/-- Lifting divisibility from characteristic two extracts a factor of two
in the integral order generated by the parameter. -/
private theorem lift_two (Q P:ℤ[X]) (mon:Q.Monic) (div:red Q∣red P) :
    ∃T:ℤ[X],∀v:ℂ,aeval v Q=0 → aeval v P=2*aeval v T := by
  let R := P %ₘ Q
  have zero : red R=0 := by
    change Polynomial.map _ (P %ₘ Q)=0
    rw [map_modByMonic _ mon]
    exact (modByMonic_eq_zero_iff_dvd (mon.map _)).mpr div
  have coeff (j:ℕ) : (2:ℤ)∣R.coeff j := by
    apply (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp
    simpa [red,coeff_map] using congrArg (fun p:(ZMod 2)[X]=>p.coeff j) zero
  obtain ⟨T,e⟩ := (C_dvd_iff_dvd_coeff _ _).mpr coeff
  refine ⟨T,fun v hv=>?_⟩
  have eq := congrArg (aeval v) (modByMonic_add_div P Q)
  change aeval v (R+Q*(P /ₘ Q))=aeval v P at eq
  simpa only [e,map_add,map_mul,aeval_C,eq_intCast,Int.cast_ofNat,map_ofNat,hv,zero_mul,add_zero] using eq.symm

private theorem contract {x:ℂ} (ic:IsIntegral ℤ x) (T:ℤ[X])
    (small:∀v:ℂ,aeval v (minpoly ℤ x)=0 → ‖aeval v T‖≤1) (strict:‖aeval x T‖<1) : aeval x T=0 := by
  classical
  let Q := minpoly ℤ x
  let S := (Q.map (algebraMap ℤ ℂ)).roots
  have root (v:ℂ) (hv:v∈S) : aeval v Q=0 := by
    have eq := (mem_roots ((minpoly.monic ic).map (algebraMap ℤ ℂ)).ne_zero).mp hv
    simpa [Q,IsRoot,eval_map,aeval_def] using eq
  have mem : x∈S := (mem_roots ((minpoly.monic ic).map _).ne_zero).mpr
    (by simpa [IsRoot,eval_map,aeval_def,Q] using minpoly.aeval ℤ x)
  obtain ⟨U,eq⟩ := Multiset.exists_cons_of_mem mem
  have bound (L:Multiset ℂ) (incl:L≤S) : ‖(L.map (fun v=>aeval v T)).prod‖≤1 := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons z L ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      have a := small z (root z (Multiset.mem_of_le incl (by simp)))
      have b := ih ((Multiset.le_cons_self _ _).trans incl)
      exact (mul_le_mul a b (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have num : ‖(normInt Q T:ℂ)‖<1 := by
    rw [norm_product ℂ Q T (minpoly.monic ic)]
    change ‖(S.map (fun v=>aeval v T)).prod‖<1
    rw [eq,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    have b := bound U (eq ▸ Multiset.le_cons_self _ _)
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_lt (by simpa using strict)
  rw [Complex.norm_intCast] at num
  have z : |normInt Q T|<(1:ℤ) := by exact_mod_cast num
  have lim := abs_lt.mp z
  apply vanishes ic T
  change normInt Q T=0
  omega

private theorem inside {x:ℂ} (rep:repeats x) (tip:x≠ -2) (j:ℕ) : ‖orb x j‖<2 := by
  have ic := integral_repeat rep
  have b (k:ℕ) : ‖orb x k‖≤2 := MandelAxes.conjugate_disk ic rep (minpoly.aeval ℤ x) k
  have bx : ‖x‖≤2 := by simpa [orb,fn] using b 1
  apply lt_of_le_of_ne (b j)
  intro eq
  have next : ‖(orb x j)^2+x‖≤2 := by simpa only [orb,iterate_succ_apply',fn] using b (j+1)
  have sq : ‖(orb x j)^2‖≤‖(orb x j)^2+x‖+‖x‖ := by
    have h := norm_sub_le ((orb x j)^2+x) x
    rwa [show (orb x j)^2+x-x=(orb x j)^2 by ring] at h
  rw [norm_pow,eq] at sq
  have bx' : ‖x‖=2 := by nlinarith
  exact tip (MandelEscape.disk_tip bx' (by simpa [orb,fn,iterate_succ_apply'] using b 2))

/-- If the reduced minimal polynomial divides the 2^k-th power of the
m-th critical polynomial, reduction lifts the collision by time k+1.
The disk tip −2 is the only exception to the strict contraction step. -/
theorem lift_cycle {x:ℂ} (rep:repeats x) (tip:x≠ -2) {m k:ℕ}
    (dv:red (minpoly ℤ x)∣(red (critPoly m))^(2^k)) :
    orb x (k+1+m)=orb x (k+1) := by
  have ic := integral_repeat rep
  let Q := minpoly ℤ x
  obtain ⟨T,lifted⟩ := lift_two Q (delta m k) (minpoly.monic ic) (delta_mod m k ▸ dv)
  let U := T*(T+critPoly k)
  have eq (v:ℂ) (hv:aeval v Q=0) : orb v (k+1+m)-orb v (k+1)=4*aeval v U := by
    rw [←evaluate v (k+1+m),←evaluate v (k+1)]
    rw [←map_sub,show critPoly (k+1+m)-critPoly (k+1)=delta m (k+1) from rfl,
      delta_step,map_mul,map_add,map_mul,aeval_C,lifted v hv]
    simp only [U,map_mul,map_add,eq_intCast,Int.cast_ofNat]
    ring
  have scaled (v:ℂ) (hv:aeval v Q=0) :
      4*‖aeval v U‖≤‖orb v (k+1+m)‖+‖orb v (k+1)‖ := by
    have h := norm_sub_le (orb v (k+1+m)) (orb v (k+1))
    rw [eq v hv,norm_mul] at h
    simpa using h
  have sm (v:ℂ) (hv:aeval v Q=0) : ‖aeval v U‖≤1 := by
    linarith only [scaled v hv,MandelAxes.conjugate_disk ic rep hv (k+1+m),MandelAxes.conjugate_disk ic rep hv (k+1)]
  have strict : ‖aeval x U‖<1 := by
    linarith only [scaled x (minpoly.aeval ℤ x),inside rep tip (k+1+m),inside rep tip (k+1)]
  exact sub_eq_zero.mp (by rw [eq x (minpoly.aeval ℤ x),contract ic U sm strict,mul_zero])
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic

/-- A collision in characteristic zero must already be visible modulo two.
The converse holds at the next step for a finite orbit away from −2. -/
theorem necessary_mod {x:ℂ} (ic:IsIntegral ℤ x) {k m:ℕ}
    (hit:orb x (k+m)=orb x k) : red (minpoly ℤ x)∣(red (critPoly m))^(2^k) := by
  have z : aeval x (delta m k)=0 := by simp only [delta,map_sub,evaluate,hit,sub_self]
  rw [←delta_mod]
  exact Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd ic z)

/-- Once the eventual period is known, the least index giving a modular
collision determines the actual preperiod to within one iterate. -/
theorem modular_tail {x:ℂ} (rep:repeats x) (tip:x≠ -2) {m:ℕ}
    (ex:∃k:ℕ,orb x (k+m)=orb x k) :
    let valid : ℕ→Prop := fun k=>red (minpoly ℤ x)∣(red (critPoly m))^(2^k)
    ∃ k:ℕ, valid k ∧ (∀j:ℕ,j<k → ¬valid j) ∧
      (∀j:ℕ,j<k → orb x (j+m)≠orb x j) ∧ orb x (k+1+m)=orb x (k+1) := by
  classical
  let valid : ℕ→Prop := fun k=>red (minpoly ℤ x)∣(red (critPoly m))^(2^k)
  have e : ∃k,valid k := ex.imp (fun _ h=>necessary_mod (integral_repeat rep) h)
  let k := Nat.find e
  have vk := Nat.find_spec e
  exact ⟨k,vk,fun _ hj=>Nat.find_min e hj,
    fun _ hj h=>Nat.find_min e hj (necessary_mod (integral_repeat rep) h),lift_cycle rep tip vk⟩

private theorem tip_fixed (k:ℕ) : orb (-2:ℂ) (k+2)=2 := by
  induction k with
  | zero => norm_num [orb,fn,iterate_succ_apply']
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega,show orb (-2:ℂ) ((k+2)+1)=fn (-2:ℂ) (orb (-2:ℂ) (k+2))
      from iterate_succ_apply' _ _ _,ih]
    norm_num [fn]

/-- One equality of explicit iterates decides postcritical finiteness.
The first index grows logarithmically with the degree. The second exceeds
it by twice the exact degree. Positive degree excludes transcendental inputs. -/
theorem logarithmic_equation (x:ℂ) :
    let D := (minpoly ℚ x).natDegree
    let L := max 2 (Nat.clog 2 D+1)
    repeats x ↔ 0<D ∧ orb x (L+2*D)=orb x L := by
  let D := (minpoly ℚ x).natDegree
  let L := max 2 (Nat.clog 2 D+1)
  constructor
  · intro rep
    have ic := integral_repeat rep
    have positive : 0<D := minpoly.natDegree_pos (ic.tower_top (A:=ℚ))
    refine ⟨positive,?_⟩
    change orb x (L+2*D)=orb x L
    have ge : 2≤L := le_max_left _ _
    by_cases tip:x= -2
    · rw [tip,show L+2*D=(L+2*D-2)+2 by omega,tip_fixed,show L=(L-2)+2 by omega,tip_fixed]
    obtain ⟨s,hs,_,eq⟩ := (short_equation (D:=D) le_rfl).mp rep
    have per : IsPeriodicPt (fn x) (2*s) (orb x (2*D)) := by
      change (fn x)^[2*s] ((fn x)^[2*D] 0)=_
      rw [←iterate_add_apply,Nat.add_comm];exact eq
    obtain ⟨dv,power⟩ := period_degree ic (by omega : 0 < 2*s) per
    let n := minimalPeriod (fn x) (orb x (2*D))
    have g : Nat.clog 2 D+1≤L := le_max_right _ _
    have exponent : D≤2^(L-1) := (Nat.le_pow_clog (by decide : 1<2) D).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hit := lift_cycle rep tip (k:=L-1) (m:=n) (power.trans (pow_dvd_pow _ exponent))
    rw [Nat.sub_add_cancel (by omega : 1≤L)] at hit
    have period : IsPeriodicPt (fn x) n (orb x L) := by
      change (fn x)^[n] ((fn x)^[L] 0)=_
      rw [←iterate_add_apply,Nat.add_comm];exact hit
    have big := period.trans_dvd dv
    change (fn x)^[2*D] ((fn x)^[L] 0)=_ at big
    rw [←iterate_add_apply,Nat.add_comm] at big
    exact big
  · rintro ⟨hd,eq⟩
    exact ⟨L,L+2*D,by change 0<D at hd;omega,eq.symm⟩
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic
private theorem sum_pow {K:Type} [Field K] [CharP K 2] (w:K) (j:ℕ) :
    orb w j=∑i∈Finset.range j,w^(2^i) := by
  induction j with
  | zero => simp [orb]
  | succ j ih =>
    rw [show orb w (j+1)=(fn w)^[j] w by simp [orb,iterate_succ_apply,fn],shift,ih,Finset.sum_range_succ,add_comm]

private theorem binary_monic {h:(ZMod 2)[X]} (nz:h≠0) : h.Monic := by
  have nonzero := leadingCoeff_ne_zero.mpr nz
  change h.leadingCoeff=1
  have either : ∀v:ZMod 2,v=0 ∨ v=1 := by decide
  exact (either _).resolve_left nonzero

/-- The penultimate coefficient of any irreducible factor modulo two
determines whether the period is its degree or twice its degree. -/
theorem period_from_factor {x:ℂ} (ic:IsIntegral ℤ x) {i m:ℕ} (pos:0 < m)
    (per:IsPeriodicPt (fn x) m (orb x i)) {h:(ZMod 2)[X]} (irr:Irreducible h) (div:h∣red (minpoly ℤ x)) :
    minimalPeriod (fn x) (orb x i)=if h.nextCoeff=0 then h.natDegree else 2*h.natDegree := by
  classical
  let n := minimalPeriod (fn x) (orb x i)
  have loc := factor_degree ic pos per irr div
  letI : Fact (Irreducible h) := ⟨irr⟩
  let K := AdjoinRoot h
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  let w := AdjoinRoot.root h
  let b := AdjoinRoot.powerBasis irr.ne_zero
  letI : Fintype K := Fintype.ofEquiv _ b.basis.equivFun.symm.toEquiv
  have root : aeval w (minpoly ℤ x)=0 := by
    rw [←aeval_map_algebraMap (ZMod 2) w,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero];exact div
  have dim : Module.finrank (ZMod 2) K=h.natDegree := b.finrank
  have tr : Algebra.trace (ZMod 2) K w= -h.nextCoeff := by
    have z := b.trace_gen_eq_nextCoeff_minpoly 
    rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic (binary_monic irr.ne_zero)] at z
    exact z
  have eq := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K w
  rw [dim,Nat.card_eq_fintype_card,ZMod.card,←sum_pow,tr] at eq
  have yes : n∣h.natDegree ↔ h.nextCoeff=0 := by
    rw [←isPeriodicPt_iff_minimalPeriod_dvd,period_iff ic root pos per]
    change orb w h.natDegree=0 ↔ _
    rw [←eq,map_neg,neg_eq_zero,map_eq_zero]
  split_ifs with zero
  · exact Nat.dvd_antisymm (yes.mpr zero) loc.1
  obtain ⟨u,eu⟩ := loc.1
  have dpos := irr.natDegree_pos
  have hdu : u∣2 := by
    obtain ⟨v,hv⟩ := loc.2.1
    refine ⟨v,Nat.eq_of_mul_eq_mul_left dpos ?_⟩
    simpa only [eu,mul_assoc,mul_left_comm,mul_comm] using hv
  rcases (Nat.dvd_prime Nat.prime_two).mp hdu with one|two
  · have same : n=h.natDegree := by simpa only [one,mul_one] using eu
    exact (zero (yes.mp (same ▸ dvd_rfl))).elim
  · simpa only [two,mul_comm] using eu

/-- The trace coefficient of the full parameter polynomial records the
parity of twice the degree divided by the exact eventual period. -/
theorem period_parity {x:ℂ} (ic:IsIntegral ℤ x) {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i)) :
    let n := minimalPeriod (fn x) (orb x i)
    let D := (minpoly ℚ x).natDegree
    ∃u:ℕ,2*D=n*u ∧ (u:ZMod 2)=(red (minpoly ℤ x)).nextCoeff := by
  let Q := red (minpoly ℤ x)
  let n := minimalPeriod (fn x) (orb x i)
  have nz : Q≠0 := ((minpoly.monic ic).map _).ne_zero
  have dg : Q.natDegree=(minpoly ℚ x).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic]
    exact ((minpoly.monic ic).natDegree_map _).trans ((minpoly.monic ic).natDegree_map _).symm
  have claim (P:(ZMod 2)[X]) : P∣Q → ∃u:ℕ,2*P.natDegree=n*u ∧ (u:ZMod 2)=P.nextCoeff := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => intro bad;exact (nz (zero_dvd_iff.mp bad)).elim
    | unit u hu =>
      intro _
      have deg := natDegree_eq_zero_of_isUnit hu
      exact ⟨0,by simp [deg],by simp [Polynomial.nextCoeff,deg]⟩
    | mul a h ha irr ih =>
      intro dvd
      have loc := period_from_factor ic pos per irr ((dvd_mul_right _ _).trans dvd)
      change n=_ at loc
      obtain ⟨v,ev,par⟩ := ih ((dvd_mul_left _ _).trans dvd)
      rw [natDegree_mul irr.ne_zero ha,mul_add,(binary_monic irr.ne_zero).nextCoeff_mul (binary_monic ha),ev]
      by_cases zero:h.nextCoeff=0
      · rw [if_pos zero] at loc
        exact ⟨2+v,by rw [←loc,mul_add];ring,by rw [zero,←par,Nat.cast_add,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide]⟩
      · rw [if_neg zero] at loc
        have one : h.nextCoeff=1 := (show ∀t:ZMod 2,t=0 ∨ t=1 by decide) _ |>.resolve_left zero
        exact ⟨1+v,by rw [←loc,mul_add,mul_one],by simp [one,←par]⟩
  simpa only [←dg] using claim Q dvd_rfl
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic

private theorem degree_iff_even {x:ℂ} (ic:IsIntegral ℤ x) {i m:ℕ} (pos:0 < m)
    (per:IsPeriodicPt (fn x) m (orb x i)) :
    minimalPeriod (fn x) (orb x i)∣(minpoly ℚ x).natDegree ↔ (red (minpoly ℤ x)).nextCoeff=0 := by
  obtain ⟨u,eq,trace⟩ := period_parity ic pos per
  let n := minimalPeriod (fn x) (orb x i)
  let D := (minpoly ℚ x).natDegree
  change 2*D=n*u at eq
  have np : 0<n := per.minimalPeriod_pos pos
  rw [←trace,ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    change D=n*v at hv
    refine ⟨v,Nat.eq_of_mul_eq_mul_left np ?_⟩
    rw [←eq,hv];ring
  · rintro ⟨v,hv⟩
    refine ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
    rw [eq,hv];ring

/-- When the trace coefficient is even the cycle length divides D. When it
is odd, the cycle length divides 2D and does not divide D. -/
theorem trace_equation (x:ℂ) :
    let D := (minpoly ℚ x).natDegree
    let L := max 2 (Nat.clog 2 D+1)
    let e := if (red (minpoly ℤ x)).nextCoeff=0 then D else 2*D
    repeats x ↔ 0<D ∧ orb x (L+e)=orb x L := by
  let D := (minpoly ℚ x).natDegree
  let L := max 2 (Nat.clog 2 D+1)
  constructor
  · intro rep
    obtain ⟨hd,hit⟩ := (logarithmic_equation x).mp rep
    refine ⟨hd,?_⟩
    split_ifs with even
    · have per : IsPeriodicPt (fn x) (2*D) (orb x L) := by
        change (fn x)^[2*D] ((fn x)^[L] 0)=_
        rw [←iterate_add_apply,Nat.add_comm];exact hit
      have pos : 0 < 2*D := by change 0<D at hd;omega
      have cut := isPeriodicPt_iff_minimalPeriod_dvd.mpr ((degree_iff_even (integral_repeat rep) pos per).mpr even)
      change (fn x)^[D] ((fn x)^[L] 0)=_ at cut
      rw [←iterate_add_apply,Nat.add_comm] at cut
      exact cut
    · exact hit
  · rintro ⟨hd,hit⟩
    change 0<D at hd
    split_ifs at hit
    · exact ⟨L,L+D,by omega,hit.symm⟩
    · exact ⟨L,L+2*D,by omega,hit.symm⟩

/-- For positive degree the exact candidate period is read off from any
single irreducible factor of the reduction modulo two. -/
theorem factor_equation {x:ℂ} {h:(ZMod 2)[X]} (irr:Irreducible h)
    (div:h∣red (minpoly ℤ x)) :
    let L := max 2 (Nat.clog 2 (minpoly ℚ x).natDegree+1)
    let n := if h.nextCoeff=0 then h.natDegree else 2*h.natDegree
    repeats x ↔ orb x (L+n)=orb x L := by
  let D := (minpoly ℚ x).natDegree
  let L := max 2 (Nat.clog 2 D+1)
  let n := if h.nextCoeff=0 then h.natDegree else 2*h.natDegree
  constructor
  · intro rep
    obtain ⟨hd,hit⟩ := (logarithmic_equation x).mp rep
    have per : IsPeriodicPt (fn x) (2*D) (orb x L) := by
      change (fn x)^[2*D] ((fn x)^[L] 0)=_
      rw [←iterate_add_apply,Nat.add_comm];exact hit
    have eq := period_from_factor (integral_repeat rep) (by change 0<D at hd;omega : 0 < 2*D) per irr div
    have exactPer := isPeriodicPt_minimalPeriod (fn x) (orb x L)
    rw [eq] at exactPer
    change (fn x)^[n] ((fn x)^[L] 0)=_ at exactPer
    rw [←iterate_add_apply,Nat.add_comm] at exactPer
    exact exactPer
  · intro hit
    have hn : 0<n := by dsimp only [n];split <;> have := irr.natDegree_pos <;> omega
    exact ⟨L,L+n,by omega,hit.symm⟩
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic

/-- A collision after one further iterate forces a modular collision already
at the preceding iterate: the two parents are equal up to sign. -/
private theorem previous_mod {x:ℂ} (ic:IsIntegral ℤ x) {k m:ℕ}
    (hit:orb x (k+1+m)=orb x (k+1)) : red (minpoly ℤ x)∣(red (critPoly m))^(2^k) := by
  have sq : (orb x (k+m))^2=(orb x k)^2 := by
    rw [show k+1+m=(k+m)+1 by omega] at hit
    exact add_right_cancel (by simpa only [orb,iterate_succ_apply',fn] using hit :
      (orb x (k+m))^2+x=(orb x k)^2+x)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with same|opposite
  · exact necessary_mod ic same
  have z : aeval x (critPoly (k+m)+critPoly k)=0 := by rw [map_add,evaluate,evaluate,opposite,neg_add_cancel]
  have div := Polynomial.map_dvd (algebraMap ℤ (ZMod 2)) (minpoly.isIntegrallyClosed_dvd ic z)
  rw [←delta_mod]
  have eq : red (delta m k)=red (critPoly (k+m)+critPoly k) := by
    change (critPoly (k+m)-critPoly k).map _=(critPoly (k+m)+critPoly k).map _
    rw [Polynomial.map_sub,Polynomial.map_add,sub_eq_add_neg,CharTwo.neg_eq]
  rw [eq];exact div

private theorem trace_squarefree {m:ℕ} (pos:0 < m) : Squarefree (red (critPoly m)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply Polynomial.Separable.squarefree
  change IsCoprime _ (derivative _)
  have d : derivative (red (critPoly (r+1)))=1 := by
    rw [critPoly,red,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,derivative_add,derivative_sq,derivative_X]
    simp only [show (2:ZMod 2)=0 from rfl,C_0,zero_mul,zero_add]
  rw [d];exact isCoprime_one_right

/-- For a finite critical orbit away from the disk tip, the first collision
is completely determined by the multiplicities of the factors at two.
At time k+1 the cycle has been reached precisely when every multiplicity
is at most 2^k. -/
theorem tail_from_multiplicities {x:ℂ} (rep:repeats x) (tip:x≠ -2)
    {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i)) (k:ℕ) :
    let n := minimalPeriod (fn x) (orb x i)
    orb x (k+1+n)=orb x (k+1) ↔
      ∀h:(ZMod 2)[X],Irreducible h → emultiplicity h (red (minpoly ℤ x))≤(2^k:ℕ) := by
  let n := minimalPeriod (fn x) (orb x i)
  have ic := integral_repeat rep
  let Q := red (minpoly ℤ x)
  let T := red (critPoly n)
  have nz : Q≠0 := ((minpoly.monic ic).map _).ne_zero
  have sf : Squarefree T := trace_squarefree (per.minimalPeriod_pos pos)
  have criterion : Q∣T^(2^k) ↔ ∀h:(ZMod 2)[X], Irreducible h → emultiplicity h Q≤(2^k:ℕ) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le nz]
    constructor
    · intro yes h irr
      have cap := ((squarefree_iff_emultiplicity_le_one _).mp sf h).resolve_right irr.not_isUnit
      have le := yes h irr.prime
      rw [emultiplicity_pow irr.prime] at le
      exact le.trans (by simpa only [mul_one] using mul_le_mul_right cap _)
    · intro all h prime
      by_cases hd:h∣Q
      · have dv : h∣T := (factor_degree ic pos per prime.irreducible hd).2.2
        have lo : (1:ℕ∞)≤emultiplicity h T := by
          exact (pow_dvd_iff_le_emultiplicity (k:=1)).mp (by simpa using dv)
        rw [emultiplicity_pow prime]
        exact (all h prime.irreducible).trans (by simpa only [mul_one] using mul_le_mul_right lo _)
      · simp [emultiplicity_eq_zero.mpr hd]
  exact ⟨fun hit=>criterion.mp (previous_mod ic hit),fun h=>lift_cycle rep tip (criterion.mpr h)⟩

/-- Except at −2, zero is itself periodic exactly when the reduced
parameter polynomial is squarefree. -/
theorem periodic_iff_squarefree {x:ℂ} (rep:repeats x) (tip:x≠ -2) :
    (∃m:ℕ,0 < m ∧ orb x m=0) ↔ Squarefree (red (minpoly ℤ x)) := by
  have ic := integral_repeat rep
  constructor
  · rintro ⟨m,hm,h⟩
    have zero : aeval x (critPoly m)=0 := (evaluate x m).trans h
    exact (trace_squarefree hm).squarefree_of_dvd (Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd ic zero))
  · intro sf
    obtain ⟨i,j,less,hit⟩ := show repeats x from rep
    let m := j-i
    have pos : 0 < m := by dsimp [m];omega
    have per : IsPeriodicPt (fn x) m (orb x i) := by
      change (fn x)^[m] ((fn x)^[i] 0)=_
      rw [←iterate_add_apply,show m+i=j from Nat.sub_add_cancel less.le];exact hit.symm
    let n := minimalPeriod (fn x) (orb x i)
    have np : 0 < n := per.minimalPeriod_pos pos
    obtain ⟨_,pow⟩ := period_degree ic pos per
    have dv : red (minpoly ℤ x)∣red (critPoly n) :=
      (sf.dvd_pow_iff_dvd (minpoly.natDegree_pos (ic.tower_top (A:=ℚ))).ne').mp pow
    have t := lift_cycle rep tip (m:=n) (k:=0) (by simpa using dv)
    have sq : (orb x n)^2=(0:ℂ)^2 := by
      change orb x (1+n)=orb x 1 at t
      rw [Nat.add_comm] at t
      simpa only [orb,iterate_succ_apply',fn,iterate_zero_apply,add_left_inj] using t
    exact ⟨n,np,by simpa using sq⟩
end MandelReductionCycle

namespace MandelReductionCycle
open Function Polynomial MandelQuadratic

/-- For a finite critical orbit other than the endpoint −2, the largest
multiplicity of a factor of the minimal polynomial modulo two gives the
exact preperiod. Multiplicity one means zero is already periodic. -/
theorem exact_preperiod {x:ℂ} (rep:repeats x) (tip:x≠ -2)
    {i m:ℕ} (pos:0 < m) (per:IsPeriodicPt (fn x) m (orb x i))
    (e:ℕ) (upper:∀h:(ZMod 2)[X],Irreducible h → emultiplicity h (red (minpoly ℤ x))≤e)
    (attained:∃h:(ZMod 2)[X],Irreducible h ∧ emultiplicity h (red (minpoly ℤ x))=e) (j:ℕ) :
    let n := minimalPeriod (fn x) (orb x i)
    orb x (j+n)=orb x j ↔ (if e≤1 then 0 else Nat.clog 2 e+1)≤j := by
  let n := minimalPeriod (fn x) (orb x i)
  have step (k:ℕ) : orb x (k+1+n)=orb x (k+1) ↔ e≤2^k := by
    refine (tail_from_multiplicities rep tip pos per k).trans ?_
    obtain ⟨h,irr,eq⟩ := attained
    constructor
    · intro all
      have le := all h irr
      rw [eq] at le
      exact_mod_cast le
    · intro le h irr
      exact (upper h irr).trans (by exact_mod_cast le)
  change orb x (j+n)=orb x j ↔ _
  cases j with
  | zero =>
    have origin : orb x (1+n)=orb x 1 ↔ orb x (0+n)=orb x 0 := by
      rw [Nat.add_comm 1 n]
      simp [orb,iterate_succ_apply',fn]
    refine origin.symm.trans ((step 0).trans ?_)
    by_cases small:e≤1 <;> simp [small]
  | succ k =>
    rw [step k]
    by_cases small:e≤1
    · simp [small,small.trans (Nat.one_le_pow _ _ (by decide : 0<2))]
    · simp [small,Nat.clog_le_iff_le_pow (by decide : 1<2)]
end MandelReductionCycle


namespace MandelQuintic
open Polynomial Function
private abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev V := F × F × F × F × F
private def bump (q v:V) : V :=
  let (a,b,c,d,e) := q
  let (u,w,s,t,h) := v
  (-a*h,u-b*h,w-c*h,s-d*h,t-e*h)
private def mix (a:F) (v w:V) : V :=
  let (v₀,v₁,v₂,v₃,v₄) := v
  let (w₀,w₁,w₂,w₃,w₄) := w
  (a*v₀+w₀,a*v₁+w₁,a*v₂+w₂,a*v₃+w₃,a*v₄+w₄)
private def plusConst (a:F) (v:V) : V := (v.1+a,v.2)
private def times (q v w:V) : V :=
  let (a,b,c,d,e) := v
  mix a w (bump q (mix b w (bump q (mix c w (bump q (mix d w (bump q (mix e w 0))))))))
private def iter (q:V) : ℕ → V
  | 0 => 0
  | n+1 => mix 1 (0,1,0,0,0) (times q (iter q n) (iter q n))
private def horner (q:V) : List F → V
  | [] => 0
  | a::s => plusConst a (bump q (horner q s))
private def good (q:V) : Bool :=
  decide (iter q 10 ≠ 0) && decide (horner q [2,2,4,6,6,6,4,1] ≠ 0) &&
    decide (horner q [1,0,0,0,4,6,6,4,1] ≠ 0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem no_divisor (a b c d e:F) : good (a,b,c,d,e)=true := by
  revert b c d e
  fin_cases a <;> decide +kernel
end MandelQuintic

namespace MandelQuintic
open Polynomial Function
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable def form (v:V) : F[X] :=
  let (a,b,c,d,e) := v
  C a + C b*X + C c*X^2 + C d*X^3 + C e*X^4
private noncomputable def monicForm (q:V) : F[X] := X^5+form q
private def coeffs (Q:F[X]) : V := (Q.coeff 0,Q.coeff 1,Q.coeff 2,Q.coeff 3,Q.coeff 4)
private theorem reconstruct {Q:F[X]} (mon:Q.IsMonicOfDegree 5) : monicForm (coeffs Q)=Q := by
  conv_rhs => rw [← Polynomial.sum_C_mul_X_pow_eq Q]
  rw [Polynomial.sum_over_range' Q (by simp) (n:=6) (by rw [mon.natDegree_eq];decide)]
  have lead : Q.coeff 5=1 := by simpa only [mon.natDegree_eq] using (show Q.coeff Q.natDegree=1 from mon.monic)
  simp [monicForm,coeffs,form,Finset.sum_range_succ,lead]
  ring
private theorem small {v:V} : (form v).natDegree≤4 := by
  obtain ⟨a,b,c,d,e⟩ := v
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  simp [form,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,show n≠0 by omega,show 1≠n by omega,show n≠2 by omega,show n≠3 by omega,show n≠4 by omega]
private theorem recover (v:V) : coeffs (form v)=v := by
  obtain ⟨a,b,c,d,e⟩ := v
  simp [coeffs,form,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
private noncomputable def value (q v:V) := AdjoinRoot.mk (monicForm q) (form v)
private theorem val_zero (q:V) : value q 0=0 := by simp [value,form]
private theorem inject_zero {Q:F[X]} (mon:Q.IsMonicOfDegree 5) {v:V} (hv:value (coeffs Q) v=0) : v=0 := by
  have dv : Q∣form v := by
    rw [←reconstruct mon,←AdjoinRoot.mk_eq_zero]
    exact hv
  have van : form v=0 := by
    by_contra nz
    have le := Polynomial.natDegree_le_of_dvd dv nz
    have := small (v:=v)
    rw [mon.natDegree_eq] at le
    omega
  rw [←recover v,van]
  simp [coeffs]
private theorem bump_sound (q v:V) :
    value q (bump q v)=AdjoinRoot.root (monicForm q)*value q v := by
  rw [value,value,AdjoinRoot.root,←map_mul,AdjoinRoot.mk_eq_mk]
  obtain ⟨a,b,c,d,e⟩ := q
  obtain ⟨u,w,s,t,h⟩ := v
  exact ⟨-C h,by simp only [form,monicForm,bump,map_neg,map_mul,map_sub];ring⟩
private theorem mix_sound (q v w:V) (a:F) :
    value q (mix a v w)=AdjoinRoot.of (monicForm q) a*value q v+value q w := by
  obtain ⟨u₀,u₁,u₂,u₃,u₄⟩ := v
  obtain ⟨w₀,w₁,w₂,w₃,w₄⟩ := w
  change AdjoinRoot.mk _ _=AdjoinRoot.mk _ (C a)*AdjoinRoot.mk _ _+AdjoinRoot.mk _ _
  rw [←map_mul,←map_add]
  congr 1
  simp only [mix,form,map_mul,map_add];ring
private theorem times_sound (q v w:V) : value q (times q v w)=value q v*value q w := by
  obtain ⟨a,b,c,d,e⟩ := v
  simp only [times,mix_sound,bump_sound,val_zero,add_zero]
  simp only [value,form,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  ring
private theorem iter_sound (q:V) (n:ℕ) : value q (iter q n)=MandelReductionCycle.orb (AdjoinRoot.root (monicForm q)) n := by
  induction n with
  | zero => exact val_zero q
  | succ n ih =>
    rw [iter,mix_sound,times_sound,ih]
    simp only [map_one,one_mul,MandelReductionCycle.orb,iterate_succ_apply',MandelReductionCycle.fn]
    have h : value q (0,1,0,0,0)=AdjoinRoot.root (monicForm q) := by simp [value,form]
    rw [h];ring
end MandelQuintic

namespace MandelQuintic
open Function Polynomial MandelReductionCycle MandelQuadratic
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable def integerPoly : List ℤ → ℤ[X]
  | [] => 0
  | a::s => C a+X*integerPoly s
private theorem horner_sound (q:V) (s:List ℤ) :
    value q (horner q (s.map fun a:ℤ=>(a:F))) =
      AdjoinRoot.mk (monicForm q) ((integerPoly s).map (algebraMap ℤ F)) := by
  induction s with
  | nil => simp [horner,integerPoly,val_zero]
  | cons a s ih =>
    have add (y:F) (v:V) : value q (plusConst y v) = value q v + AdjoinRoot.of (monicForm q) y := by
      obtain ⟨u,w,t,b,c⟩ := v
      simp only [value,plusConst,form,map_add,map_mul,map_pow,AdjoinRoot.mk_C]
      ring
    simp only [List.map_cons,horner,add,bump_sound,ih,integerPoly,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    rw [add_comm];rfl
private def seven : List ℤ := [2,2,4,6,6,6,4,1]
private def eight : List ℤ := [1,0,0,0,4,6,6,4,1]
private theorem sieve {x:ℂ} (ic:IsIntegral ℤ x) (deg:(minpoly ℚ x).natDegree=5) :
    orb x 10≠0 ∧ aeval x (integerPoly seven)≠0 ∧ aeval x (integerPoly eight)≠0 := by
  let Q := (minpoly ℤ x).map (algebraMap ℤ F)
  have mon : Q.IsMonicOfDegree 5 := ⟨by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,(minpoly.monic ic).natDegree_map] at deg
    exact ((minpoly.monic ic).natDegree_map _).trans deg, (minpoly.monic ic).map _⟩
  let q := coeffs Q
  have test := no_divisor q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  change good q=true at test
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at test
  have maps (P:ℤ[X]) (ev:aeval x P=0) :
      AdjoinRoot.mk (monicForm q) (P.map (algebraMap ℤ F))=0 := by
    rw [AdjoinRoot.mk_eq_zero,show monicForm q=Q from reconstruct mon]
    exact Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd ic ev)
  refine ⟨fun h=>test.1.1 (inject_zero mon ?_),fun h=>test.1.2 (inject_zero mon ?_),
    fun h=>test.2 (inject_zero mon ?_)⟩
  · rw [iter_sound,←evaluate,←aeval_map_algebraMap F,AdjoinRoot.aeval_eq]
    exact maps _ ((evaluate x 10).trans h)
  · exact (horner_sound q seven).trans (maps _ h)
  · exact (horner_sound q eight).trans (maps _ h)

set_option maxHeartbeats 800000 in
private theorem short_excluded {x:ℂ} (ic:IsIntegral ℤ x) (deg:(minpoly ℚ x).natDegree=5) :
    orb x 6≠orb x 4 := by
  intro hit
  have z : aeval x (critPoly 6-critPoly 4)=0 := by rw [map_sub,evaluate,evaluate,hit,sub_self]
  have fact : critPoly 6-critPoly 4 =
      X^5*(X+1)^3*(X+2)*(X^2+1)*(X^3+2*X^2+2*X+2)*(X^3+X^2-X+1)*
        integerPoly seven*integerPoly eight := by
    simp only [critPoly,seven,eight,integerPoly,C_ofNat,C_1,C_0]
    ring
  rw [fact] at z
  simp only [map_mul,mul_eq_zero,pow_eq_zero_iff (by decide : 5≠0),
    pow_eq_zero_iff (by decide : 3≠0),map_pow] at z
  have low (P:ℤ[X]) (d:P.natDegree<5) (nz:P≠0) (ev:aeval x P=0) : False := by
    have le := Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd ic ev) nz
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,(minpoly.monic ic).natDegree_map] at deg
    omega
  obtain ⟨_,s,t⟩ := sieve ic deg
  rcases z with (short|s7)|s8
  · rcases short with ((((h|h)|h)|h)|h)|h
    all_goals apply low _ _ _ h
    all_goals first | compute_degree! | (intro eq; have bad := congrArg (Polynomial.eval (1:ℤ)) eq; norm_num at bad)
  · exact s s7
  · exact t s8
end MandelQuintic

namespace MandelQuintic
open Function Polynomial MandelReductionCycle MandelQuadratic

/-- No quadratic map with a quintic parameter has a finite critical orbit.
At two, its cycle has period dividing ten. A period divisible by five forces
the reduced quintic to be irreducible and hence zero to be periodic. The two
possible orbit equations are then excluded by the degree-five sieve. -/
theorem no_degree_five {x:ℂ} (deg:(minpoly ℚ x).natDegree=5) : ¬repeats x := by
  intro rep
  have ic := integral_repeat rep
  have noShort := short_excluded ic deg
  have tip : x≠ -2 := by
    intro bad
    apply noShort
    rw [bad,show 6=4+2 by decide,tip_fixed,show 4=2+2 by decide,tip_fixed]
  have hit := ((logarithmic_equation x).mp rep).2
  rw [deg] at hit
  change orb x (4+10)=orb x 4 at hit
  have per : IsPeriodicPt (fn x) 10 (orb x 4) := by
    change (fn x)^[10] ((fn x)^[4] 0)=_
    rw [←iterate_add_apply];exact hit
  let n := minimalPeriod (fn x) (orb x 4)
  have dn : n∣10 := per.minimalPeriod_dvd
  have long : 5∣n := by
    by_contra no
    have little : n∣2 := by
      have bounded (j:ℕ) (le:j≤10) (dv:j∣10) (ne:¬5∣j) : j∣2 := by
        interval_cases j <;> norm_num at *
      exact bounded n (Nat.le_of_dvd (by decide) dn) dn no
    have cut := (isPeriodicPt_minimalPeriod (fn x) (orb x 4)).trans_dvd little
    change (fn x)^[2] ((fn x)^[4] 0)=_ at cut
    rw [←iterate_add_apply] at cut;exact noShort cut
  let Q := (minpoly ℤ x).map (algebraMap ℤ (ZMod 2))
  have mon : Q.Monic := (minpoly.monic ic).map _
  have degree : Q.natDegree=5 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ic,(minpoly.monic ic).natDegree_map] at deg
    exact ((minpoly.monic ic).natDegree_map _).trans deg
  have unit : ¬IsUnit Q := fun u=>by have := natDegree_eq_zero_of_isUnit u;omega
  obtain ⟨h,irr,div⟩ := WfDvdMonoid.exists_irreducible_factor unit mon.ne_zero
  have d2 := (factor_degree ic (by decide : 0<10) per irr div).2.1
  have five : 5∣h.natDegree := ((by decide : Nat.Prime 5).dvd_mul.mp (long.trans d2)).resolve_left (by decide)
  have hd := Nat.le_of_dvd irr.natDegree_pos five
  have eq := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff div (degree ▸ hd)
    ((binary_monic irr.ne_zero).leadingCoeff.trans mon.leadingCoeff.symm)
  have sf : Squarefree Q := eq ▸ irr.squarefree
  obtain ⟨r,hr,period⟩ := (periodic_iff_squarefree rep tip).mpr sf
  exact (sieve ic deg).1 (isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
    (f:=fn x) (x:=0) (n:=4) ⟨r,hr,period⟩ per)

/-- The complete list of postcritically finite parameters through degree
five still consists of the rational, quadratic and cubic cases. -/
theorem classification (x:ℂ) (deg:(minpoly ℚ x).natDegree≤5) :
    repeats x ↔ MandelCubic.listed x := by
  by_cases low:(minpoly ℚ x).natDegree≤4
  · exact MandelQuartic.classification x low
  exact ⟨fun h=>(no_degree_five (by omega) h).elim,MandelCubic.sufficient⟩
end MandelQuintic

namespace MandelQuintic
open Polynomial Function MandelReductionCycle MandelQuadratic
private abbrev K := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private noncomputable def reducedSix : K[X] := X^6+2*X^2+1
private theorem reduced_irred : Irreducible reducedSix := by
  have degree : reducedSix.natDegree=6 := by unfold reducedSix;compute_degree!
  apply (Polynomial.irreducible_iff_lt_natDegree_lt (fun eq=>by simp [eq] at degree)
    (fun u=>by have := natDegree_eq_zero_of_isUnit u;omega)).mpr
  intro p mon small divides
  rw [Finset.mem_Ioc,degree] at small
  obtain ⟨h,irr,dh⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun u=>small.1.ne' (natDegree_eq_zero_of_isUnit u)) mon.ne_zero
  have lo := irr.natDegree_pos
  have hi := (natDegree_le_of_dvd dh mon.ne_zero).trans small.2
  have dv := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl h.natDegree)
  rw [Nat.card_eq_fintype_card,ZMod.card] at dv
  have zero : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  have stop (j:ℕ) (eq:h.natDegree=j) (cop:IsCoprime reducedSix (X^3^j-X)) : False := by
    rw [eq] at dv
    exact irr.not_isUnit (cop.isUnit_of_dvd' (dh.trans divides) dv)
  have choices : h.natDegree=1 ∨ h.natDegree=2 ∨ h.natDegree=3 := by omega
  rcases choices with e|e|e
  · apply stop 1 e
    refine ⟨1,2*X+2*X^3,?_⟩
    unfold reducedSix
    linear_combination (X^6)*zero
  · apply stop 2 e
    refine ⟨1+2*X^2+X^4+X^6+2*X^8,X+2*X^3+X^5,?_⟩
    unfold reducedSix
    linear_combination (X^2+X^4+X^6+2*X^8+2*X^10+X^12+X^14)*zero
  · apply stop 3 e
    refine ⟨1+2*X^2+2*X^4+X^8+2*X^10+2*X^12+X^14+2*X^16+2*X^20+X^26,X+2*X^5,?_⟩
    unfold reducedSix
    linear_combination (X^2+2*X^4+X^6+X^8+2*X^10+2*X^12+2*X^14+2*X^16+2*X^18+X^20+2*X^22+X^26+X^28+X^32)*zero

private noncomputable def centerPoly : ℤ[X] := X^6+3*X^5+3*X^4+3*X^3+2*X^2+1
private theorem centerMon : centerPoly.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (n:=6)
  · unfold centerPoly;compute_degree!
  · norm_num [centerPoly,coeff_add,coeff_X_pow,coeff_ofNat_mul,coeff_one]
private theorem centerIrr : Irreducible centerPoly := by
  apply centerMon.irreducible_of_irreducible_map (algebraMap ℤ K)
  have three : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  simpa [centerPoly,reducedSix,three] using reduced_irred

private theorem eval_four (x:ℂ) : orb x 4=orb x 2*aeval x centerPoly := by
  have fac : critPoly 4=critPoly 2*centerPoly := by simp only [critPoly,centerPoly];ring
  rw [←evaluate,fac,map_mul,evaluate]
private theorem center_degree {x:ℂ} (rt:aeval x centerPoly=0) : (minpoly ℚ x).natDegree=6 := by
  let Q := centerPoly.map (algebraMap ℤ ℚ)
  have qm : Q.Monic := centerMon.map _
  have qi : Irreducible Q := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast centerMon.isPrimitive).mp centerIrr
  have root : aeval x Q=0 := by simpa only [Q,aeval_map_algebraMap] using rt
  rw [←minpoly.eq_of_irreducible_of_monic qi root qm,centerMon.natDegree_map]
  unfold centerPoly;compute_degree!

/-- Zero has exact period four precisely at the roots of the primitive
period-four sextic. Every such parameter has degree six over the rationals. -/
theorem period_four (x:ℂ) : minimalPeriod (fn x) 0=4 ↔ aeval x centerPoly=0 := by
  constructor
  · intro per
    have hit := (isPeriodicPt_minimalPeriod (fn x) 0).eq
    rw [per] at hit
    change orb x 4=0 at hit
    rcases mul_eq_zero.mp ((eval_four x).symm.trans hit) with early|zero
    · have two : IsPeriodicPt (fn x) 2 0 := early
      have dv := two.minimalPeriod_dvd
      rw [per] at dv;norm_num at dv
    · exact zero
  · intro rt
    have hit : IsPeriodicPt (fn x) 4 0 := by
      change orb x 4=0;rw [eval_four,rt,mul_zero]
    have no : ¬IsPeriodicPt (fn x) 2 0 := by
      intro two
      change orb x 2=0 at two
      have eq : x*(x+1)=0 := by
        simp only [orb,iterate_succ_apply',iterate_zero_apply,fn,zero_pow (by decide : 2≠0),zero_add] at two
        linear_combination two
      rcases mul_eq_zero.mp eq with z|z
      · subst x;norm_num [centerPoly,map_ofNat] at rt
      · have : x= -1 := by linear_combination z
        rw [this] at rt;norm_num [centerPoly,map_ofNat] at rt
    let n := minimalPeriod (fn x) 0
    have dv : n∣4 := hit.minimalPeriod_dvd
    have small := Nat.le_of_dvd (by decide : 0<4) dv
    have ne : ¬n∣2 := fun d=>no (isPeriodicPt_iff_minimalPeriod_dvd.mpr d)
    have only (j:ℕ) (le:j≤4) (div:j∣4) (exc:¬j∣2) : j=4 := by interval_cases j <;> norm_num at *
    exact only n small dv ne

/-- Degree six is attained immediately after the degree-four and
degree-five gaps. -/
theorem degree_six_example : ∃x:ℂ,(minpoly ℚ x).natDegree=6 ∧ minimalPeriod (fn x) 0=4 := by
  let Q := centerPoly.map (algebraMap ℤ ℂ)
  have d : centerPoly.natDegree=6 := by unfold centerPoly;compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree (centerMon.map _).ne_zero,centerMon.natDegree_map,d];decide)
  have rt : aeval x centerPoly=0 := by simpa only [Q,IsRoot.def,eval_map_algebraMap] using hx
  exact ⟨x,center_degree rt,(period_four x).mpr rt⟩
/-- Each root of the explicit sextic supplies a finite critical orbit. -/
theorem center_repeats {x:ℂ} (root:x^6+3*x^5+3*x^4+3*x^3+2*x^2+1=0) : repeats x := by
  have rt : aeval x centerPoly=0 := by simpa only [centerPoly,map_add,map_mul,map_pow,map_ofNat,
    aeval_X,map_one] using root
  exact ⟨0,4,by decide,(by rw [eval_four,rt,mul_zero];rfl : orb x 4=orb x 0).symm⟩
end MandelQuintic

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

/-- The quadratic parameters of degree at most two with finite critical orbit. -/
theorem postcritically_finite_degree_two (c : ℂ) (deg : (minpoly ℚ c).natDegree ≤ 2) :
    (∃ i j : ℕ, i < j ∧ (fun z : ℂ => z^2+c)^[i] 0 = (fun z : ℂ => z^2+c)^[j] 0) ↔
      c = 0 ∨ c = -1 ∨ c = -2 ∨ c = Complex.I ∨ c = -Complex.I :=
  MandelQuadratic.classification (fun r => (real_slice r).mp) c deg

/-- Five iterations decide boundedness for nonreal quadratic algebraic integers. -/
theorem five_step_quadratic_test {c : ℂ} (hc : IsIntegral ℤ c)
    (deg : (minpoly ℚ c).natDegree ≤ 2) (im : c.im ≠ 0) :
    (∀ n : ℕ, n ≤ 5 → ‖(fun z : ℂ => z^2+c)^[n] 0‖ ≤ 2) ↔
      c = Complex.I ∨ c = -Complex.I := by
  refine ⟨MandelQuadratic.nonreal_degree_two hc deg im, ?_⟩
  intro h n _
  exact (MandelEscape.disk_criterion c).1
    (MandelQuadratic.bounded_repeat (MandelQuadratic.simple_repeat c (Or.inr (Or.inr (Or.inr h))))) n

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


/-- If the degrees of the successive outer roots do not tend to infinity,
the finite tests stabilize at the actual left-tip parameter. -/
theorem bounded_degree_tip {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) :
    let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
    ¬Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop →
    ∃ k : ℕ, a+(B k:ℂ)*u=-2 ∧ (∀ n ≥ k, B n=B k) ∧
      sSup {t : ℝ | a+(t:ℂ)*u∈mandelbrot}=B k := by
  intro B small
  have eqB (n : ℕ) : B n=sSup (MandelEscape.slice a u n) :=
    (MandelEscape.greatest_root hm nu n).csSup_eq
  have hit (n : ℕ) : ‖(fun z : ℂ => z^2+(a+(B n:ℂ)*u))^[n+1] 0‖=2 := by
    rw [eqB]
    exact (MandelEscape.greatest_root hm nu n).1
  have allAlg (n : ℕ) := MandelRadius.algebraic_of_radius aa au nu (by exact_mod_cast alg_rat_real 2) (hit n)
  obtain ⟨dec,_⟩ := MandelEscape.outer_limit hm nu
  have monotone : Antitone B := fun _ _ h => by simpa only [eqB] using dec h
  have fails : ¬StrictAnti B := fun h => small (MandelArithmetic.radii_arithmetic aa au nu B allAlg hit h.injective).2
  have same : ∃ n, B (n+1)=B n := by
    by_contra! never
    exact fails (strictAnti_nat_of_succ_lt (fun n => lt_of_le_of_ne (monotone (Nat.le_succ n)) (never n)))
  obtain ⟨k,k0⟩ := same
  rw [eqB,eqB] at k0
  obtain ⟨tip,atEnd⟩ := MandelEscape.stalled hm nu k k0
  rw [←eqB] at tip atEnd
  refine ⟨k,tip,?_,atEnd⟩
  intro n hn
  apply le_antisymm (monotone hn)
  rw [eqB n]
  apply (MandelEscape.slice_max hm nu n).2
  apply MandelEscape.in_slice
  rw [tip]
  exact MandelEscape.tip_mem

/-- All finite escape tests agree immediately when the line contains the
left tip and points outwards there. -/
private theorem all_tip_slices {a u : ℂ} {b : ℝ} (hm : a∈mandelbrot) (nu : u≠0)
    (outward : u.re ≤ 0) (tip : a+(b:ℂ)*u=-2) (n : ℕ) :
    sSup (MandelEscape.slice a u n)=b := by
  have m := MandelEscape.slice_max hm nu n
  apply le_antisymm
  · by_contra! past
    have h := m.1 (⟨1,by omega⟩ : Fin (n+2))
    change ‖(fun z : ℂ => z^2+(a+((sSup (MandelEscape.slice a u n):ℝ):ℂ)*u))^[1] 0‖ ≤ 2 at h
    exact (MandelTip.exterior nu tip outward past).not_ge (by simpa using h)
  · apply m.2 (MandelEscape.in_slice _ n)
    rw [tip]
    exact MandelEscape.tip_mem

private theorem outer_tip_faces_left {a u : ℂ} (hm : a∈mandelbrot) (nu : u≠0) (n : ℕ)
    (tip : a+((sSup (MandelEscape.slice a u n):ℝ):ℂ)*u=-2) : u.re ≤ 0 := by
  by_contra! inward
  obtain ⟨t,past,fit⟩ := MandelTip.beyond_tip tip inward n
  exact past.not_ge ((MandelEscape.slice_max hm nu n).2
    ((MandelEscape.mem_slice_iff a u t n).mpr fit.le))

/-- The direction of the line at -2 completely determines the two possible
behaviors. A single equality at any depth forces equality from the first test. -/
theorem escape_slice_dichotomy {a u : ℂ} (hm : a∈mandelbrot) (nu : u≠0) :
    let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
    (u.re ≤ 0 ∧ ∃ b : ℝ, a+(b:ℂ)*u=-2) ↔ ¬ StrictAnti B := by
  intro B
  have eqB (n : ℕ) : B n=sSup (MandelEscape.slice a u n) :=
    (MandelEscape.greatest_root hm nu n).csSup_eq
  constructor
  · rintro ⟨out,b,hit⟩ h
    have h1 := h (Nat.zero_lt_succ 0)
    exact (lt_irrefl b) (by simpa only [eqB,all_tip_slices hm nu out hit] using h1)
  · intro fail
    obtain ⟨anti,_⟩ := MandelEscape.outer_limit hm nu
    have same : ∃ n, B (n+1)=B n := by
      by_contra! never
      apply fail
      apply strictAnti_nat_of_succ_lt
      intro n
      exact lt_of_le_of_ne (by simpa only [eqB] using anti (Nat.le_succ n)) (never n)
    obtain ⟨n,h⟩ := same
    rw [eqB,eqB] at h
    have tip := (MandelEscape.stalled hm nu n h).1
    exact ⟨outer_tip_faces_left hm nu n tip,_,tip⟩

/-- For algebraic input the divergent-degree alternative is determined by the
first, quadratic disk test alone. In the other case all outer roots coincide. -/
theorem first_circle_degree_test {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) :
    let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
    (a+(B 0:ℂ)*u=-2 → ∀ n, B n=B 0) ∧
    (Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop ↔
      a+(B 0:ℂ)*u≠-2) := by
  intro B
  have eqB (n : ℕ) : B n=sSup (MandelEscape.slice a u n) :=
    (MandelEscape.greatest_root hm nu n).csSup_eq
  have constant (tip : a+(B 0:ℂ)*u=-2) (n : ℕ) : B n=B 0 := by
    have out := outer_tip_faces_left hm nu 0 (by rwa [←eqB])
    exact (eqB n).trans (all_tip_slices hm nu out tip n)
  refine ⟨constant,?_,?_⟩
  · intro big tip
    obtain ⟨m,h⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp big) ((minpoly ℚ (B 0)).natDegree+1))
    have bad := h m le_rfl
    rw [constant tip m] at bad
    omega
  · intro miss
    by_contra fail
    obtain ⟨k,tip,_,_⟩ := bounded_degree_tip aa au nu hm fail
    change a+(B k:ℂ)*u=-2 at tip
    have out := outer_tip_faces_left hm nu k (by rwa [←eqB])
    have eq := (eqB 0).trans (all_tip_slices hm nu out tip 0)
    exact miss (eq.symm ▸ tip)

private theorem tip_incidence_iff (a u : ℂ) (nu : u≠0) :
    (∃ b : ℝ, a+(b:ℂ)*u=-2) ↔ (a.re+2)*u.im=a.im*u.re := by
  constructor
  · rintro ⟨b,h⟩
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    linear_combination u.im*hr-u.re*hi
  · intro det
    by_cases hr : u.re=0
    · have hi : u.im≠0 := fun h => nu (Complex.ext (by simpa using hr) (by simpa using h))
      refine ⟨-a.im/u.im,Complex.ext ?_ ?_⟩
      · rw [hr,mul_zero] at det
        have := (mul_eq_zero.mp det).resolve_right hi
        simp [hr];linarith
      · simp [hi]
    · refine ⟨-(a.re+2)/u.re,Complex.ext ?_ ?_⟩
      · simp [hr]
      · simp;field_simp;linear_combination -det

/-- A sign and determinant of the input coordinates decide whether the degrees
of the successive outer roots diverge. Both tests are exact over rational input. -/
theorem coordinate_degree_test {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) :
    let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
    Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop ↔
      0<u.re ∨ (a.re+2)*u.im ≠ a.im*u.re := by
  intro B
  have eqB (n : ℕ) : B n=sSup (MandelEscape.slice a u n) :=
    (MandelEscape.greatest_root hm nu n).csSup_eq
  rw [(first_circle_degree_test aa au nu hm).2]
  constructor
  · intro miss
    by_contra! h
    obtain ⟨b,tip⟩ := (tip_incidence_iff a u nu).2 h.2
    have e := (eqB 0).trans (all_tip_slices hm nu h.1 tip 0)
    apply miss
    change a+(B 0:ℂ)*u=-2
    rwa [e]
  · intro alt tip
    have out := outer_tip_faces_left hm nu 0 (by rwa [←eqB])
    exact alt.elim (fun h => h.not_ge out) (fun h => h ((tip_incidence_iff a u nu).1 ⟨_,tip⟩))

/-- On every nonstabilizing line in this parity class, the degree of the
outer root at an odd prime depth eventually dominates that depth. -/
theorem prime_depth_growth {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) (large : 0<u.re ∨ (a.re+2)*u.im ≠ a.im*u.re) :
    let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+(a+(t:ℂ)*u))^[n+1] 0‖=2}
    (∀ A C U V D : ℤ, Odd D → Odd (U+V) →
    (D:ℂ)*a=(A:ℂ)+(C:ℂ)*Complex.I → (D:ℂ)*u=(U:ℂ)+(V:ℂ)*Complex.I →
    ∀ᶠ n : ℕ in Filter.atTop, (n+1).Prime → Odd (n+1) →
      n+1 ≤ (minpoly ℚ (B n)).natDegree) := by
  intro B A C U V D hd hu hor hdir
  have growth := (coordinate_degree_test aa au nu hm).2 large
  have low : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ (minpoly ℚ (B n)).natDegree :=
    (Filter.tendsto_atTop.mp growth) 3
  filter_upwards [low] with n h
  intro prime odd
  have hit : ‖(fun z : ℂ => z^2+(a+(B n:ℂ)*u))^[n+1] 0‖=2 := by
    have eqB : B n=sSup (MandelEscape.slice a u n) :=
      (MandelEscape.greatest_root hm nu n).csSup_eq
    rw [eqB]
    exact (MandelEscape.greatest_root hm nu n).1
  obtain ⟨j,k,hj,eq⟩ := MandelGaussianDegree.gaussian_circle_degree A C U V D hd hu
    a u hor hdir (B n) (n+1) prime odd hit
  cases k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero] at eq; omega
  | succ k => rw [Nat.mul_succ] at eq; omega

private theorem reduce_ray {a u : ℂ} (aa : IsAlgebraic ℚ a) (au : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot) (solve : let param (t : ℝ) := a+(t:ℂ)*u
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  param (B 0) ≠ -2 →
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  (∃ m : ℤ, m≠0 ∧ ∀ n : ℕ, IsIntegral ℤ ((m:ℂ)*(B n:ℂ))) →
  Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop →
  (∀ A C U V D : ℤ, Odd D → Odd (U+V) →
    (D:ℂ)*a=(A:ℂ)+(C:ℂ)*Complex.I → (D:ℂ)*u=(U:ℂ)+(V:ℂ)*Complex.I →
    ∀ᶠ n : ℕ in Filter.atTop, (n+1).Prime → Odd (n+1) →
      n+1 ≤ (minpoly ℚ (B n)).natDegree) →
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
  have hit (n : ℕ) : ‖(fun z : ℂ => z^2+(a+(B n:ℂ)*u))^[n+1] 0‖=2 := by
    rw [eqB]
    exact (MandelEscape.greatest_root hm nu n).1
  obtain ⟨den,deg⟩ := MandelArithmetic.radii_arithmetic aa au nu B allAlg hit strict.injective
  have first := (first_circle_degree_test aa au nu hm).2.mp deg
  apply solve first strict
  · intro n
    refine ⟨allAlg n,lt_of_le_of_ne (ciInf_le low n) (fun eq => ht (eq.symm ▸ allAlg n))⟩
  · exact den
  · exact deg
  · exact prime_depth_growth aa au nu hm ((coordinate_degree_test aa au nu hm).1 deg)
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

private def finiteOrbit (z : ℂ) := ∃ i j : ℕ, i<j ∧
  (fun x : ℂ => x^2+z)^[i] 0 = (fun x : ℂ => x^2+z)^[j] 0

private def leastOrigin (a u : ℂ) := ∀ v : ℝ, finiteOrbit (a+(v:ℂ)*u) →
  finiteOrbit a ∧ (minpoly ℚ a).natDegree ≤ (minpoly ℚ (a+(v:ℂ)*u)).natDegree

open scoped Classical

private noncomputable def recognizedOrbit (z : ℂ) : Prop :=
  if (minpoly ℚ z).natDegree≤5 then
      (z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I) ∨
      z^3+z^2-z+1=0 ∨ z^3+2*z^2+z+1=0 ∨ z^3+2*z^2+2*z+2=0
    else if z^6+3*z^5+3*z^4+3*z^3+2*z^2+1=0 then True
    else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → ‖w‖≤1 then
    z=0 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I
  else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → w.re=0 ∨ w.im=0 then
    z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I
  else
      let D := (minpoly ℚ z).natDegree
      let L := max 2 (Nat.clog 2 D+1)
      let e := if ((minpoly ℤ z).map (algebraMap ℤ (ZMod 2))).nextCoeff=0 then D else 2*D
      0<D ∧ (fun x:ℂ=>x^2+z)^[L+e] 0=(fun x:ℂ=>x^2+z)^[L] 0

private theorem recognize (z : ℂ) : finiteOrbit z ↔ recognizedOrbit z := by
  unfold recognizedOrbit
  split
  · next deg => exact MandelQuintic.classification z deg
  split
  · next center => exact iff_true_intro (MandelQuintic.center_repeats center)
  split
  · next disk => exact MandelUnity.closed_disk_classification disk
  split
  · next axes => exact MandelAxes.classification axes
  · exact MandelReductionCycle.trace_equation z

private theorem finite_origin_test {a u : ℂ} (best : leastOrigin a u) :
    ∀ v : ℝ, recognizedOrbit (a+(v:ℂ)*u) →
      recognizedOrbit a ∧ (minpoly ℚ a).natDegree≤(minpoly ℚ (a+(v:ℂ)*u)).natDegree := by
  intro v hv
  obtain ⟨rep,deg⟩ := best v ((recognize _).mpr hv)
  exact ⟨(recognize _).mp rep,deg⟩

private theorem shift_endpoint {a u : ℂ} (nu : u≠0) (v : ℝ)
    (hb : a+(v:ℂ)*u ∈ mandelbrot) :
    endpoint a u = endpoint (a+(v:ℂ)*u) u + v := by
  let b := a+(v:ℂ)*u
  let S := {t : ℝ | b+(t:ℂ)*u∈mandelbrot}
  let e := OrderIso.addRight v
  have shift (t : ℝ) : b+(t:ℂ)*u=a+((t+v:ℝ):ℂ)*u := by dsimp [b]; push_cast; ring
  have eqn : e '' S = {t : ℝ | a+(t:ℂ)*u∈mandelbrot} := by
    ext t
    constructor
    · rintro ⟨w,hw,rfl⟩
      change a+((w+v:ℝ):ℂ)*u ∈ mandelbrot
      rwa [←shift]
    · intro ht
      refine ⟨t-v,?_,by change t-v+v=t; ring⟩
      change b+((t-v:ℝ):ℂ)*u ∈ mandelbrot
      rwa [shift,sub_add_cancel]
  have ne : S.Nonempty := ⟨0,by simpa [S,b] using hb⟩
  have bd : BddAbove S := (MandelEscape.above_bound b u nu 0).mono (fun _ h => MandelEscape.in_slice h 0)
  exact (congrArg sSup eqn).symm.trans (e.map_csSup' ne bd).symm

private theorem least_origin_suffices {a u : ℂ} (ha : IsAlgebraic ℚ a) (hu : IsAlgebraic ℚ u)
    (nu : u≠0) (hm : a∈mandelbrot)
    (solve : ∀ v : ℝ, IsAlgebraic ℚ (a+(v:ℂ)*u) → a+(v:ℂ)*u∈mandelbrot →
      leastOrigin (a+(v:ℂ)*u) u → IsAlgebraic ℚ (endpoint (a+(v:ℂ)*u) u)) :
    IsAlgebraic ℚ (endpoint a u) := by
  classical
  let p (d : ℕ) := ∃ v : ℝ, finiteOrbit (a+(v:ℂ)*u) ∧ (minpoly ℚ (a+(v:ℂ)*u)).natDegree=d
  by_cases ex : ∃ d, p d
  · obtain ⟨v,rep,dv⟩ := Nat.find_spec ex
    have hb : IsAlgebraic ℚ (a+(v:ℂ)*u) :=
      ((MandelQuadratic.integral_repeat rep).tower_top (A:=ℚ)).isAlgebraic
    have inside := MandelQuadratic.bounded_repeat rep
    have hv : IsAlgebraic ℚ v := by
      apply alg_cast.mp
      have eq : ((a+(v:ℂ)*u)-a)/u=(v:ℂ) := by field_simp [nu] <;> ring
      rw [←eq]
      exact alg_div (hb.sub ha) hu
    have best : leastOrigin (a+(v:ℂ)*u) u := by
      intro w hw
      refine ⟨rep,?_⟩
      have eq : a+(v:ℂ)*u+(w:ℂ)*u=a+((v+w:ℝ):ℂ)*u := by push_cast; ring
      rw [dv,eq]
      exact Nat.find_min' ex ⟨v+w,eq ▸ hw,rfl⟩
    rw [shift_endpoint nu v inside]
    exact (solve v hb inside best).add hv
  · have best : leastOrigin a u := by
      intro v h
      exact False.elim (ex ⟨_,v,h,rfl⟩)
    simpa using solve 0 (by simpa using ha) (by simpa using hm) (by simpa using best)

/-- Horizontal slices strictly above the real axis, in the two unit directions. -/
def H1 : Prop := ∀ a : ℂ, IsAlgebraic ℚ a → a ∈ mandelbrot → 0 < a.im →
  ∀ u : ℂ, u = 1 ∨ u = -1 →
    let param (t : ℝ) := a+(t:ℂ)*u
  let finiteOrbit (z : ℂ) :=
    if (minpoly ℚ z).natDegree≤5 then
      (z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I) ∨
      z^3+z^2-z+1=0 ∨ z^3+2*z^2+z+1=0 ∨ z^3+2*z^2+2*z+2=0
    else if z^6+3*z^5+3*z^4+3*z^3+2*z^2+1=0 then True
    else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → ‖w‖≤1 then
      z=0 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I
    else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → w.re=0 ∨ w.im=0 then
      z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I
    else
      let D := (minpoly ℚ z).natDegree
      let L := max 2 (Nat.clog 2 D+1)
      let e := if ((minpoly ℤ z).map (algebraMap ℤ (ZMod 2))).nextCoeff=0 then D else 2*D
      0<D ∧ (fun x:ℂ=>x^2+z)^[L+e] 0=(fun x:ℂ=>x^2+z)^[L] 0
  (∀ v : ℝ, finiteOrbit (param v) →
    finiteOrbit a ∧ (minpoly ℚ a).natDegree ≤ (minpoly ℚ (param v)).natDegree) →
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  param (B 0) ≠ -2 →
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  (∃ m : ℤ, m≠0 ∧ ∀ n : ℕ, IsIntegral ℤ ((m:ℂ)*(B n:ℂ))) →
  Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop →
  (∀ A C U V D : ℤ, Odd D → Odd (U+V) →
    (D:ℂ)*a=(A:ℂ)+(C:ℂ)*Complex.I → (D:ℂ)*u=(U:ℂ)+(V:ℂ)*Complex.I →
    ∀ᶠ n : ℕ in Filter.atTop, (n+1).Prime → Odd (n+1) →
      n+1 ≤ (minpoly ℚ (B n)).natDegree) →
  LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun n : ℕ =>
    if n=0 then (1:ℂ) else ((‖(fun z : ℂ => z^2+c)^[n] 0‖^2 : ℝ):ℂ)) →
  (∀ n : ℕ, 0<n → ∀ z : ℂ, (fun x : ℂ => x^2+c)^[n] z=z →
    Transcendental ℚ (∏ j∈Finset.range n,2*((fun x : ℂ => x^2+c)^[j] z))) →
  IsAlgebraic ℚ t

/-- Nonhorizontal lines, oriented upwards with vertical component one. -/
def H2 : Prop := ∀ a u : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ u → a ∈ mandelbrot →
  u.im = 1 → let param (t : ℝ) := a+(t:ℂ)*u
  let finiteOrbit (z : ℂ) :=
    if (minpoly ℚ z).natDegree≤5 then
      (z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I) ∨
      z^3+z^2-z+1=0 ∨ z^3+2*z^2+z+1=0 ∨ z^3+2*z^2+2*z+2=0
    else if z^6+3*z^5+3*z^4+3*z^3+2*z^2+1=0 then True
    else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → ‖w‖≤1 then
      z=0 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I
    else if ∀ w : ℂ, Polynomial.aeval w (minpoly ℤ z)=0 → w.re=0 ∨ w.im=0 then
      z=0 ∨ z= -1 ∨ z= -2 ∨ z=Complex.I ∨ z= -Complex.I
    else
      let D := (minpoly ℚ z).natDegree
      let L := max 2 (Nat.clog 2 D+1)
      let e := if ((minpoly ℤ z).map (algebraMap ℤ (ZMod 2))).nextCoeff=0 then D else 2*D
      0<D ∧ (fun x:ℂ=>x^2+z)^[L+e] 0=(fun x:ℂ=>x^2+z)^[L] 0
  (∀ v : ℝ, finiteOrbit (param v) →
    finiteOrbit a ∧ (minpoly ℚ a).natDegree ≤ (minpoly ℚ (param v)).natDegree) →
  let B (n : ℕ) := sSup {t : ℝ | ‖(fun z : ℂ => z^2+param t)^[n+1] 0‖=2}
  let t := ⨅ n,B n
  let c := param t
  param (B 0) ≠ -2 →
  StrictAnti B → (∀ n : ℕ, IsAlgebraic ℚ (B n) ∧ t<B n) →
  (∃ m : ℤ, m≠0 ∧ ∀ n : ℕ, IsIntegral ℤ ((m:ℂ)*(B n:ℂ))) →
  Filter.Tendsto (fun n => (minpoly ℚ (B n)).natDegree) Filter.atTop Filter.atTop →
  (∀ A C U V D : ℤ, Odd D → Odd (U+V) →
    (D:ℂ)*a=(A:ℂ)+(C:ℂ)*Complex.I → (D:ℂ)*u=(U:ℂ)+(V:ℂ)*Complex.I →
    ∀ᶠ n : ℕ in Filter.atTop, (n+1).Prime → Odd (n+1) →
      n+1 ≤ (minpoly ℚ (B n)).natDegree) →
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
  have horizontalUnit (z w : ℂ) (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w)
      (nz : w≠0) (hm : z∈mandelbrot) (hi : 0<z.im) (dw : w=1 ∨ w= -1) :
      IsAlgebraic ℚ (endpoint z w) := by
    apply least_origin_suffices hz hw nz hm
    intro v hb inside best
    have im : 0<(z+(v:ℂ)*w).im := by rcases dw with h|h <;> simpa [h] using hi
    exact reduce_ray hb hw nz inside (hor _ hb inside im w dw (finite_origin_test best))
  have upwards (z w : ℂ) (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w)
      (hm : z ∈ mandelbrot) (hi : 0 < w.im) : IsAlgebraic ℚ (endpoint z w) := by
    have hwi := (alg_coords hw).2
    apply renorm z w w.im hi hwi
    have un : w/(w.im:ℂ)≠0 := div_ne_zero (fun e => by simp [e] at hi) (by exact_mod_cast hi.ne')
    have alg := alg_div hw (alg_cast.mpr hwi)
    apply least_origin_suffices hz alg un hm
    intro v hb inside best
    exact reduce_ray hb alg un inside (oblique _ _ hb alg inside (by simp [hi.ne']) (finite_origin_test best))
  have horizontal (z : ℂ) (v : ℝ) (hz : IsAlgebraic ℚ z) (hv : IsAlgebraic ℚ v)
      (hm : z ∈ mandelbrot) (hi : 0 < z.im) (hne : v ≠ 0) :
      IsAlgebraic ℚ (endpoint z (v : ℂ)) := by
    rcases lt_or_gt_of_ne hne with hn|hp
    · apply renorm z v (-v) (by linarith) hv.neg
      have ee : (v:ℂ)/((-v:ℝ):ℂ) = -1 := by simp [hne]
      rw [ee]
      exact horizontalUnit z _ hz (by simpa using (alg_cast.mpr (alg_rat_real (-1)))) (by norm_num) hm hi (Or.inr rfl)
    · apply renorm z v v hp hv
      have ee : (v:ℂ)/(v:ℂ) = 1 := by simp [hne]
      rw [ee]
      exact horizontalUnit z _ hz (by simpa using (alg_cast.mpr (alg_rat_real 1))) one_ne_zero hm hi (Or.inl rfl)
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
