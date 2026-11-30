import OMAStatements.S_oeis_a383580

/-!
# Extremal ranges of four signed weights

Zachary Barbanell asks whether four integer weights and n total signed
uses can cover precisely the interval predicted by a polynomial maximum.

For any r+s=n, the two weights r,r+1 cover all signed integers through
r(r+1) in absolute value. Balanced division combines two such pairs into
a four-weight construction. For the central split the construction has
the full leading coefficient of the predicted range. Its shortfall from
the prediction is at most (n+1)^3/4. A separate lattice count proves
3 a(n) ≤ n^4+2n^3+5n^2+4n for any weights.

We evaluate the polynomial maximum exactly at floor(n/2) for every
positive n. The two residual questions ask for coverage of the interval
above the certified construction and for a universal obstruction at the
predicted endpoint plus one. Neither exact inequality is assumed in
the construction, polynomial optimization or universal volume bound.

Source: Zachary Barbanell, OEIS A383580. Registered by Sudharsan
Rajendiran. Prior reduction PR #136552 separates even and odd budgets.
-/

namespace SignedWeights

/-- Balanced division gives each integer in the product interval a low digit
and a high digit with the two prescribed symmetric bounds. -/
theorem balanced_digits {R S t : ℤ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ht : |t| ≤ R + (2*R+1)*S) :
    ∃ q u : ℤ, |q| ≤ S ∧ |u| ≤ R ∧ t = (2*R+1)*q+u := by
  let d := 2*R+1
  let q := (t+R)/d
  let u := (t+R)%d-R
  have dp : 0 < d := by dsimp [d]; omega
  have r0 := Int.emod_nonneg (t+R) dp.ne'
  have r1 := Int.emod_lt_of_pos (t+R) dp
  have E := Int.emod_add_mul_ediv (t+R) d
  have uB : |u| ≤ R := by rw [abs_le]; dsimp [u,d] at *; omega
  have eq : t = d*q+u := by dsimp [q,u]; omega
  have bounds := abs_le.mp ht
  have ub := abs_le.mp uB
  change - (R+d*S) ≤ t ∧ t ≤ R+d*S at bounds
  refine ⟨q,u,abs_le.mpr ⟨?_,?_⟩,uB,eq⟩
  · by_contra! bad
    have diff : q+1 ≤ -S := by omega
    have prod := mul_le_mul_of_nonneg_left diff dp.le
    dsimp [d] at *
    nlinarith
  · by_contra! bad
    have diff : S+1 ≤ q := by omega
    have prod := mul_le_mul_of_nonneg_left diff dp.le
    dsimp [d] at *
    nlinarith

/-- The weights r and r+1 cover the whole interval up to r(r+1) with
at most r signed uses. -/
theorem two_weights {r t : ℤ} (hr : 0 ≤ r) (ht : |t| ≤ r*(r+1)) :
    ∃ x y : ℤ, x*r + y*(r+1) = t ∧ |x|+|y| ≤ r := by
  have b : |2*t| ≤ r + (2*r+1)*r := by rw [abs_mul]; norm_num; nlinarith
  obtain ⟨s,e,sb,eb,eq⟩ := balanced_digits hr hr b
  let x := (r+1)*s-t
  let y := t-r*s
  have sm : x+y=s := by dsimp [x,y]; ring
  have df : y-x=e := by dsimp [x,y]; nlinarith
  refine ⟨x,y,?_,?_⟩
  · dsimp [x,y]; ring
  · obtain ⟨sl,su⟩ := abs_le.mp sb
    obtain ⟨el,eu⟩ := abs_le.mp eb
    rcases le_total 0 x with xp|xn <;> rcases le_total 0 y with yp|yn
    · rw [abs_of_nonneg xp,abs_of_nonneg yp]; omega
    · rw [abs_of_nonneg xp,abs_of_nonpos yn]; omega
    · rw [abs_of_nonpos xn,abs_of_nonneg yp]; omega
    · rw [abs_of_nonpos xn,abs_of_nonpos yn]; omega

/-- Four explicit weights cover a full interval by reserving r uses for its
centered residue and s uses for its quotient. -/
theorem four_weights {r s t : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : |t| ≤ r*(r+1) + (2*(r*(r+1))+1)*(s*(s+1))) :
    ∃ x y z w : ℤ,
      x*r+y*(r+1)+z*((2*(r*(r+1))+1)*s)+w*((2*(r*(r+1))+1)*(s+1))=t ∧
      |x|+|y|+|z|+|w| ≤ r+s := by
  obtain ⟨q,u,Bq,Bu,E⟩ := balanced_digits (mul_nonneg hr (by omega)) (mul_nonneg hs (by omega)) ht
  obtain ⟨x,y,xy,X⟩ := two_weights hr Bu
  obtain ⟨z,w,zw,Z⟩ := two_weights hs Bq
  refine ⟨x,y,z,w,?_,by omega⟩
  calc
    _ = (x*r+y*(r+1)) + (2*(r*(r+1))+1)*(z*s+w*(s+1)) := by ring
    _ = t := by rw [xy,zw]; omega

end SignedWeights

namespace SignedWeights

/-- Signed sums for a list of weights and a fixed total budget. In the
nonzero branches j is the budget remaining after the first coefficient. -/
private def reached : List ℤ → ℕ → Finset ℤ
  | [], _ => {0}
  | i::is,n => reached is n ∪ (Finset.range n).biUnion (fun j =>
      ((reached is j).image (fun v => (↑(n-j):ℤ)*i+v)) ∪
      ((reached is j).image (fun v => -(↑(n-j):ℤ)*i+v)))
private def capacity : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,n => capacity k n + 2*∑ j ∈ Finset.range n, capacity k j

theorem coefficient_mem (i : ℤ) (is : List ℤ) (n : ℕ) (c v : ℤ)
    (h : |c| ≤ n) (H : v ∈ reached is (n-c.natAbs)) : c*i+v ∈ reached (i::is) n := by
  have A : (c.natAbs:ℤ)=|c| := Int.natCast_natAbs _
  by_cases zero : c=0
  · subst c; simpa [reached] using (Or.inl (by simpa using H) : v∈reached is n ∨ _)
  · apply Finset.mem_union.mpr; right; apply Finset.mem_biUnion.mpr
    refine ⟨n-c.natAbs,Finset.mem_range.mpr (by omega),?_⟩
    have eq : (↑(n-(n-c.natAbs)):ℤ)=|c| := by omega
    apply Finset.mem_union.mpr
    rcases le_total 0 c with pos|neg
    · left; apply Finset.mem_image.mpr; exact ⟨v,H,by rw [eq,abs_of_nonneg pos]⟩
    · right; apply Finset.mem_image.mpr; exact ⟨v,H,by rw [eq,abs_of_nonpos neg,neg_neg]⟩

theorem count_bound (is : List ℤ) (n : ℕ) : (reached is n).card ≤ capacity is.length n := by
  induction is generalizing n with
  | nil => simp [reached,capacity]
  | cons i is ih =>
    simp only [reached,List.length_cons,capacity]
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add (ih n)
    apply (Finset.card_biUnion_le).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    apply (Finset.card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans (ih j)) (Finset.card_image_le.trans (ih j))

private theorem cap_step (k n : ℕ) : capacity (k+1) (n+1) + capacity k n =
    capacity (k+1) n + capacity k (n+1) + 2*capacity k n := by
  simp only [capacity,Finset.sum_range_succ]; omega

theorem ball_one (n : ℕ) : capacity 1 n = 2*n+1 := by
  simp [capacity, Nat.add_comm]

theorem ball_two (n : ℕ) : capacity 2 n = 2*n^2+2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := cap_step 1 n
    simp only [ball_one,Nat.reduceAdd] at H
    rw [ih] at H; nlinarith

theorem ball_three (n : ℕ) : 3*capacity 3 n = 4*n^3+6*n^2+8*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := cap_step 2 n
    simp only [ball_two,Nat.reduceAdd] at H; nlinarith

theorem ball_four (n : ℕ) : 3*capacity 4 n = 2*n^4+4*n^3+10*n^2+8*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H := cap_step 3 n
    norm_num only at H
    have L := ball_three n
    have R := ball_three (n+1)
    nlinarith

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

private theorem rising (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P (2*x+y+2) x < P (2*x+y+2) (x+1) := by
  apply sub_pos.mp
  have E : P (2*x+y+2) (x+1)-P (2*x+y+2) x =
      5+12*y+6*y^2+8*x+16*x*y+4*x*y^2+2*x^2+4*x^2*y := by unfold P; ring
  rw [E]; positivity

private theorem falling_center (x : ℤ) (hx : 0 ≤ x) :
    P (2*x+1) (x+1) < P (2*x+1) x := by
  apply sub_pos.mp
  have E : P (2*x+1) x - P (2*x+1) (x+1) = 1+4*x+2*x^2 := by unfold P;ring
  rw [E]; positivity

private theorem falling (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P (2*(x+1)+y) (x+1+y+1) < P (2*(x+1)+y) (x+1+y) := by
  apply sub_pos.mp
  have E : P (2*(x+1)+y) (x+1+y) - P (2*(x+1)+y) (x+1+y+1) =
     9+12*y+4*y^2+20*x+20*x*y+4*x*y^2+6*x^2+4*x^2*y := by unfold P;ring
  rw [E]; positivity

theorem rises_to_half {n m : ℕ} (h : m < n/2) : P n m < P n (m+1 : ℤ) := by
  have Y : 0 ≤ (n:ℤ)-2*(m:ℤ)-2 := by omega
  have L := rising (m:ℤ) ((n:ℤ)-2*(m:ℤ)-2) (by positivity) Y
  convert L using 1 <;> ring_nf

theorem falls_from_half {n m : ℕ} (h : n/2 ≤ m) (hm : m < n) :
    P n (m+1 : ℤ) < P n m := by
  by_cases eq : n=2*m+1
  · have E : (n:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast eq
    rw [E]; exact falling_center _ (by positivity)
  · let x : ℤ := (n:ℤ)-m-1
    let y : ℤ := 2*(m:ℤ)-n
    have H := falling x y (by dsimp [x];omega) (by dsimp [y];omega)
    have N : 2*(x+1)+y=n := by dsimp [x,y];ring
    have M : x+1+y=m := by dsimp [x,y];ring
    rwa [N,M] at H

theorem peak_value {n m : ℕ} (hm : m<n) : P n m ≤ P n (n/2 : ℕ) := by
  by_cases small : m ≤ n/2
  · have up (i : ℕ) (mi : m ≤ i) (endp : i ≤ n/2) : P n m ≤ P n i := by
      induction i,mi using Nat.le_induction with
      | base => rfl
      | succ j _ ih =>
        have inc : P n j < P n (j+1 : ℕ) := by simpa using rises_to_half (n:=n) (m:=j) (by omega)
        exact (ih (by omega)).trans inc.le
    exact up _ small le_rfl
  · have large : n/2 ≤ m := by omega
    clear small
    induction m,large using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have dec : P n (j+1 : ℕ) < P n j := by simpa using falls_from_half (n:=n) (m:=j) hj (by omega)
      apply dec.le.trans
      exact ih (by omega)

theorem optimal_polynomial (n : ℕ) (hn : 0<n) :
    (Finset.range n).sup (fun m => (P n m).toNat) = (P n (n/2 : ℕ)).toNat := by
  apply Nat.le_antisymm
  · apply Finset.sup_le; intro m hm
    exact Int.toNat_le_toNat (peak_value (Finset.mem_range.mp hm))
  · apply Finset.le_sup (f:=fun m : ℕ => (P n m).toNat) (Finset.mem_range.mpr (by omega))

theorem even_peak (k : ℕ) : P (2*(k:ℤ)) k = 2*(k:ℤ)^4+6*(k:ℤ)^3+5*(k:ℤ)^2+2*k := by unfold P;ring
theorem odd_peak (k : ℕ) : P (2*(k:ℤ)+1) k = 2*(k:ℤ)^4+10*(k:ℤ)^3+17*(k:ℤ)^2+12*k+3 := by unfold P;ring

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

private theorem quad_mem {n : ℕ} {i j k l x y z w : ℤ} (H : |x|+|y|+|z|+|w| ≤ n) :
    x*i+y*j+z*k+w*l ∈ reached [i,j,k,l] n := by
  have X := Int.natCast_natAbs x
  have Y := Int.natCast_natAbs y
  have Z := Int.natCast_natAbs z
  have W := Int.natCast_natAbs w
  have xx := abs_nonneg x
  have yy := abs_nonneg y
  have zz := abs_nonneg z
  have ww := abs_nonneg w
  rw [show x*i+y*j+z*k+w*l=x*i+(y*j+(z*k+(w*l+0))) by ring]
  apply coefficient_mem _ _ _ _ _ (by omega)
  apply coefficient_mem _ _ _ _ _ (by omega)
  apply coefficient_mem _ _ _ _ _ (by omega)
  apply coefficient_mem _ _ _ _ _ (by omega)
  simp [reached]

theorem member_capacity {n t : ℕ} (ht : t ∈ S n) : 2*t+1 ≤ capacity 4 n := by
  obtain ⟨i,j,k,l,H⟩ := ht
  let J := Finset.Icc (-(t:ℤ)) (t:ℤ)
  have subset : J ⊆ reached [i,j,k,l] n := by
    intro u hu
    obtain ⟨low,high⟩ := Finset.mem_Icc.mp hu
    have A : (u.natAbs:ℤ)=|u| := Int.natCast_natAbs _
    have ab : |u| ≤ (t:ℤ) := abs_le.mpr ⟨low,high⟩
    have B : u.natAbs ≤ t := by omega
    obtain ⟨x,y,z,w,E,L⟩ := H u.natAbs B
    rcases le_total 0 u with pos|neg
    · rw [abs_of_nonneg pos] at A
      rw [A] at E
      exact E ▸ quad_mem L
    · rw [abs_of_nonpos neg] at A
      have eu : (-x)*i+(-y)*j+(-z)*k+(-w)*l=u := by rw [A] at E;linear_combination -E
      rw [←eu]
      apply quad_mem; simpa using L
  have bound := (Finset.card_le_card subset).trans (count_bound [i,j,k,l] n)
  have C : J.card=2*t+1 := by dsimp [J];rw [Int.card_Icc]; omega
  simpa only [C,List.length_cons,List.length_nil] using bound

theorem bounded (n : ℕ) : BddAbove (S n) := by
  refine ⟨capacity 4 n,fun m h => ?_⟩
  have L := member_capacity h;omega

theorem attained (n : ℕ) : a n ∈ S n := by
  apply Nat.sSup_mem _ (bounded n)
  refine ⟨0,0,0,0,0,?_⟩
  intro m hm; use 0,0,0,0; simp_all

/-- Counting the radius-n four-dimensional integer ball bounds every choice
of four weights. Both signs of every represented integer must fit. -/
theorem universal_upper (n : ℕ) :
    3*a n ≤ n^4+2*n^3+5*n^2+4*n := by
  have B := member_capacity (attained n)
  have C := ball_four n
  omega

private def lower (r s : ℕ) : ℕ := r*(r+1)+(2*(r*(r+1))+1)*(s*(s+1))

theorem member_lower (r s : ℕ) : lower r s ∈ S (r+s) := by
  let q : ℤ := 2*((r:ℤ)*(r+1))+1
  refine ⟨r,(r:ℤ)+1,q*s,q*((s:ℤ)+1),?_⟩
  intro m hm
  have h : |(m:ℤ)| ≤ (r:ℤ)*(r+1)+(2*((r:ℤ)*(r+1))+1)*((s:ℤ)*(s+1)) := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm
  obtain ⟨x,y,z,w,E,L⟩ := four_weights (r:=(r:ℤ)) (s:=(s:ℤ)) (by positivity) (by positivity) h
  exact ⟨x,y,z,w,E,by exact_mod_cast L⟩

theorem construction (r s : ℕ) : lower r s ≤ a (r+s) := le_csSup (bounded _) (member_lower r s)

theorem exact_deficit (r s : ℕ) : P ((r:ℤ)+s) s =
    (lower r s : ℤ)+(r:ℤ)^2*(2*s+1) := by unfold P lower;push_cast;ring

end SignedWeights

namespace SignedWeights
open OMA.S_oeis_a383580

theorem quartic_lower (n : ℕ) : n^4 ≤ 8*a n := by
  have B := construction (n-n/2) (n/2)
  rw [show n-n/2+n/2=n by omega] at B
  apply le_trans _ (Nat.mul_le_mul_left 8 B)
  let k := n/2
  have E : n=2*k ∨ n=2*k+1 := by dsimp [k];omega
  rcases E with e|e
  · rw [e,show 2*k/2=k by omega,show 2*k-k=k by omega]
    unfold lower; nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
  · rw [e,show (2*k+1)/2=k by omega,show 2*k+1-k=k+1 by omega]
    unfold lower; nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]

/-- The explicit construction covers the predicted number up to an additive
error of at most a quarter of (n+1)^3. -/
theorem predicted_gap (n : ℕ) (hn : 0 < n) :
    4*((Finset.range n).sup fun m => (P n m).toNat) ≤ 4*a n+(n+1)^3 := by
  let r := n-n/2
  let s := n/2
  have e : r+s=n := by dsimp [r,s]; omega
  have D := exact_deficit r s
  have L := construction r s
  rw [e] at L
  have E : (r:ℤ)+s=n := by exact_mod_cast e
  rw [E] at D
  have NatD : (P n s).toNat = lower r s+r^2*(2*s+1) := by
    rw [D];norm_cast
  have b1 : 2*r≤n+1 := by dsimp [r]; omega
  have b2 : 2*s+1≤n+1 := by dsimp [s];omega
  have sq := Nat.pow_le_pow_left b1 2
  have B := Nat.mul_le_mul sq b2
  rw [optimal_polynomial n hn]
  change 4*(P n s).toNat ≤ _
  rw [NatD]
  nlinarith

/-- A finite-n relative bound. The ratio of the claimed range to the actual
range has upper limit at most 1. -/
theorem relative_bound (n : ℕ) (hn : 0 < n) :
    n*((Finset.range n).sup fun m => (P n m).toNat) ≤ (n+16)*a n := by
  let p := (Finset.range n).sup fun m => (P n m).toNat
  have G := predicted_gap n hn
  change 4*p ≤ _ at G
  have H := Nat.pow_le_pow_left (show n+1≤2*n by omega) 3
  have K : 4*p ≤ 4*a n+8*n^3 := by nlinarith
  have T := Nat.mul_le_mul_left n K
  have low := quartic_lower n
  change n*p ≤ _
  nlinarith

end SignedWeights

namespace OMA.R_oeis_a383580_R2
open OMA.S_oeis_a383580 SignedWeights

private theorem downwards {n a b : ℕ} (ha : a∈S n) (h : b≤a) : b∈S n := by
  obtain ⟨i,j,k,l,H⟩ := ha
  exact ⟨i,j,k,l,fun m hm => H m (hm.trans h)⟩

private theorem end_plus_one {n e : ℕ} : (e+1)∉S n ↔ a n ≤ e := by
  constructor
  · intro miss
    by_contra! above
    exact miss (downwards (attained n) above)
  · intro small mem
    have H : e+1≤a n := le_csSup (bounded _) mem
    omega

/-- No gap up to the predicted endpoint above the certified four-weight range. -/
def H1 : Prop := ∀ n t : ℕ, 3 < n →
  (n-n/2)*(n-n/2+1)+(2*((n-n/2)*(n-n/2+1))+1)*((n/2)*(n/2+1)) < t →
  t ≤ (P n (n/2 : ℕ)).toNat → t ∈ S n

/-- Every quadruple has a missing positive integer by the predicted endpoint plus one. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → (P n (n/2 : ℕ)).toNat+1 ∉ S n

theorem necessary (A : type_of% @OMA.S_oeis_a383580.main) : H1 ∧ H2 := by
  constructor
  · intro n t hn _ h
    apply downwards (attained n)
    rwa [A n hn,optimal_polynomial n (by omega)]
  · intro n hn;apply end_plus_one.mpr
    rw [A n hn,optimal_polynomial n (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383580.main := by
  intro first second n hn
  rw [optimal_polynomial n (by omega)]
  apply Nat.le_antisymm (end_plus_one.mp (second n hn))
  let e := (P n (n/2 : ℕ)).toNat
  let r := n-n/2
  let s := n/2
  have sum : r+s=n := by dsimp [r,s];omega
  by_cases done : e ≤ lower r s
  · have L := construction r s
    rw [sum] at L
    exact done.trans L
  · exact le_csSup (bounded n) (first n e hn (by change lower r s < e;omega) le_rfl)

end OMA.R_oeis_a383580_R2
