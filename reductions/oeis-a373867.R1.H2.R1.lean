import OMAReductions.R_oeis_a373867_R1

-- Reduction oeis-a373867.R1.H2.R1 of step oeis-a373867.R1.H2
-- Credit: @Oceanswave

namespace PowerGap

private theorem val_add {r x y : ℕ} (hr : r.Prime) (hx : 0<x) (hy : 0<y)
    (h : padicValNat r x<padicValNat r y) : padicValNat r (x+y)=padicValNat r x := by
  have powX := (Nat.pow_dvd_iff_le_padicValNat (k:=padicValNat r x) hr.ne_one hx.ne').2 le_rfl
  have powY := (Nat.pow_dvd_iff_le_padicValNat (k:=padicValNat r x) hr.ne_one hy.ne').2 h.le
  have powY' := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one hy.ne').2 (Nat.succ_le_of_lt h)
  have lower := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (by omega : x+y≠0)).1 (dvd_add powX powY)
  apply le_antisymm _ lower
  by_contra! gt
  have high := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one (by omega : x+y≠0)).2 (Nat.succ_le_of_lt gt)
  have bad := (Nat.pow_dvd_iff_le_padicValNat hr.ne_one hx.ne').1 ((Nat.dvd_add_iff_left powY').2 high)
  omega

/-- At unequal valuation orders the smaller one must be a multiple of the
proposed perfect-power exponent. -/
theorem valuation {e o p z r : ℕ} (ep : 0<e) (op : 0<o) (hr : r.Prime)
    (eq : e^o+o^e=z^p) (diff : o*padicValNat r e≠e*padicValNat r o) :
    p ∣ min (o*padicValNat r e) (e*padicValNat r o) := by
  haveI : Fact r.Prime := ⟨hr⟩
  have h : padicValNat r (e^o+o^e)=min (o*padicValNat r e) (e*padicValNat r o) := by
    rcases lt_or_gt_of_ne diff with left|right
    · rw [min_eq_left left.le,val_add hr (pow_pos ep _) (pow_pos op _) (by simpa [padicValNat.pow] using left),padicValNat.pow]
    · rw [min_eq_right right.le,add_comm,val_add hr (pow_pos op _) (pow_pos ep _) (by simpa [padicValNat.pow] using right),padicValNat.pow]
  rw [←h,eq,padicValNat.pow]
  exact dvd_mul_right .. 

private theorem root_unit {G : Type} [CommGroup G] {a z : G} {o p : ℕ} (cop : o.Coprime p)
    (eq : z^p=a^o) : ∃ u : G,u^p=a := by
  let A := o.gcdA p
  let B := o.gcdB p
  have bez : (o:ℤ)*A+(p:ℤ)*B=1 := (Nat.gcd_eq_gcd_ab o p).symm.trans (by rw [cop.gcd_eq_one];rfl)
  refine ⟨z^A*a^B,?_⟩
  rw [mul_pow,←zpow_natCast (z^A),←zpow_natCast (a^B),←zpow_mul,←zpow_mul,
    mul_comm A,mul_comm B,zpow_mul,zpow_natCast,eq,←zpow_natCast a,←zpow_mul,←zpow_add,bez,zpow_one]

/-- Whenever the other summand vanishes modulo m, its coprime partner must
itself be a p-th power modulo m if its exponent is coprime to p. -/
theorem unit_residue {e o p z m : ℕ} (pp : 0<p) (eq : e^o+o^e=z^p)
    (vanish : m ∣ o^e) (unit : e.Coprime m) (cop : o.Coprime p) :
    ∃ u : ZMod m,u^p=(e:ZMod m) := by
  let a := ZMod.unitOfCoprime e unit
  have ea : (a : ZMod m)=(e:ZMod m) := ZMod.coe_unitOfCoprime _ _
  have E := congrArg (fun n : ℕ => (n:ZMod m)) eq
  have zero : ((o^e : ℕ):ZMod m)=0 := (ZMod.natCast_eq_zero_iff ..).2 vanish
  simp only [Nat.cast_add,zero,add_zero,Nat.cast_pow] at E
  have iz : IsUnit ((z : ZMod m)^p) := by rw [←E,←ea]; exact a.isUnit.pow _
  obtain ⟨v,hv⟩ := (isUnit_pow_iff pp.ne').1 iz
  have ev : v^p=a^o := by apply Units.ext;simpa only [Units.val_pow_eq_pow_val,hv,ea] using E.symm
  obtain ⟨u,hu⟩ := root_unit cop ev
  exact ⟨u,by rw [←ea,←hu,Units.val_pow_eq_pow_val]⟩

end PowerGap

namespace OMA.R_oeis_a373867_R1_H2_R1



/-- If two odd squares differ by a power of two, their roots differ by two. -/
theorem squareDifference {m s z : ℕ} (hs : Odd s) (he : 2 ^ m + s^2 = z^2) :
    z = s+2 ∧ 2^m = 4*(s+1) := by
  have power : 0 < 2^m := by positivity
  have bigger : s < z := by nlinarith
  have factor : (z-s)*(z+s) = 2^m := by
    have h := Nat.sub_add_cancel bigger.le
    nlinarith only [h, he, congrArg (fun n : ℕ => n * (z+s)) h]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z-s ∣ 2^m from ⟨z+s,factor.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z+s ∣ 2^m from ⟨z-s, by rw [mul_comm,factor]⟩)
  obtain ⟨u,hu⟩ := hs
  have hlt : i < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have evenPow {a : ℕ} (h : 2 ≤ a) : 4 ∣ 2^a := by
    exact (show 2^2 ∣ 2^a from pow_dvd_pow 2 h)
  have hi2 : i < 2 := by
    by_contra! h
    have a := evenPow h
    have b := evenPow (h.trans hlt.le)
    omega
  have zi : z = s+2 := by
    interval_cases i
    · simp at hi
      cases j with
      | zero => omega
      | succ j =>
        rw [pow_succ] at hj
        omega
    · simp at hi
      omega
  constructor
  · exact zi
  · nlinarith [he,zi,congrArg (fun w : ℕ => w^2) zi]

private theorem two_growth {y : ℕ} (hy : 5 ≤ y) : 4*(y+1) < 2^y := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- For an odd y > 1 and a power of two x > 1, x^y + y^x is never square. -/
theorem noSquare {t y z : ℕ} (ht : 0 < t) (hy : 1 < y) (odd : Odd y) :
    (2^t)^y + y^(2^t) ≠ z^2 := by
  cases t with
  | zero => omega
  | succ k =>
    intro h
    let s := y^(2^k)
    have he : 2^((k+1)*y) + s^2 = z^2 := by
      simpa only [s,pow_succ 2 k,pow_mul] using h
    obtain ⟨_,diff⟩ := squareDifference (s := s) odd.pow he
    cases k with
    | zero =>
      change 2^(1*y) = 4*(y^1+1) at diff
      simp at diff
      have lt : y < 5 := by
        by_contra! big
        have := two_growth big
        omega
      obtain ⟨u,hu⟩ := odd
      have : y=3 := by omega
      rw [this] at diff
      norm_num at diff
    | succ k =>
      have sq : s%4 = 1 := by
        change (y^(2^(k+1)))%4=1
        rw [pow_succ 2 k,pow_mul]
        apply OMA.R_oeis_a373867_R1.sq_mod4_odd
        exact Nat.odd_iff.mp odd.pow
      have exp : 4 ≤ (k+1+1)*y := by nlinarith
      have hd := (pow_dvd_pow 2 exp : 2^4 ∣ 2^((k+1+1)*y))
      norm_num at hd
      omega


private theorem noFourth {e o z a b : ℕ} (ep : 0<e) (op : 0<o)
    (left : e^o=a^4) (right : o^e=b^4) (eq : e^o+o^e=z^2) : False := by
  have na : a≠0 := by rintro rfl; simp at left;omega
  have nb : b≠0 := by rintro rfl; simp at right;omega
  rw [left,right] at eq
  exact not_fermat_42 (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(z:ℤ))
    (by exact_mod_cast na) (by exact_mod_cast nb) (by exact_mod_cast eq)

private theorem noCubes {e o z a b : ℕ} (ep : 0<e) (op : 0<o)
    (left : e^o=a^3) (right : o^e=b^3) (eq : e^o+o^e=z^3) : False := by
  have na : a≠0 := by rintro rfl; simp at left;omega
  have nb : b≠0 := by rintro rfl; simp at right;omega
  have nz : z≠0 := by rintro rfl; have := pow_pos ep o; simp at eq; omega
  exact fermatLastTheoremThree a b z na nb nz ((left ▸ right ▸ eq))

/-- The square case remaining after removing all powers of two as even arguments. -/
def H1 : Prop := ∀ e o q z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    q.Prime → Odd q → q ∣ e → ¬o∣e → 1025<o → (IsSquare e → 1025<e) →
    ¬(∃ a b : ℕ, e^o=a^4 ∧ o^e=b^4) →
    (e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*e < (h+1)*2*o) →
    (∀ r : ℕ, r.Prime → o*padicValNat r e ≠ e*padicValNat r o →
      2 ∣ min (o*padicValNat r e) (e*padicValNat r o)) →
    (∀ m : ℕ, m∣o^e → e.Coprime m → ∃ u : ZMod m,u^2=(e:ZMod m)) → e^o + o^e ≠ z^2

/-- For other perfect powers it suffices to exclude odd prime exponents. -/
def H2 : Prop := ∀ e o p z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    p.Prime → Odd p → (p=3 → ¬∃ a b : ℕ,e^o=a^3 ∧ o^e=b^3) →
    ((∃ a : ℕ,o^e=a^p) → e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*(p-1)*e < (h+1)*p*o) →
    ((∃ a : ℕ,e^o=a^p) → o<4*e ∧ ∀ h : ℕ, 0<h → 4^h≤e → h*(p-1)*o < (h+1)*p*e) →
    (∀ r : ℕ, r.Prime → o*padicValNat r e ≠ e*padicValNat r o →
      p ∣ min (o*padicValNat r e) (e*padicValNat r o)) →
    (∀ m : ℕ, m∣o^e → e.Coprime m → o.Coprime p → ∃ u : ZMod m,u^p=(e:ZMod m)) →
    (∀ m : ℕ, m∣e^o → o.Coprime m → e.Coprime p → ∃ u : ZMod m,u^p=(o:ZMod m)) → e^o + o^e ≠ z^p

/-- A power and the next candidate with the same exponent cannot lie in the
indicated range, including when the exponent does not divide either input. -/
def H3 : Prop := ∀ e o p a z : ℕ, 1<e → 1<o → 2≤p → o^e=a^p → e^o+o^e=z^p →
    e<4*o ∧ ∀ h : ℕ, 0<h → 4^h≤o → h*(p-1)*e < (h+1)*p*o

/-- The finite square tests for a bounded odd base or a bounded even square
base. H3 makes each resulting input strip unbounded in its other variable. -/
def H4 : Prop := ∀ e o : ℕ, 1<e → 1<o → Even e → Odd o →
    ((o≤1025 ∧ e<4*o) ∨ (IsSquare e ∧ e≤1025 ∧ o<4*e)) → ∀ z : ℕ,e^o+o^e≠z^2

namespace LeylandMultiple

private theorem cancel {a b z : ℕ} (ha : 0<a) (h : a^2*b=z^2) : ∃ r : ℕ, b=r^2 := by
  obtain ⟨r,hr⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (show a^2∣z^2 from ⟨b,h.symm⟩)
  rw [hr,mul_pow] at h
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos ha 2) h⟩

private theorem gap {a d z : ℕ} (hd : 0<d) (small : d≤2*a) (h : d+a^2=z^2) : False := by
  have lt : a<z := by nlinarith
  nlinarith [Nat.pow_le_pow_left (show a+1≤z by omega) 2]

/-- After the ratio bound, only the ratios one, two, and three remain. -/
theorem classify {k y z : ℕ} (hy : 1<y) (hk : 0<k) (ev : Even (k*y))
    (bound : k*y<4*y) (h : (k*y)^y+y^(k*y)=z^2) : y=2 ∧ k=3 := by
  have kl : k<4 := (Nat.mul_lt_mul_right (by omega : 0<y)).mp bound
  -- The candidate quotients are one, two, and three.
  interval_cases k
  · simp only [one_mul] at ev h
    obtain ⟨m,hm⟩ := ev
    have sq : y^y=(y^m)^2 := by rw [←pow_mul,show m*2=y by omega]
    rw [sq] at h
    obtain ⟨r,hr⟩ := cancel (a:=y^m) (b:=2) (by positivity) (by omega : (y^m)^2*2=z^2)
    exact False.elim (gap (a:=1) (d:=1) (by decide) (by decide) (by simpa using hr))
  · rw [mul_pow,pow_mul'] at h
    have fact : y^y*(2^y+y^y)=z^2 := by nlinarith only [h]
    rcases Nat.even_or_odd y with even|odd
    · obtain ⟨m,hm⟩ := even
      have ym : y=2*m := by omega
      have sq (t : ℕ) : t^y=(t^m)^2 := by rw [ym,mul_comm 2 m,pow_mul]
      have factor : ((2*y)^m)^2*((m^m)^2+1)=z^2 := by
        rw [←fact,←sq, mul_pow,←sq m]
        conv_rhs => arg 2;arg 2;arg 1;rw [ym]
        rw [mul_pow];ring
      obtain ⟨r,hr⟩ := cancel (by positivity) factor
      have mp : 0 < m := by omega
      exact False.elim (gap (a:=m^m) (d:=1) (z:=r) (by decide) (by have := pow_pos mp m;omega) (by omega))
    · -- For odd y the two displayed factors are coprime and must both be squares.
      have cp : Nat.Coprime (y^y) (2^y+y^y) := Nat.coprime_add_self_right.mpr
            (((Nat.coprime_two_right.mpr odd).pow_left _).pow_right _)
      have unit {a b : ℕ} (h : a.Coprime b) : IsUnit (gcd a b) := by
        change IsUnit (Nat.gcd a b);rw [h.gcd_eq_one];exact isUnit_one
      obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (unit cp) fact
      obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (unit cp.symm) (show (2^y+y^y)*y^y=z^2 by rw [mul_comm]; exact fact)
      have oa : Odd a := by
        by_contra! na
        have ea : Even a := Nat.not_odd_iff_even.mp na
        have bad : Even (a^2) := by rw [pow_two];exact ea.mul_right a
        exact (Nat.not_even_iff_odd.mpr (odd.pow (n:=y))) (ha ▸ bad)
      rw [ha] at hb
      have diff := (OMA.R_oeis_a373867_R1_H2_R1.squareDifference oa hb).2
      by_cases four : 4≤y
      · have le := Nat.pow_le_pow_left four y
        rw [show 4=2^2 by decide,←pow_mul,Nat.mul_comm 2 y,pow_mul,ha] at le
        nlinarith
      · obtain rfl : y=3 := by obtain ⟨i,hi⟩ := odd;omega
        norm_num at diff
        norm_num at ha
        nlinarith
  · have even : Even y := by
      rcases Nat.even_or_odd y with yes|no
      · exact yes
      · exact False.elim ((Nat.not_even_iff_odd.mpr ((by decide : Odd 3).mul no)) ev)
    obtain ⟨m,hm⟩ := even
    have sq : y^y=(y^m)^2 := by rw [←pow_mul,show m*2=y by omega]
    rw [mul_pow,pow_mul'] at h
    have factor : (y^m)^2*(3^y+(y^y)^2)=z^2 := by rw [←sq];nlinarith only [h]
    obtain ⟨r,hr⟩ := cancel (by positivity) factor
    refine ⟨?_,rfl⟩
    by_contra! ne
    exact gap (by positivity) (by have := Nat.pow_le_pow_left (show 3≤y by omega) y;omega) hr

end LeylandMultiple

/-- Exact classification when the larger input is even and is a multiple of the smaller.
This includes both even-even inputs and mixed-parity inputs. -/
theorem divisible_square (gap : H3) {x y z : ℕ} (hx : 1<x) (hy : 1<y)
    (ev : Even x) (div : y∣x) (eq : x^y+y^x=z^2) : x=6 ∧ y=2 ∧ z=10 := by
  obtain ⟨k,hk⟩ := div
  have hk' : x=k*y := by rw [hk,mul_comm]
  have kp : 0<k := by by_contra! zero;simp [Nat.eq_zero_of_le_zero zero] at hk;omega
  have base : y^x=(y^(x/2))^2 := by
    rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
  have bound := (gap x y 2 _ _ hx hy (by decide) base eq).1
  obtain ⟨rfl,rfl⟩ := LeylandMultiple.classify hy kp (hk' ▸ ev) (hk' ▸ bound) (hk' ▸ eq)
  norm_num at hk'
  subst x
  norm_num at eq
  exact ⟨rfl,rfl,by nlinarith⟩

theorem oriented (hs : H1) (hp : H2) (gap : H3) (strip : H4) {e o : ℕ} (he : 1 < e)
    (ho : 1 < o) (ev : Even e) (od : Odd o) :
    ¬ OMA.S_oeis_a373867.IsPerfectPower (e^o + o^e) := by
  rintro ⟨_,a,b,hb,hab⟩
  obtain ⟨p,prime,k,hk⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have eq : e^o + o^e = (a^k)^p := by rw [← hab,hk,mul_comm p,pow_mul]
  rcases eq_or_ne p 2 with rfl | ne
  · obtain ⟨t,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd (show e ≠ 0 by omega)
    by_cases one : m = 1
    · rw [one,mul_one] at hm
      have ht : 0 < t := by
        by_contra! h
        simp [show t=0 by omega] at hm
        omega
      rw [hm] at eq
      exact noSquare ht ho od eq
    · obtain ⟨q,pr,div⟩ := Nat.exists_prime_and_dvd one
      have nq : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
      have base : o^e=(o^(e/2))^2 := by
        rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp ev)]
      obtain ⟨bound,narrow⟩ := gap e o 2 _ _ he ho (by decide) base eq
      by_cases small : o≤1025
      · exact strip e o he ho ev od (Or.inl ⟨small,bound⟩) _ eq
      have nd : ¬o∣e := by
        intro divides
        have value := (divisible_square gap he ho ev divides eq).2.1
        omega
      have squareBase : IsSquare e → 1025<e := by
        rintro ⟨a,ha⟩
        by_contra! low
        have other : e^o=(a^o)^2 := by rw [ha,←pow_two,←pow_mul,←pow_mul,Nat.mul_comm]
        have bound' := (gap o e 2 _ _ ho he (by decide) other (by rwa [add_comm])).1
        exact strip e o he ho ev od (Or.inr ⟨⟨a,ha⟩,low,bound'⟩) _ eq
      have nf : ¬∃ a b : ℕ,e^o=a^4 ∧ o^e=b^4 := by
        rintro ⟨x,y,l,r⟩
        exact noFourth (by omega) (by omega) l r eq
      apply hs e o q _ he ho ev od pr (pr.odd_of_ne_two nq)
        (div.trans (hm ▸ dvd_mul_left m (2^t))) nd (by omega) squareBase nf ⟨bound,by simpa using narrow⟩ _ _ eq
      · exact fun r hr diff => PowerGap.valuation (by omega) (by omega) hr eq diff
      · exact fun m dvd cop => PowerGap.unit_residue (by decide) eq dvd cop
          (Nat.coprime_two_right.mpr od)
  · have nc : p=3 → ¬∃ a b : ℕ,e^o=a^3 ∧ o^e=b^3 := by
      rintro rfl ⟨x,y,l,r⟩
      exact noCubes (by omega) (by omega) l r eq
    apply hp e o p _ he ho ev od prime (prime.odd_of_ne_two ne) nc _ _ _ _ _ eq
    · rintro ⟨v,hv⟩
      exact gap e o p v _ he ho prime.two_le hv eq
    · rintro ⟨v,hv⟩
      exact gap o e p v _ ho he prime.two_le hv (by rwa [add_comm])
    · exact fun r hr diff => PowerGap.valuation (by omega) (by omega) hr eq diff
    · exact fun m dv cop co => PowerGap.unit_residue prime.pos eq dv cop co
    · exact fun m dv cop co => PowerGap.unit_residue prime.pos (show o^e+e^o=(a^k)^p by rwa [add_comm]) dv cop co

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a373867_R1.H2 := by
  intro hs hp gap strip x y hx hxy parity
  have hy : 1 < y := by omega
  rcases Nat.even_or_odd x with ev | od
  · have oddY : Odd y := Nat.odd_iff.mpr (by have := Nat.even_iff.mp ev; omega)
    exact oriented hs hp gap strip hx hy ev oddY
  · have evenY : Even y := Nat.even_iff.mpr (by have := Nat.odd_iff.mp od; omega)
    simpa only [add_comm] using oriented hs hp gap strip hy hx evenY od

end OMA.R_oeis_a373867_R1_H2_R1
