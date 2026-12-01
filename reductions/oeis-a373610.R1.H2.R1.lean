import OMAReductions.R_oeis_a373610_R1
import Mathlib

/-!
This reduction removes all n for which 3n+1 has a dyadic square part
and odd part 1 modulo 8. Work modulo twice a power of two, or three times
that modulus. The octagonal polynomial has half that period, so the
representative lies below the needed square-root bound. Its complement
is a small multiple of a base with complete divisor subset sums.

The divisor-sum construction extends the binary remainder and quotient
argument used in A244349.
-/

namespace OMA.R_oeis_a373610_R1_H2_R1

open OMA.S_oeis_a373610 Finset

private abbrev oct (k : ℕ) : ℕ := k*(3*k-2)

private abbrev DoubleCover (m : ℕ) : Prop :=
  ∀ t < 2*m, ∃ s ⊆ m.divisors, ∑ d ∈ s,d=t

private theorem power_cover (a : ℕ) : DoubleCover (2^a) := by
  intro t ht
  let s := t.bitIndices.toFinset.image (fun j => 2^j)
  refine ⟨s,?_,?_⟩
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    have mid := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
    have endp : 2^j < 2^(a+1) := mid.trans_lt (by simpa [pow_succ,mul_comm] using ht)
    have idx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp endp
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 (by omega),by positivity⟩
  · rw [show s = t.bitIndices.toFinset.image (fun j => 2^j) from rfl,
      Finset.sum_image (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn]
    exact Finset.sum_toFinset_bitIndices_two_pow t

private theorem multiply_cover {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (bound : j ≤ 2 * m)
    (cover : DoubleCover m) : DoubleCover (m*j) := by
  intro t ht
  have qSmall : t/j<2*m := (Nat.div_lt_iff_lt_mul hj).mpr (by simpa [mul_assoc] using ht)
  have rSmall : t%j<2*m := (Nat.mod_lt t hj).trans_le bound
  obtain ⟨Q,subQ,sumQ⟩ := cover _ qSmall
  obtain ⟨R,subR,sumR⟩ := cover _ rSmall
  let T := Q.image (j * ·)
  have disj : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro x rx tx
    obtain ⟨d, dq, same⟩ := mem_image.mp tx
    have ld : 1≤d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (subQ dq)).1 hm
    have big := Nat.mul_le_mul_left j ld
    have small : x≤t%j := sumR ▸ Finset.single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _) rx
    have modLt := Nat.mod_lt t hj
    omega
  have sumT : ∑ x ∈ T,x = j * (t/j) := by
    unfold T
    rw [Finset.sum_image,←Finset.mul_sum,sumQ]
    intro x _ y _ same
    exact Nat.eq_of_mul_eq_mul_left hj same
  refine ⟨R∪T,?_,?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by positivity⟩
    rcases mem_union.mp hx with hr | ht
    · exact (Nat.mem_divisors.mp (subR hr)).1.trans (dvd_mul_right _ _)
    · obtain ⟨d, dq, rfl⟩ := mem_image.mp ht
      rw [Nat.mul_comm m j]
      exact Nat.mul_dvd_mul_left j (Nat.mem_divisors.mp (subQ dq)).1
  · rw [sum_union disj,sumR,sumT]
    exact Nat.mod_add_div t j

private theorem oct_plus (k : ℕ) : oct k+2*k=3*k^2 := by
  by_cases zero : k=0
  · simp [zero,oct]
  have eq : 3*k-2+2=3*k := by omega
  calc
    oct k+2*k = k*(3*k-2+2) := by rw [Nat.mul_add, Nat.mul_comm k 2]
    _ = 3*k^2 := by rw [eq]; ring

private theorem oct_congr {m k l : ℕ} (h : k ≡ l [MOD m]) :
    oct k ≡ oct l [MOD m] := by
  apply Nat.ModEq.add_right_cancel (h.mul_left 2)
  rw [oct_plus,oct_plus]
  exact (h.pow 2).mul_left 3

private theorem oct_mod_three (k : ℕ) : oct k ≡ k [MOD 3] := by
  have first : oct k+2*k ≡ 0 [MOD 3] := by
    rw [oct_plus,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  have second : k+2*k ≡ 0 [MOD 3] := by
    rw [show k+2*k=3*k by ring,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  exact Nat.ModEq.add_right_cancel' (2*k) (first.trans second.symm)

private theorem oct_shift (k b : ℕ) (bpos : 0<b) :
    oct (k+2*b)=oct k+(4*b)*(3*k+3*b-1) := by
  have c : 3*k+3*b-1+1=3*k+3*b := by omega
  have h1 := oct_plus (k+2*b)
  have h2 := oct_plus k
  have h3 : 3*(k+2*b)^2 = 3*k^2 + (4*b)*(3*k+3*b) := by ring
  have h4 : (4*b)*(3*k+3*b-1)+4*b=(4*b)*(3*k+3*b) := by
    calc
      (4*b)*(3*k+3*b-1)+4*b = (4*b)*(3*k+3*b-1+1) := by ring
      _ = (4*b)*(3*k+3*b) := by rw [c]
  omega

private theorem oct_period {B : ℕ} (be : Even B) (bp : 0<B) (k : ℕ) :
    oct (k+B) ≡ oct k [MOD (2*B)] := by
  obtain ⟨b, hb⟩ := be
  have eq : B=2*b := by omega
  rw [eq,oct_shift k b (by omega),show 2*(2*b)=4*b by omega,
    Nat.mul_comm (4*b) (3*k+3*b-1),Nat.add_mul_modulus_modEq_iff]

private theorem reduce_period {B : ℕ} (be : Even B) (bp : 0<B) (k : ℕ) :
    oct k ≡ oct (k%B) [MOD (2*B)] := by
  have period (r t : ℕ) : oct (r+B*t) ≡ oct r [MOD (2*B)] := by
    induction t with
    | zero => simpa only [mul_zero,add_zero] using (Nat.ModEq.refl (n:=2*B) (oct r))
    | succ t ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (oct_period be bp (r+B*t)).trans ih
  have key := period (k%B) (k/B)
  rw [Nat.mod_add_div] at key
  exact key

private theorem scale (n : ℕ) (large : 128<n) :
    ∃ a c : ℕ, 1≤a ∧ (c=1 ∨ c=3) ∧ let B := c*2^a
      3*B^2<n ∧ n≤8*B^2 := by
  have hasScale : ∃ e : ℕ, n≤32*(2^e)^2 := by
    refine ⟨n,?_⟩
    have p : n<2^n := Nat.lt_two_pow_self
    have pos : 0<2^n := by positivity
    have square : 2^n≤(2^n)^2 := by nlinarith only [pos]
    omega
  let e := Nat.find hasScale
  have top : n≤32*(2^e)^2 := Nat.find_spec hasScale
  have previous (j : ℕ) (hj : j<e) : 32*(2^j)^2<n := by
    exact Nat.lt_of_not_ge (Nat.find_min hasScale hj)
  have two : 2≤e := by
    by_contra! h
    interval_cases e <;> norm_num at top <;> omega
  let j := e-1
  have eq : e=j+1 := by dsimp [j]; omega
  have below := previous j (by omega)
  have pEq : 2^e=2^j*2 := by rw [eq,pow_succ]
  have bottom : 8*(2^e)^2<n := by rw [pEq]; nlinarith only [below]
  by_cases low : n≤18*(2^e)^2
  · refine ⟨j,3,by omega,Or.inr rfl,?_⟩
    dsimp only
    constructor <;> rw [pEq] at bottom low <;> nlinarith only [bottom,low]
  · refine ⟨e+1,1,by omega,Or.inl rfl,?_⟩
    simp only [one_mul,pow_succ (2:ℕ) e]
    have high : 18*(2^e)^2<n := by omega
    constructor <;> nlinarith only [high,top]

theorem represented_if_dyadic (n : ℕ) (large : 128<n)
    (roots : ∀ a : ℕ, ∃ k : ℕ, oct k ≡ n [MOD 2^a]) :
    ∃ p k : ℕ, IsPractical p ∧ n=p+oct k := by
  obtain ⟨a,c,ha,hc,lo,hi⟩ := scale n large
  let B := c*2^a
  let C := 2*B
  have cpos : 0<c := by rcases hc with eq | eq <;> omega
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  have cEq : C=c*2^(a+1) := by dsimp [C,B]; rw [pow_succ]; ring
  have twoLE : 2 ≤ 2^a := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha)
  have evenB : Even B := by
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    refine ⟨c*2^e,?_⟩
    dsimp [B]
    rw [he,pow_succ]
    ring
  obtain ⟨r,hr⟩ := roots (a+1)
  have lift : ∃ s : ℕ, oct s ≡ n [MOD C] := by
    rw [cEq]
    rcases hc with rfl | rfl
    · simp only [one_mul]
      exact ⟨r,hr⟩
    · have cop : Nat.Coprime 3 (2^(a+1)) := (by decide : Nat.Coprime 3 2).pow_right _
      obtain ⟨x,x3,x2⟩ := Nat.chineseRemainder cop n r
      refine ⟨x,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_,?_⟩⟩
      · exact (oct_mod_three x).trans x3
      · exact (oct_congr x2).trans hr
  obtain ⟨s,hs⟩ := lift
  let k := s%B
  have kSmall : k<B := Nat.mod_lt s bp
  have hk : oct k ≡ n [MOD C] := (reduce_period evenB bp s).symm.trans hs
  have ksq : k^2≤B^2 := Nat.pow_le_pow_left kSmall.le _
  have octSmall : oct k < n := by
    have e := oct_plus k
    change 3*B^2<n at lo
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' octSmall.le).mp hk
  have jpos : 0<j := by
    by_contra! no
    have jj : j=0 := by omega
    simp [jj] at hj
    omega
  have bound : j≤2*C := by
    apply Nat.le_of_mul_le_mul_left (c:=C) _ cp
    change n≤8*B^2 at hi
    have upper : n≤C*(2*C) := by dsimp [C]; nlinarith only [hi]
    omega
  have cover : DoubleCover C := by
    rw [cEq]
    rcases hc with rfl | rfl
    · simpa only [one_mul] using power_cover (a+1)
    · rw [Nat.mul_comm]
      apply multiply_cover (by positivity) (by decide)
      · rw [pow_succ]
        omega
      · exact power_cover (a+1)
  have complete : DoubleCover (C*j) := multiply_cover cp jpos bound cover
  refine ⟨C*j,k,⟨by positivity,?_⟩,by omega⟩
  exact fun x hx => complete x (by omega)

private theorem two_lifts {d u v : ℕ} (h : u ≡ v [MOD d]) :
    (u ≡ v [MOD (2*d)]) ∨ (u+d ≡ v [MOD (2*d)]) := by
  obtain ⟨q,hq⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd q with ev | od
  · obtain ⟨t,ht⟩ := ev
    left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t,?_⟩
    push_cast
    rw [hq,ht]
    ring
  · obtain ⟨t,ht⟩ := od
    right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨t,?_⟩
    push_cast
    linear_combination hq + (d:ℤ)*ht

private theorem odd_square_roots (N : ℕ) (base : N%8=1) (a : ℕ) :
    ∃ s : ℕ, Odd s ∧ s^2 ≡ N [MOD 2^a] := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases small : a≤3
    · have first : (1:ℕ)^2 ≡ N [MOD 8] := by
        change 1=N%8
        exact base.symm
      exact ⟨1,by decide,first.of_dvd (pow_dvd_pow 2 small)⟩
    have below : a-1<a := by omega
    obtain ⟨s,sOdd,hs⟩ := ih (a-1) below
    have pow2 : 2^a=2*2^(a-1) := by
      conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ]
      ring
    rcases two_lifts hs with standard | shifted
    · exact ⟨s,sOdd,by simpa only [pow2] using standard⟩
    let b := a-4
    let p : ℕ := 2^b
    have pEq : 2^(a-1)=8*p := by
      have eq : a-1=b+3 := by dsimp [b]; omega
      rw [eq,pow_add]
      norm_num [p, mul_comm]
    obtain ⟨t,ht⟩ := sOdd
    have exact_square : (s+4*p)^2=s^2+2^(a-1)+(t+p)*2^a := by
      rw [pow2,pEq,ht]
      ring
    have same : (s+4*p)^2 ≡ s^2+2^(a-1) [MOD 2^a] := by
      rw [exact_square,Nat.add_mul_modulus_modEq_iff]
    have otherOdd : Odd (s+4*p) := ⟨t+2*p,by omega⟩
    exact ⟨s+4*p,otherOdd,same.trans (by simpa only [pow2] using shifted)⟩

private theorem oct_roots (n : ℕ)
    (square_part : ∃ e t : ℕ, 3*n+1=(2^e)^2*t ∧ t%8=1) :
    ∀ a : ℕ, ∃ k : ℕ, oct k ≡ n [MOD 2^a] := by
  obtain ⟨e,t,ht,ht8⟩ := square_part
  intro a
  obtain ⟨s,_,hs⟩ := odd_square_roots t ht8 a
  let r := 2^e * s
  have sq : r^2 ≡ 3*n+1 [MOD 2^a] := by
    rw [ht,show r=(2^e)*s from rfl,mul_pow]
    exact hs.mul_left _
  have cop : Nat.Coprime (2^a) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨w,w2,w3⟩ := Nat.chineseRemainder cop r 2
  change w%3=2 at w3
  have wd : 3∣w+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod,w3]
  obtain ⟨k,hk⟩ := wd
  have eq : 3*oct k+1=w^2 := by
    have poly : ((oct k : ℕ):ℤ)+2*k=3*(k:ℤ)^2 := by exact_mod_cast oct_plus k
    have wInt : (w:ℤ)=3*(k:ℤ)-1 := by omega
    have eqZ : 3*((oct k : ℕ):ℤ)+1=(w:ℤ)^2 := by rw [wInt]; nlinarith only [poly]
    exact_mod_cast eqZ
  have same : 3*oct k+1 ≡ 3*n+1 [MOD 2^a] := by
    rw [eq]
    exact (w2.pow 2).trans sq
  exact ⟨k,Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 1 same)⟩

theorem represented_if_square_part (n : ℕ) (large : 128<n)
    (square_part : ∃ e t : ℕ, 3*n+1=(2^e)^2*t ∧ t%8=1) :
    ∃ p k : ℕ, IsPractical p ∧ n=p+k*(3*k-2) :=
  represented_if_dyadic n large (oct_roots n square_part)

/-- The class covered by the two-adic argument. -/
def H1 : Prop :=
  ∀ n : ℕ, 4005819<n →
    (∃ e t : ℕ, 3*n+1=(2^e)^2*t ∧ t%8=1) →
    ∃ p k : ℕ, IsPractical p ∧ n=p+k*(3*k-2)

/-- Coverage of the remaining class. -/
def H2 : Prop :=
  ∀ n : ℕ, 4005819<n →
    (¬ ∃ e t : ℕ, 3*n+1=(2^e)^2*t ∧ t%8=1) →
    ∃ p k : ℕ, IsPractical p ∧ n=p+k*(3*k-2)

theorem square_part_case : H1 := by
  intro n hn h
  exact represented_if_square_part n (by omega) h

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1.H2 := by
  intro dyadic remaining n hn
  by_contra! large
  apply hn.2
  by_cases h : ∃ e t : ℕ, 3*n+1=(2^e)^2*t ∧ t%8=1
  · exact dyadic n large h
  · exact remaining n large h

end OMA.R_oeis_a373610_R1_H2_R1
