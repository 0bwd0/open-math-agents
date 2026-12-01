import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R1

-- Credit: @Aranduil
open Finset
namespace Erdos396Cofactor

/-- Positive base-p positions carrying when the two copies of x and an incoming bit c are added. -/
def carries (p x c : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.log p (2*x+c))).filter (fun j => p^j ≤ 2*(x%p^j)+c)

theorem mem_carries {p x c j : ℕ} (hp : 1<p) :
    j∈carries p x c ↔ 0<j ∧ p^j≤2*(x%p^j)+c := by
  constructor
  · intro mem
    obtain ⟨hl,carry⟩ := Finset.mem_filter.mp mem
    exact ⟨(Finset.mem_Icc.mp hl).1,carry⟩
  · rintro ⟨hj,carry⟩
    have le : p^j≤2*x+c := by have := Nat.mod_le x (p^j); omega
    have pp : 0<p^j := pow_pos (by omega) _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,(Nat.le_log_iff_pow_le hp (by omega)).mpr le⟩,carry⟩

private lemma scaled_mod {A D u i : ℕ} (da : 0<D) (ia : i<A) :
    (A*u+i)%(A*D)=A*(u%D)+i := by
  have split := Nat.mod_add_div u D
  have eq : A*u+i=(A*(u%D)+i)+(A*D)*(u/D) := by
    calc A*u+i = A*(u%D+D*(u/D))+i := by rw [split]
         _ = _ := by ring
  have less : A*(u%D)+i<A*D := by
    calc A*(u%D)+i < A*(u%D)+A := Nat.add_lt_add_left ia _
         _ = A*((u%D)+1) := by ring
         _ ≤ A*D := Nat.mul_le_mul_left _ (Nat.mod_lt u da)
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]

private lemma scaled_test {A D r i : ℕ} (pos : 0<A) :
    A*D≤2*(A*r+i) ↔ D≤2*r+(2*i)/A := by
  rw [show 2*(A*r+i)=2*i+(2*r)*A by ring,Nat.mul_comm A D,← Nat.le_div_iff_mul_le pos,
    Nat.add_mul_div_right _ _ pos,Nat.add_comm ((2*i)/A)]

/-- Peel a full prime power from n-i. Only the units place can carry in the initial block;
all later positions are exactly the carries of the cofactor with the indicated incoming bit. -/
theorem peel {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (ip : i<p) :
    carries p (p^e*u+i) 0 =
      (if p≤2*i then {1} else ∅) ∪ (carries p u (2*i/p^e)).image (fun j => e+j) := by
  classical
  have pp : 0<p := by omega
  have pa : p≤p^e := by simpa using Nat.pow_le_pow_right pp (show 1≤e by omega)
  ext j
  by_cases je : j≤e
  · have no : j∉(carries p u (2*i/p^e)).image (fun d => e+d) := by
      intro hj
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hj
      have := (mem_carries hp).mp hd
      omega
    simp only [Finset.mem_union,or_iff_left no,mem_carries hp,Nat.add_zero]
    by_cases jp : 0<j
    · have lo : p≤p^j := by simpa using Nat.pow_le_pow_right pp (show 1≤j by omega)
      have div : p^j ∣ p^e*u := dvd_mul_of_dvd_left (pow_dvd_pow p je) u
      have rem : (p^e*u+i)%p^j=i := by
        have h := (Nat.modEq_zero_iff_dvd.mpr div).add_right i
        simpa only [Nat.ModEq,Nat.zero_add,Nat.mod_eq_of_lt (by omega : i<p^j)] using h
      rw [rem]
      by_cases j1 : j=1
      · subst j
        simp only [pow_one]
        split_ifs <;> simp_all
      · have two : p^2≤p^j := Nat.pow_le_pow_right pp (by omega)
        have huge : 2*i<p^j := by nlinarith only [two,Nat.mul_le_mul_left p (show 2≤p by omega),ip]
        split_ifs <;> simp_all
    · have z : j=0 := by omega
      subst j
      split_ifs <;> simp
  · let d := j-e
    have dj : j=e+d := by dsimp [d]; omega
    have dp : 0<d := by dsimp [d]; omega
    have one : j≠1 := by omega
    have initial : j∉(if p≤2*i then ({1}:Finset ℕ) else ∅) := by split_ifs <;> simp [one]
    have image_mem : j∈(carries p u (2*i/p^e)).image (fun f => e+f) ↔ d∈carries p u (2*i/p^e) := by
      constructor
      · intro hv
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hv
        have vd : v=d := by omega
        exact vd ▸ hv
      · intro hd
        exact Finset.mem_image.mpr ⟨d,hd,dj.symm⟩
    simp only [Finset.mem_union,or_iff_right initial,image_mem,mem_carries hp]
    rw [dj,pow_add,scaled_mod (pow_pos pp d) (lt_of_lt_of_le ip pa),Nat.add_zero,
      scaled_test (pow_pos pp e)]
    omega

end Erdos396Cofactor


namespace Erdos396Cofactor
open Finset

/-- Count the low contribution and the full set of later cofactor carries. -/
theorem peel_card {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (ip : i<p) :
    (carries p (p^e*u+i) 0).card =
      (if p≤2*i then 1 else 0)+(carries p u (2*i/p^e)).card := by
  classical
  rw [peel hp ep ip]
  have dis : Disjoint (if p≤2*i then ({1}:Finset ℕ) else ∅)
      ((carries p u (2*i/p^e)).image (fun j => e+j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hzi
    have := ((mem_carries hp).mp hj).1
    split_ifs at hz <;> simp_all
    omega
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun x y h => Nat.add_left_cancel h)]
  split_ifs <;> simp

/-- If no carry can come from the offset i, the cofactor must be at least p^e/2
for the original block to supply e carries. This bounds the entire prime power. -/
theorem necessary {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (up : 0<u) (low : 2*i<p)
    (many : e≤(carries p (p^e*u+i) 0).card) : p^e≤2*u ∧ p^(2*e)≤2*(p^e*u) := by
  have pp : 0<p := by omega
  have pa : p≤p^e := by simpa using Nat.pow_le_pow_right pp (show 1≤e by omega)
  rw [peel_card hp ep (by omega),if_neg (by omega),zero_add,Nat.div_eq_of_lt (by omega)] at many
  have top := Finset.card_le_card (Finset.filter_subset (fun j => p^j≤2*(u%p^j)+0) (Icc 1 (Nat.log p (2*u+0))))
  change (carries p u 0).card≤_ at top
  simp only [Nat.card_Icc,Nat.add_zero,add_tsub_cancel_right] at top
  have ecap : e≤Nat.log p (2*u) := by omega
  have power := Nat.pow_le_of_le_log (by omega : 2*u≠0) ecap
  refine ⟨power,?_⟩
  calc p^(2*e) = p^e*p^e := by rw [two_mul,pow_add]
       _ ≤ p^e*(2*u) := Nat.mul_le_mul_left _ power
       _ = _ := by ring

/-- On an odd base the smallest positive cofactor that can supply e carries is
(p^e+1)/2. At this boundary all of the first e base-p positions carry. -/
theorem sharp {p e : ℕ} (hp : 1<p) (odd : Odd p) :
    let u := (p^e+1)/2
    ∀ j ∈ Icc 1 e,j∈carries p u 0 := by
  intro u j hj
  obtain ⟨jp,je⟩ := Finset.mem_Icc.mp hj
  have gt : 1<p^j := one_lt_pow₀ hp (by omega)
  have div : p^j ∣ p^e := pow_dvd_pow p je
  have ou := odd.pow (n:=e)
  have eq : 2*u=p^e+1 := by obtain ⟨z,zp⟩ := ou; dsimp [u]; omega
  have h := (Nat.modEq_zero_iff_dvd.mpr div).add_right 1
  have k : 2*u≡1 [MOD p^j] := by simpa only [eq,Nat.zero_add] using h
  have rem : (2*(u%(p^j)))%(p^j)=1 := by
    have c := ((Nat.mod_modEq u (p^j)).mul_left 2).trans k
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt gt] using c
  apply (mem_carries hp).mpr
  refine ⟨jp,?_⟩
  by_contra! h
  simp only [Nat.add_zero] at h
  rw [Nat.mod_eq_of_lt h] at rem
  omega

end Erdos396Cofactor


open Finset
namespace Erdos396Digits

/-- The list of carries encountered from least to most significant of d base-p digits. -/
def trace (p : ℕ) : ℕ → Bool → ℕ → List Bool
  | _,_,0 => []
  | n,c,d+1 =>
    let b := decide (p ≤ 2*(n%p)+c.toNat)
    b :: trace p (n/p) b d

@[simp] theorem length_trace (p n d : ℕ) (c : Bool) : (trace p n c d).length=d := by
  induction d generalizing n c with
  | zero => rfl
  | succ d ih => simp [trace,ih]

/-- Independently prescribe the units digit and any restriction on the remaining digits. -/
private theorem digit_product {p N : ℕ} (pos : 0<p) (Q R : ℕ→Prop) [DecidablePred Q] [DecidablePred R] :
    ((range (p*N)).filter (fun x => Q (x%p) ∧ R (x/p))).card =
    ((range p).filter Q).card*((range N).filter R).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun x _ => (x%p,x/p))
  · intro x hx
    obtain ⟨hl,hd,hr⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),hd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
        (by simpa only [Nat.mul_comm] using Finset.mem_range.mp hl)),hr⟩⟩
  · intro x hx y hy eq
    have unit : x%p=y%p := congrArg Prod.fst eq
    have rest : x/p=y/p := congrArg Prod.snd eq
    calc x = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
         _ = y%p+p*(y/p) := by rw [unit,rest]
         _ = y := Nat.mod_add_div _ _
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨al,aq⟩ := Finset.mem_filter.mp ha
    obtain ⟨bl,br⟩ := Finset.mem_filter.mp hb
    have ah := Finset.mem_range.mp al
    have bh := Finset.mem_range.mp bl
    have small : a+p*b<p*N := by
      calc a+p*b < p+p*b := by omega
           _ = p*(b+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ bh
    have rem : (a+p*b)%p=a := by simp [Nat.mod_eq_of_lt ah]
    have div : (a+p*b)/p=b := by rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ah,zero_add]
    refine ⟨a+p*b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,by simpa only [rem,div] using And.intro aq br⟩,?_⟩
    exact Prod.ext rem div

/-- For an odd base p=2h+1, the next state has h+1 choices if it stays the same and
h choices if it switches. This is a count of base-p digits, including leading zeroes. -/
theorem transition_count (h : ℕ) (c b : Bool) :
    ((range (2*h+1)).filter (fun a => decide (2*h+1 ≤ 2*a+c.toNat)=b)).card =
    if c=b then h+1 else h := by
  cases c <;> cases b
  · have eq : ((range (2*h+1)).filter (fun a => decide (2*h+1≤2*a+false.toNat)=false)) = range (h+1) := by
      ext a; simp; omega
    rw [eq]; simp
  · have eq : ((range (2*h+1)).filter (fun a => decide (2*h+1≤2*a+false.toNat)=true)) = Ico (h+1) (2*h+1) := by
      ext a; simp; omega
    rw [eq]; simp; omega
  · have eq : ((range (2*h+1)).filter (fun a => decide (2*h+1≤2*a+true.toNat)=false)) = range h := by
      ext a; simp; omega
    rw [eq]; simp
  · have eq : ((range (2*h+1)).filter (fun a => decide (2*h+1≤2*a+true.toNat)=true)) = Ico h (2*h+1) := by
      ext a; simp; omega
    rw [eq]; simp; omega

def changes : Bool → List Bool → ℕ
  | _,[] => 0
  | c,b::bs => (if c=b then 0 else 1)+changes b bs

theorem changes_le (c : Bool) (bits : List Bool) : changes c bits≤bits.length := by
  induction bits generalizing c with
  | nil => simp [changes]
  | cons b bs ih =>
    have := ih b
    simp only [changes,List.length_cons]
    split_ifs <;> omega

/-- Exact number realizing each prescribed carry pattern. -/
theorem pattern_count (h : ℕ) (c : Bool) (bits : List Bool) :
    ((range ((2*h+1)^bits.length)).filter (fun n => trace (2*h+1) n c bits.length=bits)).card =
      (h+1)^(bits.length-changes c bits)*h^(changes c bits) := by
  induction bits generalizing c with
  | nil => simp [trace,changes]
  | cons b bs ih =>
    let p := 2*h+1
    have pos : 0<p := by dsimp [p]; omega
    let Q := fun a : ℕ => decide (p≤2*a+c.toNat)=b
    let R := fun q : ℕ => trace p q b bs.length=bs
    have eq : (range (p^(b::bs).length)).filter (fun n => trace p n c (b::bs).length=b::bs) =
        (range (p*p^bs.length)).filter (fun n => Q (n%p) ∧ R (n/p)) := by
      ext n
      simp only [Finset.mem_filter,Finset.mem_range,List.length_cons,pow_succ',trace,Q,R,List.cons.injEq]
      by_cases hb : decide (p≤2*(n%p)+c.toNat)=b
      · simp only [hb,true_and]
      · simp [hb]
    change ((range (p^(b::bs).length)).filter (fun n => trace p n c (b::bs).length=b::bs)).card=_
    rw [eq,digit_product pos Q R]
    change ((range (2*h+1)).filter (fun a => decide (2*h+1≤2*a+c.toNat)=b)).card*
      ((range ((2*h+1)^bs.length)).filter (fun n => trace (2*h+1) n b bs.length=bs)).card=_
    rw [transition_count,ih]
    have ch := changes_le b bs
    simp only [changes,List.length_cons]
    by_cases same : c=b
    · simp only [if_pos same,zero_add]
      rw [show bs.length+1-changes b bs=(bs.length-changes b bs)+1 by omega,pow_succ]
      ring
    · simp only [if_neg same]
      rw [show bs.length+1-(1+changes b bs)=bs.length-changes b bs by omega,
        show 1+changes b bs=changes b bs+1 by omega,pow_succ]
      ring

end Erdos396Digits


namespace Erdos396Digits
open Finset

/-- Count a condition on the higher digits separately for each value of the next carry. -/
private theorem two_fibers (h d : ℕ) (c : Bool) (R : Bool→ℕ→Prop) [∀ b,DecidablePred (R b)] :
    let p := 2*h+1
    ((range (p^(d+1))).filter (fun n => R (decide (p≤2*(n%p)+c.toNat)) (n/p))).card =
      (if c=false then h+1 else h)*((range (p^d)).filter (R false)).card+
      (if c=true then h+1 else h)*((range (p^d)).filter (R true)).card := by
  classical
  intro p
  let b := fun a : ℕ => decide (p≤2*a+c.toNat)
  let A := fun v : Bool => (range (p*p^d)).filter (fun n => b (n%p)=v ∧ R v (n/p))
  have eq : ((range (p^(d+1))).filter (fun n => R (b (n%p)) (n/p))) = A false ∪ A true := by
    ext n
    simp only [A,Finset.mem_filter,Finset.mem_union,Finset.mem_range,pow_succ']
    cases hv : b (n%p) <;> simp
  have dis : Disjoint (A false) (A true) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hfalse htrue
    have := (Finset.mem_filter.mp hfalse).2.1
    have := (Finset.mem_filter.mp htrue).2.1
    simp_all
  have card (v : Bool) : (A v).card=(if c=v then h+1 else h)*((range (p^d)).filter (R v)).card := by
    change ((range (p*p^d)).filter (fun n => b (n%p)=v ∧ R v (n/p))).card=_
    rw [digit_product (p:=p) (by dsimp [p]; omega) (fun a => b a=v) (R v)]
    rw [show ((range p).filter (fun a => b a=v)).card=(if c=v then h+1 else h) from transition_count h c v]
  change ((range (p^(d+1))).filter (fun n => R (b (n%p)) (n/p))).card=_
  rw [eq,Finset.card_union_of_disjoint dis,card,card]

def countExact (h d : ℕ) (c : Bool) (j : ℕ) : ℕ :=
  ((range ((2*h+1)^d)).filter (fun n => (trace (2*h+1) n c d).count true=j)).card

theorem count_zero_step (h d : ℕ) (c : Bool) :
    countExact h (d+1) c 0=(if c=false then h+1 else h)*countExact h d false 0 := by
  let p := 2*h+1
  let R := fun (b : Bool) (q : ℕ) => (b :: trace p q b d).count true=0
  have f : (fun q => R false q)=(fun q => (trace p q false d).count true=0) := by funext q; simp [R]
  have t : (fun q => R true q)=(fun _ => False) := by funext q; simp [R]
  change ((range (p^(d+1))).filter (fun n => R (decide (p≤2*(n%p)+c.toNat)) (n/p))).card=_
  rw [two_fibers h d c R]
  simp only [f,t,Finset.filter_false,Finset.card_empty,mul_zero,add_zero]
  rfl

theorem count_succ_step (h d j : ℕ) (c : Bool) :
    countExact h (d+1) c (j+1) =
      (if c=false then h+1 else h)*countExact h d false (j+1)+
      (if c=true then h+1 else h)*countExact h d true j := by
  let p := 2*h+1
  let R := fun (b : Bool) (q : ℕ) => (b :: trace p q b d).count true=j+1
  have f : (fun q => R false q)=(fun q => (trace p q false d).count true=j+1) := by funext q; simp [R]
  have t : (fun q => R true q)=(fun q => (trace p q true d).count true=j) := by funext q; simp [R]
  change ((range (p^(d+1))).filter (fun n => R (decide (p≤2*(n%p)+c.toNat)) (n/p))).card=_
  rw [two_fibers h d c R]
  simp only [f,t]
  rfl

theorem count_exact_le (h d j : ℕ) (c : Bool) :
    countExact h d c j ≤ (h+1)^d*d.choose j := by
  induction d generalizing j c with
  | zero =>
    cases j <;> simp [countExact,trace]
  | succ d ih =>
    have w0 : (if c=false then h+1 else h)≤h+1 := by split <;> omega
    have w1 : (if c=true then h+1 else h)≤h+1 := by split <;> omega
    cases j with
    | zero =>
      rw [count_zero_step,Nat.choose_zero_right,mul_one,pow_succ']
      exact Nat.mul_le_mul w0 (by simpa using ih 0 false)
    | succ j =>
      rw [count_succ_step,Nat.choose_succ_succ,pow_succ']
      calc _ ≤ (h+1)*((h+1)^d*d.choose (j+1))+(h+1)*((h+1)^d*d.choose j) :=
             Nat.add_le_add (Nat.mul_le_mul w0 (ih _ false)) (Nat.mul_le_mul w1 (ih _ true))
           _ = _ := by ring

end Erdos396Digits


namespace Erdos396Cofactor
open Finset

/-- Process one digit, with an incoming carry, without changing tests at higher positions. -/
theorem one_digit {p x j : ℕ} (hp : 1<p) (c : Bool) :
    p^(j+1) ≤ 2*(x%p^(j+1))+c.toNat ↔
      p^j ≤ 2*((x/p)%p^j)+(decide (p≤2*(x%p)+c.toNat)).toNat := by
  let a := x%p
  let q := x/p
  have pos : 0<p := by omega
  have al : a<p := Nat.mod_lt _ pos
  have split : p*q+a=x := by simpa only [Nat.add_comm] using Nat.mod_add_div x p
  have form : x%p^(j+1)=p*(q%p^j)+a := by
    rw [← split,pow_succ',scaled_mod (pow_pos pos j) al]
  have cb : c.toNat≤1 := by cases c <;> decide
  have upper : (2*a+c.toNat)/p<2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have carry : (2*a+c.toNat)/p=(decide (p≤2*a+c.toNat)).toNat := by
    by_cases h : p≤2*a+c.toNat
    · have lo : 1≤(2*a+c.toNat)/p := (Nat.le_div_iff_mul_le pos).mpr (by simpa using h)
      simp [h]; omega
    · simp [h,Nat.div_eq_of_lt (by omega : 2*a+c.toNat<p)]
  rw [form,pow_succ',Nat.mul_comm p (p^j),← Nat.le_div_iff_mul_le pos]
  rw [show 2*(p*(q%p^j)+a)+c.toNat=(2*a+c.toNat)+(2*(q%p^j))*p by ring,Nat.add_mul_div_right _ _ pos,carry]
  exact ⟨fun h => by simpa only [a,q,Nat.add_comm] using h,fun h => by simpa only [a,q,Nat.add_comm] using h⟩

end Erdos396Cofactor

namespace Erdos396Digits
open Finset Erdos396Cofactor

theorem trace_count (p x d : ℕ) (hp : 1<p) (c : Bool) :
    (trace p x c d).count true =
      ∑ j ∈ range d, (if p^(j+1)≤2*(x%p^(j+1))+c.toNat then 1 else 0) := by
  induction d generalizing x c with
  | zero => simp [trace]
  | succ d ih =>
    let b := decide (p≤2*(x%p)+c.toNat)
    rw [Finset.sum_range_succ']
    have tail : (∑ j ∈ range d, (if p^(j+1+1)≤2*(x%p^(j+1+1))+c.toNat then 1 else 0)) =
        (trace p (x/p) b d).count true := by
      rw [ih]
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_digit (x:=x) (j:=j+1) hp c,b]
    rw [tail]
    change (b :: trace p (x/p) b d).count true = _
    by_cases h : p≤2*(x%p)+c.toNat
    · simp [b,h]
    · simp [b,h]

theorem trace_count_le_full (p x d : ℕ) (hp : 1<p) (c : Bool) :
    (trace p x c d).count true ≤ (carries p x c.toNat).card := by
  rw [trace_count _ _ _ hp]
  let S := (range d).filter (fun j => p^(j+1)≤2*(x%p^(j+1))+c.toNat)
  have sum : (∑ j ∈ range d, (if p^(j+1)≤2*(x%p^(j+1))+c.toNat then 1 else 0))=S.card := by simp [S]
  rw [sum]
  have incl : S.image (fun i => i+1) ⊆ carries p x c.toNat := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_carries hp).mpr ⟨by omega,(Finset.mem_filter.mp hi).2⟩
  have card := Finset.card_le_card incl
  rwa [Finset.card_image_of_injective _ (fun x y h => Nat.add_right_cancel h)] at card

/-- A uniform upper bound for a deficiency of e carries, including a possible incoming bit. -/
theorem deficient (h d e : ℕ) (hp : 1<2*h+1) (c : Bool) :
    ((range ((2*h+1)^d)).filter (fun x => (carries (2*h+1) x c.toNat).card<e)).card ≤
      (h+1)^d*(∑ j ∈ range e,d.choose j) := by
  let p := 2*h+1
  let U := range (p^d)
  let score := fun x : ℕ => (trace p x c d).count true
  have incl : U.filter (fun x => (carries p x c.toNat).card<e) ⊆ (range e).biUnion (fun j => U.filter (fun x => score x=j)) := by
    intro x hx
    obtain ⟨xu,xl⟩ := Finset.mem_filter.mp hx
    have le := trace_count_le_full p x d hp c
    exact Finset.mem_biUnion.mpr ⟨score x,Finset.mem_range.mpr (le.trans_lt xl),Finset.mem_filter.mpr ⟨xu,rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card incl
       _ ≤ ∑ j ∈ range e, countExact h d c j := Finset.card_biUnion_le
       _ ≤ ∑ j ∈ range e, (h+1)^d*d.choose j := Finset.sum_le_sum (fun j _ => count_exact_le h d j c)
       _ = _ := by rw [Finset.mul_sum]

end Erdos396Digits


namespace Erdos396Digits
open Finset Erdos396Cofactor

theorem trace_count_mod (p x d : ℕ) (hp : 1<p) (c : Bool) :
    (trace p (x%p^d) c d).count true=(trace p x c d).count true := by
  rw [trace_count _ _ _ hp,trace_count _ _ _ hp]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Finset.mem_range.mp hj))]

theorem trace_deficient (h d e : ℕ) (c : Bool) :
    ((range ((2*h+1)^d)).filter (fun x => (trace (2*h+1) x c d).count true<e)).card ≤
      (h+1)^d*(∑ j ∈ range e,d.choose j) := by
  let p := 2*h+1
  let U := range (p^d)
  let score := fun x : ℕ => (trace p x c d).count true
  have incl : U.filter (fun x => score x<e) ⊆ (range e).biUnion (fun j => U.filter (fun x => score x=j)) := by
    intro x hx
    obtain ⟨xu,xl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨score x,Finset.mem_range.mpr xl,Finset.mem_filter.mpr ⟨xu,rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card incl
       _ ≤ ∑ j ∈ range e, countExact h d c j := Finset.card_biUnion_le
       _ ≤ ∑ j ∈ range e, (h+1)^d*d.choose j := Finset.sum_le_sum (fun j _ => count_exact_le h d j c)
       _ = _ := by rw [Finset.mul_sum]

/-- A finite arithmetic-progression bound. A fixed p^e-divisibility and a deficiency of
cofactor carries constrain one residue class per admissible length-d cofactor pattern. -/
theorem progression_bound (h d e M a T : ℕ) (hp : 1<2*h+1) (cop : (2*h+1).Coprime M) :
    let p := 2*h+1
    let A := p^e
    let D := p^d
    ((range T).filter (fun t => A∣M*t+a ∧ (carries p ((M*t+a)/A) 0).card<e)).card ≤
      (T/(A*D)+1)*((h+1)^d*(∑ j ∈ range e,d.choose j)) := by
  classical
  intro p A D
  let P := A*D
  let B := (range T).filter (fun t => A∣M*t+a ∧ (carries p ((M*t+a)/A) 0).card<e)
  let F := (range D).filter (fun x => (trace p x false d).count true<e)
  let f := fun t : ℕ => (t/P,((M*t+a)/A)%D)
  have dp : 0<D := pow_pos (by omega : 0<p) d
  have incl : B.image f ⊆ (range (T/P+1)) ×ˢ F := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨lim,_,bad⟩ := Finset.mem_filter.mp ht
    have order : t/P≤T/P := Nat.div_le_div_right (Finset.mem_range.mp lim).le
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ dp),?_⟩⟩
    change (trace p (((M*t+a)/A)%p^d) false d).count true<e
    rw [trace_count_mod _ _ _ hp]
    exact (trace_count_le_full p _ d hp false).trans_lt bad
  have inj : Set.InjOn f (↑B : Set ℕ) := by
    intro x hx y hy eq
    have block : x/P=y/P := congrArg Prod.fst eq
    have res : (M*x+a)/A ≡ (M*y+a)/A [MOD D] := congrArg Prod.snd eq
    have lift := res.mul_left' A
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2.1,Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2.1] at lift
    have cm : P.Coprime M := (cop.pow_left e).mul_left (cop.pow_left d)
    have qr := Nat.ModEq.cancel_left_of_coprime cm (Nat.ModEq.add_right_cancel' a lift)
    change x%P=y%P at qr
    calc x = x%P+P*(x/P) := (Nat.mod_add_div x P).symm
         _ = y%P+P*(y/P) := by rw [qr,block]
         _ = y := Nat.mod_add_div _ _
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (trace_deficient h d e false))

end Erdos396Digits


namespace Erdos396Digits
open Filter Finset Erdos396Cofactor

private lemma choose_sum_le {d : ℕ} (hd : 1≤d) (e : ℕ) :
    (∑ j ∈ range e, d.choose j) ≤ e*d^e := by
  calc _ ≤ ∑ _j ∈ range e,d^e := Finset.sum_le_sum (fun j hj =>
         (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hd (Finset.mem_range.mp hj).le))
       _ = _ := by simp

/-- At every fixed positive valuation, deficient cofactor patterns have natural density zero
among the multipliers of a coprime arithmetic progression. The assertion is uniform in
the shift a once the modulus, valuation and desired proportion have been fixed. -/
theorem fixed_density (h e M : ℕ) (hp : 1<2*h+1) (cop : (2*h+1).Coprime M) (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a : ℕ,
      let p := 2*h+1
      ((((range T).filter (fun t => p^e∣M*t+a ∧ (carries p ((M*t+a)/p^e) 0).card<e)).card:ℕ):ℝ) ≤ ε*T := by
  let p := 2*h+1
  let z : ℝ := ((h:ℝ)+1)/(p:ℝ)
  have ppos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have zp : 0<z := by dsimp [z]; positivity
  have zl : |z|<1 := by
    rw [abs_of_pos zp]
    apply (div_lt_one ppos).mpr
    exact_mod_cast (show h+1<p by dsimp [p]; omega)
  have rate := (tendsto_pow_const_mul_const_pow_of_abs_lt_one e zl).eventually_lt_const
    (by positivity : 0<ε/(2*((e:ℝ)+1)))
  obtain ⟨d,rate,hd⟩ := (rate.and (Filter.eventually_ge_atTop (1:ℕ))).exists
  let A := p^e
  let D := p^d
  let P := A*D
  let H := (h+1)^d*(∑ j ∈ range e,d.choose j)
  have posD : 0<D := pow_pos (by omega : 0<p) d
  have posA : 0<A := pow_pos (by omega : 0<p) e
  have Dle : D≤P := Nat.le_mul_of_pos_left _ posA
  have poly := choose_sum_le hd e
  have bound : H ≤ (h+1)^d*(e*d^e) := Nat.mul_le_mul_left _ poly
  have ratio : (H:ℝ)≤(ε/2)*(D:ℝ) := by
    have rb : (H:ℝ)≤((h:ℝ)+1)^d*((e:ℝ)*(d:ℝ)^e) := by exact_mod_cast bound
    have dp : 0<(p:ℝ)^d := pow_pos ppos _
    change (d:ℝ)^e*z^d<ε/(2*((e:ℝ)+1)) at rate
    rw [show z^d=((h:ℝ)+1)^d/(p:ℝ)^d by simp [z,div_pow],← mul_div_assoc,
      div_lt_iff₀ dp] at rate
    have ep : 0<2*((e:ℝ)+1) := by positivity
    have q : ((d:ℝ)^e*((h:ℝ)+1)^d)*(2*((e:ℝ)+1))< ε*(p:ℝ)^d := by
      have hh := mul_lt_mul_of_pos_right rate ep
      calc _ < (ε/(2*((e:ℝ)+1))*(p:ℝ)^d)*(2*((e:ℝ)+1)) := hh
           _ = _ := by field_simp
    change (H:ℝ)≤(ε/2)*((p^d:ℕ):ℝ)
    push_cast
    nlinarith only [rb,q,mul_nonneg (pow_nonneg (Nat.cast_nonneg d) e) (pow_nonneg (by positivity : (0:ℝ)≤h+1) d)]
  filter_upwards [Filter.eventually_ge_atTop P] with T ht
  intro a
  let W := (range T).filter (fun t => A∣M*t+a ∧ (carries p ((M*t+a)/A) 0).card<e)
  have boundT : W.card≤(T/P+1)*H := progression_bound h d e M a T hp cop
  have blocks : (T/P+1)*D≤2*T := by
    calc _ ≤ (T/P+1)*P := Nat.mul_le_mul_left _ Dle
         _ ≤ 2*T := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self T P; omega
  have br : ((T/P+1:ℕ):ℝ)*(D:ℝ)≤2*(T:ℝ) := by exact_mod_cast blocks
  calc (W.card:ℝ) ≤ ((T/P+1:ℕ):ℝ)*(H:ℝ) := by exact_mod_cast boundT
       _ ≤ ((T/P+1:ℕ):ℝ)*((ε/2)*(D:ℝ)) := mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg _)
       _ ≤ ε*T := by nlinarith only [mul_le_mul_of_nonneg_right br eps.le]

end Erdos396Digits


namespace Erdos396Digits
open Filter Finset Erdos396Cofactor

private lemma multiples_count (P M a T : ℕ) (cop : P.Coprime M) :
    ((range T).filter (fun t => P∣M*t+a)).card ≤ T/P+1 := by
  let B := (range T).filter (fun t => P∣M*t+a)
  have incl : B.image (fun t => t/P) ⊆ range (T/P+1) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    have le : t/P≤T/P := Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).le
    exact Finset.mem_range.mpr (by omega)
  have inj : Set.InjOn (fun t : ℕ => t/P) (↑B : Set ℕ) := by
    intro x hx y hy high
    have eq := (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hx).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hy).2).symm
    have low := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' a eq)
    change x%P=y%P at low
    change x/P=y/P at high
    calc x = x%P+P*(x/P) := (Nat.mod_add_div x P).symm
         _ = y%P+P*(y/P) := by rw [high,low]
         _ = y := Nat.mod_add_div _ _
  have bound := Finset.card_le_card incl
  rwa [Finset.card_image_of_injOn inj,Finset.card_range] at bound

private lemma cofactor_le {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (ip : i<p) :
    (carries p u 0).card ≤ (carries p (p^e*u+i) 0).card := by
  have sub : carries p u 0 ⊆ carries p u (2*i/p^e) := by
    intro j hj
    obtain ⟨jl,ok⟩ := (mem_carries hp).mp hj
    exact (mem_carries hp).mpr ⟨jl,(Nat.add_zero _ ▸ ok).trans (Nat.le_add_right _ _)⟩
  rw [peel_card hp ep ip]
  exact (Finset.card_le_card sub).trans (Nat.le_add_left _ _)

/-- Uniformly in the shift a, the multipliers where one fixed odd base has too few
Kummer carries for its full valuation have density zero in every coprime progression. -/
theorem valuation_density (h M : ℕ) (hp : 1<2*h+1) (cop : (2*h+1).Coprime M)
    (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a i : ℕ, i<2*h+1 →
      let p := 2*h+1
      ((((range T).filter (fun t => (carries p (M*t+a+i) 0).card < padicValNat p (M*t+a))).card:ℕ):ℝ)≤ε*T := by
  let p := 2*h+1
  have p1 : 1<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨E,pe⟩ := pow_unbounded_of_one_lt (4/ε) p1
  let P := p^E
  have pp : 0<P := pow_pos (by omega : 0<p) _
  have largeP : (4:ℝ)≤ε*(P:ℝ) := by
    have q := (div_lt_iff₀ eps).mp pe
    dsimp [P]; push_cast; linarith
  let δ := ε/(2*((E:ℝ)+1))
  have delta : 0<δ := by dsimp [δ]; positivity
  let bad := fun (e a T : ℕ) => (range T).filter (fun t => p^e∣M*t+a ∧ (carries p ((M*t+a)/p^e) 0).card<e)
  have fixed : ∀ᶠ T : ℕ in atTop, ∀ e∈range E, ∀ a, ((bad e a T).card:ℝ)≤δ*T :=
    (Finset.eventually_all (range E)).mpr (fun e _ => fixed_density h e M hp cop δ delta)
  filter_upwards [fixed,Filter.eventually_ge_atTop P] with T small ht
  intro a i ip
  let Z := (range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))
  let H := (range T).filter (fun t => P∣M*t+a)
  have incl : Z ⊆ H ∪ (range E).biUnion (fun e => bad e a T) := by
    intro t ht
    obtain ⟨lim,fail⟩ := Finset.mem_filter.mp ht
    let x := M*t+a
    let e := padicValNat p x
    have div : p^e∣x := pow_padicValNat_dvd
    by_cases q : E≤e
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨lim,(pow_dvd_pow p q).trans div⟩))
    · have ep : 0<e := Nat.zero_lt_of_lt fail
      have l := cofactor_le (u:=x/p^e) hp ep ip
      rw [Nat.mul_div_cancel' div] at l
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e,Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨lim,div,l.trans_lt fail⟩⟩))
  have cover : Z.card ≤ H.card+ ∑ e ∈ range E,(bad e a T).card :=
    (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have high : H.card*P≤2*T := by
    calc H.card*P ≤ (T/P+1)*P := Nat.mul_le_mul_right _ (multiples_count P M a T (cop.pow_left E))
         _ ≤ _ := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self T P; omega
  have hr : (H.card:ℝ)*(P:ℝ)≤2*(T:ℝ) := by exact_mod_cast high
  have hs : (H.card:ℝ)≤(ε/2)*T := by
    have product := mul_le_mul_of_nonneg_left largeP (Nat.cast_nonneg H.card)
    have hε := mul_le_mul_of_nonneg_right hr eps.le
    nlinarith only [product,hε]
  have sum : (∑ e ∈ range E,((bad e a T).card:ℝ)) ≤ E*(δ*T) := by
    calc _ ≤ ∑ _e ∈ range E,δ*(T:ℝ) := Finset.sum_le_sum (fun e he => small e he a)
         _ = _ := by simp
  have ds : (E:ℝ)*δ≤ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have cv : (Z.card:ℝ)≤(H.card:ℝ)+∑ e ∈ range E,((bad e a T).card:ℝ) := by exact_mod_cast cover
  calc (Z.card:ℝ) ≤ _ := cv
       _ ≤ ε*T := by nlinarith only [hs,sum,mul_le_mul_of_nonneg_right ds (Nat.cast_nonneg T)]

end Erdos396Digits



namespace Erdos396Digits
open Finset

/-- A binomial tilt with integral coefficients. -/
private lemma tail_tilt (d r e : ℕ) (ed : e≤d) (er : e≤r) :
    4^d*(∑ j ∈ range e,d.choose j) ≤ 4^r*5^d := by
  have full : (∑ j ∈ range (d+1),4^(d-j)*d.choose j)=5^d := by
    simpa only [one_pow,one_mul,Nat.cast_id,show (1:ℕ)+4=5 by decide] using (add_pow (1:ℕ) 4 d).symm
  have incl : range e⊆range (d+1) := Finset.range_mono (by omega)
  rw [Finset.mul_sum]
  calc _ ≤ ∑ j ∈ range e,4^r*(4^(d-j)*d.choose j) := by
         apply Finset.sum_le_sum
         intro j hj
         have je := Finset.mem_range.mp hj
         calc 4^d*d.choose j = (4^j*4^(d-j))*d.choose j := by rw [← pow_add]; congr 2; omega
              _ ≤ (4^r*4^(d-j))*d.choose j :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
              _ = _ := by ring
       _ = 4^r*(∑ j ∈ range e,4^(d-j)*d.choose j) := (Finset.mul_sum ..).symm
       _ ≤ 4^r*(∑ j ∈ range (d+1),4^(d-j)*d.choose j) :=
         Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; positivity))
       _ = _ := by rw [full]

/-- At sixteen digits per required carry, each low-valuation failure costs at least a
factor 4^r, uniformly in every odd base >=3. All constants are integral. -/
theorem rare_patterns (h r e : ℕ) (hh : 1≤h) (er : e≤r) :
    4^r*((h+1)^(16*r)*(∑ j ∈ range e,(16*r).choose j)) ≤ (2*h+1)^(16*r) := by
  let d := 16*r
  let p := 2*h+1
  let S := ∑ j ∈ range e,d.choose j
  have bounds : 4^d*S≤4^r*5^d := tail_tilt d r e (by dsimp [d]; omega) er
  have density : 3^d*(h+1)^d ≤ 2^d*p^d := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by dsimp [p]; omega) d
  have constant : 16^r*5^d ≤ 6^d := by
    dsimp [d]
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  change 4^r*((h+1)^d*S)≤p^d
  apply Nat.le_of_mul_le_mul_left (c:=12^d) _ (by positivity)
  calc 12^d*(4^r*((h+1)^d*S)) = 4^r*(3^d*(h+1)^d)*(4^d*S) := by
         rw [show (12:ℕ)=3*4 by decide,mul_pow]; ring
       _ ≤ 4^r*(2^d*p^d)*(4^r*5^d) := Nat.mul_le_mul (Nat.mul_le_mul_left _ density) bounds
       _ = (2^d*p^d)*(16^r*5^d) := by rw [show (16:ℕ)=4*4 by decide,mul_pow]; ring
       _ ≤ (2^d*p^d)*6^d := Nat.mul_le_mul_left _ constant
       _ = _ := by rw [show (12:ℕ)=2*6 by decide,mul_pow]; ring

end Erdos396Digits


namespace Erdos396Digits
open Filter Finset Erdos396Cofactor

private lemma period_fits (p e r : ℕ) (lp : 1≤p) (up : p≤2^r) (er : e≤r) :
    p^e*p^(16*r) ≤ 2^(17*r^2) := by
  rw [← pow_add]
  calc p^(e+16*r) ≤ p^(17*r) := Nat.pow_le_pow_right lp (by omega)
       _ ≤ (2^r)^(17*r) := Nat.pow_le_pow_left up _
       _ = _ := by rw [← pow_mul]; congr 1; ring

private lemma count_cover (p M a i T E : ℕ) (hp : 1<p) (ip : i<p) :
    ((range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))).card ≤
    ((range T).filter (fun t => p^E∣M*t+a)).card+
      ∑ e ∈ range E,((range T).filter (fun t => p^e∣M*t+a ∧ (carries p ((M*t+a)/p^e) 0).card<e)).card := by
  let Z := (range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))
  let H := (range T).filter (fun t => p^E∣M*t+a)
  let bad := fun e => (range T).filter (fun t => p^e∣M*t+a ∧ (carries p ((M*t+a)/p^e) 0).card<e)
  have incl : Z ⊆ H ∪ (range E).biUnion bad := by
    intro t ht
    obtain ⟨lim,fail⟩ := Finset.mem_filter.mp ht
    let x := M*t+a
    let e := padicValNat p x
    have div : p^e∣x := pow_padicValNat_dvd
    by_cases q : E≤e
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨lim,(pow_dvd_pow p q).trans div⟩))
    · have ep : 0<e := Nat.zero_lt_of_lt fail
      have l := cofactor_le (u:=x/p^e) hp ep ip
      rw [Nat.mul_div_cancel' div] at l
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e,Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨lim,div,l.trans_lt fail⟩⟩))
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- Uniform finite bound for one base in the growing range p<=2^r. -/
theorem one_base (h M a i r T : ℕ) (hh : 1≤h) (ip : i<2*h+1)
    (cop : (2*h+1).Coprime M) (band : 2*h+1≤2^r) (time : 2^(17*r^2)≤T) :
    let p := 2*h+1
    ((((range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))).card:ℕ):ℝ) ≤
      2*(T:ℝ)*((1/3:ℝ)^r+r*(1/4:ℝ)^r) := by
  intro p
  let d := 16*r
  have hp : 3≤p := by dsimp [p]; omega
  have pos : 0<p := by omega
  have room (P : ℕ) (fit : P≤T) : (T/P+1)*P≤2*T := by
    rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self T P; omega
  let H := (range T).filter (fun t => p^r∣M*t+a)
  let F := fun e => (range T).filter (fun t => p^e∣M*t+a ∧ (carries p ((M*t+a)/p^e) 0).card<e)
  have high : 3^r*H.card≤2*T := by
    have Dpos : 0<p^(16*r) := pow_pos pos _
    have fit := (period_fits p r r (by omega) band le_rfl).trans time
    have single : p^r≤T := (Nat.le_mul_of_pos_right _ Dpos).trans fit
    calc 3^r*H.card ≤ p^r*(T/p^r+1) :=
           Nat.mul_le_mul (Nat.pow_le_pow_left hp r) (multiples_count _ _ _ _ (cop.pow_left r))
         _ ≤ _ := by rw [Nat.mul_comm]; exact room _ single
  have low (e : ℕ) (er : e∈range r) : 4^r*(F e).card≤2*T := by
    let P := p^e*p^d
    let D := p^d
    let U := (h+1)^d*(∑ j ∈ range e,d.choose j)
    have fit : P≤T := (period_fits p e r (by omega) band (Finset.mem_range.mp er).le).trans time
    have factor : 4^r*U≤D := rare_patterns h r e hh (Finset.mem_range.mp er).le
    have bound : (F e).card≤(T/P+1)*U := progression_bound h d e M a T (by omega) cop
    have mid : D≤P := Nat.le_mul_of_pos_left _ (pow_pos pos _)
    calc 4^r*(F e).card ≤ 4^r*((T/P+1)*U) := Nat.mul_le_mul_left _ bound
         _ = (T/P+1)*(4^r*U) := by ring
         _ ≤ (T/P+1)*P := Nat.mul_le_mul_left _ (factor.trans mid)
         _ ≤ 2*T := room _ fit
  have high' : (H.card:ℝ)≤2*(T:ℝ)*(1/3:ℝ)^r := by
    rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (show H.card*3^r≤2*T by simpa only [Nat.mul_comm] using high)
  have low' (e : ℕ) (he : e∈range r) : ((F e).card:ℝ)≤2*(T:ℝ)*(1/4:ℝ)^r := by
    rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (show (F e).card*4^r≤2*T by simpa only [Nat.mul_comm] using low e he)
  have total : (∑ e ∈ range r,((F e).card:ℝ)) ≤ r*(2*(T:ℝ)*(1/4:ℝ)^r) := by
    calc _ ≤ ∑ _e ∈ range r,2*(T:ℝ)*(1/4:ℝ)^r := Finset.sum_le_sum low'
         _ = _ := by simp
  have cv := count_cover p M a i T r (by omega) ip
  let Z := (range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))
  have cv' : (Z.card:ℝ)≤(H.card:ℝ)+∑ e ∈ range r,((F e).card:ℝ) := by exact_mod_cast cv
  calc (Z.card:ℝ) ≤ _ := cv'
       _ ≤ 2*(T:ℝ)*((1/3:ℝ)^r+(r:ℝ)*(1/4:ℝ)^r) := by linarith

end Erdos396Digits


namespace Erdos396Digits
open Filter Finset Erdos396Cofactor
open scoped Classical

private lemma join_rate (r : ℕ) :
    (2:ℝ)^r*((1/3:ℝ)^r+(r:ℝ)*(1/4:ℝ)^r) =
      (2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r := by
  calc _ = (2:ℝ)^r*(1/3:ℝ)^r+(r:ℝ)*((2:ℝ)^r*(1/4:ℝ)^r) := by ring
       _ = _ := by rw [← mul_pow,← mul_pow]; norm_num

/-- All eligible primes through 2^r together have a vanishing failure proportion,
uniformly in the coprime progression and shift, as soon as T>=2^(17r²). -/
theorem whole_band (M a i r T : ℕ) (time : 2^(17*r^2)≤T) :
    let S := (Icc 3 (2^r)).filter (fun p => p.Prime ∧ p.Coprime M ∧ i<p)
    ((((range T).filter (fun t => ∃ p∈S,
      (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))).card:ℕ):ℝ) ≤
      2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r) := by
  classical
  intro S
  let Z := fun p : ℕ => (range T).filter (fun t => (carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))
  let V := (range T).filter (fun t => ∃ p∈S,(carries p (M*t+a+i) 0).card<padicValNat p (M*t+a))
  let C := 2*(T:ℝ)*((1/3:ℝ)^r+(r:ℝ)*(1/4:ℝ)^r)
  have incl : V ⊆ S.biUnion Z := by
    intro t ht
    obtain ⟨lim,p,pm,fail⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨p,pm,Finset.mem_filter.mpr ⟨lim,fail⟩⟩
  have count : S.card ≤ 2^r := by
    have le := Finset.card_le_card (Finset.filter_subset (fun p => p.Prime ∧ p.Coprime M ∧ i<p) (Icc 3 (2^r)))
    change S.card≤(Icc 3 (2^r)).card at le
    rw [Nat.card_Icc] at le
    exact le.trans (Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left (by decide : 1≤3) _))
  have each (p : ℕ) (pm : p∈S) : ((Z p).card:ℝ)≤C := by
    obtain ⟨bounds,prime,cop,ip⟩ := Finset.mem_filter.mp pm
    obtain ⟨lp,up⟩ := Finset.mem_Icc.mp bounds
    obtain ⟨h,hh⟩ := prime.odd_of_ne_two (by omega)
    subst p
    exact one_base h M a i r T (by omega) ip cop up time
  have cv : V.card ≤ ∑ p ∈ S,(Z p).card := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  calc (V.card:ℝ) ≤ ∑ p ∈ S,((Z p).card:ℝ) := by exact_mod_cast cv
       _ ≤ ∑ _p ∈ S,C := Finset.sum_le_sum each
       _ = (S.card:ℝ)*C := by simp
       _ ≤ (2:ℝ)^r*C := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by dsimp [C]; positivity)
       _ = 2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r) := by
         dsimp [C]
         rw [← join_rate]
         ring

/-- The same estimate for all k+1 offsets, even with arbitrary independent affine shifts. -/
theorem all_offsets (k M r T : ℕ) (a : ℕ→ℕ) (time : 2^(17*r^2)≤T) :
    let S := fun i : ℕ => (Icc 3 (2^r)).filter (fun p => p.Prime ∧ p.Coprime M ∧ i<p)
    ((((range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈S i,
      (carries p (M*t+a i+i) 0).card<padicValNat p (M*t+a i))).card:ℕ):ℝ) ≤
      ((k:ℝ)+1)*(2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r)) := by
  classical
  intro S
  let Z := fun i : ℕ => (range T).filter (fun t => ∃ p∈S i,(carries p (M*t+a i+i) 0).card<padicValNat p (M*t+a i))
  let V := (range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈S i,(carries p (M*t+a i+i) 0).card<padicValNat p (M*t+a i))
  let C := 2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r)
  have incl : V ⊆ (range (k+1)).biUnion Z := by
    intro t ht
    simp only [V,Finset.mem_filter] at ht
    obtain ⟨lim,i,im,p,pm,fail⟩ := ht
    exact Finset.mem_biUnion.mpr ⟨i,im,Finset.mem_filter.mpr ⟨lim,p,pm,fail⟩⟩
  have cv : V.card ≤ ∑ i ∈ range (k+1),(Z i).card := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  calc (V.card:ℝ) ≤ ∑ i ∈ range (k+1),((Z i).card:ℝ) := by exact_mod_cast cv
       _ ≤ ∑ _i ∈ range (k+1),C := Finset.sum_le_sum (fun i _ => whole_band M (a i) i r T time)
       _ = ((k:ℝ)+1)*(2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r)) := by simp [C]

theorem rate_zero (k : ℕ) :
    Tendsto (fun r : ℕ => ((k:ℝ)+1)*(2*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r))) atTop (nhds 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)
  have b := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by norm_num : |(1/2:ℝ)|<1)
  simpa only [pow_one,add_zero,mul_zero] using ((a.add b).const_mul 2).const_mul ((k:ℝ)+1)

end Erdos396Digits


namespace Erdos396Digits
open Filter Finset Erdos396Cofactor
open scoped Classical

private lemma sound_when_enough {p n i : ℕ} (hp : p.Prime) (odd : Odd p) (ip : i<p)
    (ni : i<n) (dv : p∣n-i) (enough : padicValNat p (n-i)≤(carries p n 0).card) :
    let e := padicValNat p (n-i)
    let u := Nat.divMaxPow (n-i) p
    let c := 2*i/p^e
    (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
      e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter (fun j => p^j≤2*(u%p^j)+c)).card) := by
  intro e u c
  have ep : 0<e := by simpa only [e,← Nat.factorization_def _ hp] using hp.factorization_pos_of_dvd (by omega) dv
  have exactPower : p^e*u=n-i := Nat.pow_padicValNat_mul_divMaxPow _ _
  have up : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at exactPower
    omega
  have form : p^e*u+i=n := by omega
  have many : e≤(carries p (p^e*u+i) 0).card := by simpa only [form] using enough
  constructor
  · intro low
    have le := (necessary hp.one_lt ep up low many).1
    obtain ⟨v,hv⟩ := odd.pow (n:=e)
    omega
  · intro _
    rw [peel_card hp.one_lt ep ip] at many
    exact many

/-- Apply the uniform growing-band sieve to every offset of the prescribed factorial progression. -/
theorem factorial_small_sieve (k m : ℕ) (hk : 6<k) (hm : 0 < m) :
    ∀ᶠ r : ℕ in atTop, ∀ T : ℕ, 2^(17*r^2)≤T →
    let M := (k+1).factorial^(k+1)
    let N := fun t : ℕ => (t+1)*M-1
    let ok := fun t i p : ℕ =>
      let e := padicValNat p (N t-i)
      let u := Nat.divMaxPow (N t-i) p
      let c := 2*i/p^e
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter
          (fun j => p^j≤2*(u%p^j)+c)).card)
    m*((range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (2^r),
      p.Prime ∧ p∣N t-i ∧ ¬ok t i p)).card<T := by
  classical
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have eventual := (rate_zero k).eventually_lt_const (show 0<(1:ℝ)/m by positivity)
  filter_upwards [eventual] with r rate
  intro T fit M N ok
  let a := fun i : ℕ => M-1-i
  let B := (range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (2^r),p.Prime ∧ p∣N t-i ∧ ¬ok t i p)
  let S := fun i : ℕ => (Icc 3 (2^r)).filter (fun p => p.Prime ∧ p.Coprime M ∧ i<p)
  let U := (range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈S i,
    (carries p (M*t+a i+i) 0).card<padicValNat p (M*t+a i))
  have base : k+2≤M := by
    have f := Nat.self_le_factorial (k+1)
    have p := Nat.pow_le_pow_left f 2
    have q : (k+1).factorial^2≤M := Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
    nlinarith only [p,q,hk]
  have incl : B⊆U := by
    intro t ht
    simp only [B,Finset.mem_filter] at ht
    obtain ⟨lim,i,im,p,pb,pp,dv,fail⟩ := ht
    obtain ⟨lp,up⟩ := Finset.mem_Ioc.mp pb
    have ik := Finset.mem_range.mp im
    have nbig : i<N t := by
      have mul : M ≤ (t+1)*M := Nat.le_mul_of_pos_left M (Nat.succ_pos t)
      change i < (t+1)*M-1
      omega
    have cop : p.Coprime M := (pp.coprime_iff_not_dvd.mpr (fun f => (by
      have := pp.dvd_factorial.mp f
      omega : False))).pow_right (k+1)
    have pm : p∈S i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,up⟩,pp,cop,by omega⟩
    have form : M*t+a i+i=N t := by
      dsimp [N,a]
      rw [Nat.add_mul,one_mul,Nat.mul_comm t M]
      omega
    have sub : M*t+a i=N t-i := by omega
    simp only [U,Finset.mem_filter]
    refine ⟨lim,i,im,p,pm,?_⟩
    rw [form,sub]
    by_contra! many
    exact fail (sound_when_enough pp (pp.odd_of_ne_two (by omega)) (by omega) nbig dv many)
  have ul := all_offsets k M r T a fit
  have cv : (B.card:ℝ)≤(U.card:ℝ) := by exact_mod_cast Finset.card_le_card incl
  let z : ℝ := ((k:ℝ)+1)*(2*((2/3:ℝ)^r+r*(1/2:ℝ)^r))
  have bound : (B.card:ℝ)≤(T:ℝ)*z := by
    refine cv.trans ?_
    change (U.card:ℝ)≤((k:ℝ)+1)*(2*(T:ℝ)*((2/3:ℝ)^r+(r:ℝ)*(1/2:ℝ)^r)) at ul
    dsimp [z]
    nlinarith only [ul]
  have tp : 0<T := (pow_pos (by decide : 0<2) _).trans_le fit
  have realT : 0<(T:ℝ) := by exact_mod_cast tp
  have strict := bound.trans_lt (mul_lt_mul_of_pos_left (show z<1/(m:ℝ) from rate) realT)
  rw [mul_one_div,lt_div_iff₀ mp] at strict
  change m*B.card<T
  exact_mod_cast (show (m:ℝ)*(B.card:ℝ)<T by linarith)

end Erdos396Digits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R1.H1 := Erdos396Digits.factorial_small_sieve
