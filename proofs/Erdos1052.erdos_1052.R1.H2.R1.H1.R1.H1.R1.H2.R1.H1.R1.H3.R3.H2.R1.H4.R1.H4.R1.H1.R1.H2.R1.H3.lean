import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib
/-! Two distinct successors cannot both be divisible by nine in the 47 branch. The proof bounds the next prime and checks every remaining choice. The tail estimate uses the geometric inequality in the imported reductions. -/
open Finset
open scoped BigOperators
namespace TernarySearch

def allowance (n : ℕ) : ℚ := ((n:ℚ)+1)/(n-1)
def wt (n p : ℕ) : ℚ :=
  if p ≤ 2 then 1 else min ((p:ℚ)/(p-1)) (allowance n)

theorem allowance_ge (n : ℕ) (hn : 4 ≤ n) : 1 ≤ allowance n := by
  have h : (4:ℚ)≤n := by exact_mod_cast hn
  unfold allowance
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem wt_ge {n : ℕ} (hn : 4≤n) (q : ℕ) : 1 ≤ wt n q := by
  unfold wt
  split
  · rfl
  · apply le_min _ (allowance_ge n hn)
    have h : (2:ℚ)<q := by exact_mod_cast (show 2<q by omega)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

theorem wt_cap {n : ℕ} (hn : 4≤n) (q : ℕ) : wt n q ≤ allowance n := by
  unfold wt
  split
  · exact allowance_ge _ hn
  · exact min_le_right _ _

theorem wt_big {n p : ℕ} (hn : 4≤n) (h : n≤p) : wt n p = (p:ℚ)/(p-1) := by
  have hn' : (4:ℚ)≤n := by exact_mod_cast hn
  have hp' : (n:ℚ)≤p := by exact_mod_cast h
  simp only [wt,if_neg (show ¬p≤2 by omega)]
  apply min_eq_left
  unfold allowance
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

def value (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem value_ge {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ value w n := by
  unfold value
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L h =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) h

theorem value_mul (w : ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    value w (a*b) = value w a * value w b := by
  unfold value
  rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq, List.map_append, List.prod_append]

theorem value_prime (w : ℕ → ℚ) {q : ℕ} (hq : q.Prime) : value w q = w q := by
  simp [value, Nat.primeFactorsList_prime hq]

theorem value_dvd {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ}
    (hb : b ≠ 0) (h : a ∣ b) : value w a ≤ value w b := by
  obtain ⟨c, rfl⟩ := h
  rw [value_mul w (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (by linarith [value_ge hw a]) (value_ge hw c)

theorem value_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, f p ≠ 0) :
    value w (∏ p ∈ T, f p) = ∏ p ∈ T, value w (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [value]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, value_mul]
    · rw [ih (fun q hq => hf q (mem_insert_of_mem hq))]
    · exact hf p (mem_insert_self p T)
    · exact Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))


theorem value_twopow (n b : ℕ) : value (wt n) (2^b) = 1 := by
  induction b with
  | zero => simp [value]
  | succ b h => rw [pow_succ,value_mul _ (by positivity) (by decide),h,value_prime _ Nat.prime_two]; norm_num [wt]

theorem value_slots (n : ℕ) (hn : 4≤n) {B : List ℕ} (hp : ∀ p∈B,p.Prime) :
    value (wt n) B.prod ≤ (allowance n)^B.length := by
  induction B with
  | nil => simp [value]
  | cons p B ih =>
    have pr := hp p (by simp)
    have ps : ∀ q∈B,q.Prime := fun q h => hp q (by simp [h])
    have pos : B.prod ≠ 0 := List.prod_ne_zero (fun hz => (ps _ hz).ne_zero rfl)
    simp only [List.prod_cons,List.length_cons,pow_succ',value_mul _ pr.ne_zero pos,value_prime _ pr]
    exact mul_le_mul (wt_cap hn p) (ih ps) (zero_le_one.trans (value_ge (wt_ge hn) _))
      (zero_le_one.trans (allowance_ge n hn))

def gain (p : ℕ) : ℚ := ((p:ℚ)+1)/p

theorem tail_product (T : Finset ℕ) (b n : ℕ) (B : List ℕ) (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p ∈ T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p)) :
    (∏ p∈T,gain p) ≤ allowance n ^ B.length * (((n:ℚ)+1)/(n-3)) := by
  classical
  have hr : (4:ℚ) ≤ n := by exact_mod_cast hn
  let L := T.filter (fun p => ∃ j:ℕ,p+1=2^j)
  let tail := fun p:ℕ => if p∈L then allowance p else 1
  have inL {p : ℕ} (h : p∈L) := (mem_filter.mp h).2
  have leTail : ∏ p∈T, tail p ≤ ((n:ℚ)+1)/(n-3) := by
    rw [← Finset.prod_subset (f:=tail) (Finset.filter_subset (fun p => ∃ j:ℕ,p+1=2^j) T)
      (fun p _ h => by change (if p∈L then allowance p else 1)=1; rw [if_neg h])]
    calc
      _ = ∏ p∈L, allowance p := Finset.prod_congr rfl (fun p h => by simp [tail,h])
      _ ≤ _ := by
        apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound L.card L n rfl hn
        · exact fun p h => (ht p (mem_filter.mp h).1).2
        · intro p h q hq lt
          obtain ⟨i,hi⟩ := inL h
          obtain ⟨j,hj⟩ := inL hq
          have ij : i<j := by
            by_contra! rev
            have := Nat.pow_le_pow_right (by decide : 0<2) rev
            omega
          have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from ij)
          rw [pow_succ] at hpow
          omega
  have point (p:ℕ) (h:p∈T) : gain p * wt n p ≤ value (wt n) (p+1) * tail p := by
    obtain ⟨pr,le⟩ := ht p h
    have pR : (n:ℚ)≤p := by exact_mod_cast le
    have ident : gain p * wt n p = allowance p := by
      rw [wt_big hn le]; unfold gain allowance; field_simp [show (p:ℚ) ≠ 0 by linarith, show (p:ℚ)-1 ≠ 0 by linarith]
    rw [ident]
    by_cases hm : p∈L
    · simpa [tail,hm] using le_mul_of_one_le_left
        (zero_le_one.trans (allowance_ge p (by omega))) (value_ge (wt_ge hn) (p+1))
    · simp only [tail,if_neg hm,mul_one]
      have oddfac : ∃ q : ℕ,q.Prime ∧ q≠2 ∧ q∣p+1 := by
        by_contra! hno
        exact hm (mem_filter.mpr ⟨h,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime hno⟩)
      obtain ⟨q,qp,q2,qd⟩ := oddfac
      have even : 2 ∣ p+1 := by
        obtain ⟨k,e⟩ := pr.odd_of_ne_two (by omega)
        exact ⟨k+1,by omega⟩
      have co := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
      have small := Nat.le_of_dvd (by omega : 0<p+1) (co.mul_dvd_of_dvd_of_dvd even qd)
      have qR : (2:ℚ)<q := by exact_mod_cast (lt_of_le_of_ne qp.two_le (Ne.symm q2))
      have smR : 2*(q:ℚ)≤p+1 := by exact_mod_cast small
      have dv := value_dvd (wt_ge hn) (Nat.succ_ne_zero p) qd
      rw [value_prime _ qp] at dv
      apply le_trans _ dv
      simp only [wt,if_neg (not_le_of_gt (lt_of_le_of_ne qp.two_le (Ne.symm q2)))]
      apply le_min
      · unfold allowance; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
      · unfold allowance; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
  have pp : 0 < ∏ p∈T,p := Finset.prod_pos (fun p h => (ht p h).1.pos)
  have pb : B.prod ≠ 0 := List.prod_ne_zero (fun hz => (hpB _ hz).ne_zero rfl)
  have dv := value_dvd (wt_ge hn) (by positivity : 2^b*B.prod*(∏ p∈T,p)≠0) hd
  have expandU := value_prod (wt n) T (fun p : ℕ => p+1) (fun p _ => Nat.succ_ne_zero p)
  have expandV := value_prod (wt n) T id (fun p h => (ht p h).1.ne_zero)
  change value (wt n) (∏ p∈T,p) = (∏ p∈T,value (wt n) p) at expandV
  rw [value_mul _ (by positivity) pp.ne',value_mul _ (by positivity) pb,value_twopow, one_mul,expandU,expandV] at dv
  rw [Finset.prod_congr rfl (fun p h => value_prime (wt n) (ht p h).1)] at dv
  have allprod := Finset.prod_le_prod (s:=T) (fun p h => show 0≤gain p*wt n p from
    mul_nonneg (by unfold gain; positivity) (zero_le_one.trans (wt_ge hn p))) point
  simp only [Finset.prod_mul_distrib] at allprod
  have wpos : 0<∏ p∈T,wt n p := Finset.prod_pos (fun p _ => zero_lt_one.trans_le (wt_ge hn p))
  have tpos : 0≤∏ p∈T,tail p := Finset.prod_nonneg (fun p h => by
    dsimp [tail]; split_ifs
    · exact zero_le_one.trans (allowance_ge p (hn.trans (ht p h).2))
    · norm_num)
  apply le_of_mul_le_mul_right _ wpos
  calc
    _ ≤ _ := allprod
    _ ≤ (allowance n^B.length * (∏ p∈T, wt n p)) * (((n:ℚ)+1)/(n-3)) :=
      mul_le_mul (dv.trans (mul_le_mul_of_nonneg_right (value_slots n hn hpB) wpos.le))
        leTail tpos (mul_nonneg (pow_nonneg (zero_le_one.trans (allowance_ge n hn)) _) wpos.le)
    _ = _ := by ring
theorem tail_linear (T : Finset ℕ) (b n : ℕ) (B : List ℕ) (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p ∈ T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p)) :
    (∏ p∈T,gain p) * (1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)) ≤ 1 := by
  have nR : (4:ℚ)≤n := by exact_mod_cast hn
  let x : ℚ := 2/((n:ℚ)+1)
  have hx : 0≤x := by dsimp [x]; positivity
  have hle : x≤1 := by dsimp [x]; rw [div_le_iff₀ (by linarith)]; linarith
  have hz : 0≤1-2*x := by dsimp [x]; field_simp; linarith
  have bern (k:ℕ) : 1-(k:ℚ)*x ≤ (1-x)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        _ ≤ (1-(k:ℚ)*x)*(1-x) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) (sq_nonneg x)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
  have inv : 1-x = ((n:ℚ)-1)/(n+1) := by dsimp [x]; field_simp; ring
  have inv' : 1-2*x = ((n:ℚ)-3)/(n+1) := by dsimp [x]; field_simp; ring
  have lower : 1-(2*(B.length:ℚ)+4)/((n:ℚ)+1) ≤ (1-x)^B.length*(1-2*x) := by
    calc
      _ = 1-((B.length:ℚ)+2)*x := by dsimp [x]; ring
      _ ≤ (1-(B.length:ℚ)*x)*(1-2*x) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) B.length) (sq_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (bern _) hz
  have hprod : 0≤∏ p∈T,gain p := Finset.prod_nonneg (fun p _ => by unfold gain; positivity)
  apply (mul_le_mul_of_nonneg_left lower hprod).trans
  apply (mul_le_mul_of_nonneg_right (tail_product T b n B hn hpB ht hd)
    (mul_nonneg (pow_nonneg (by linarith : 0≤1-x) _) hz)).trans
  rw [inv,inv']
  have hi : allowance n * (((n:ℚ)-1)/(n+1)) = 1 := by unfold allowance; field_simp [show (n:ℚ)-1 ≠ 0 by linarith,show (n:ℚ)+1≠0 by linarith]
  have hz' : (((n:ℚ)+1)/(n-3))*(((n:ℚ)-3)/(n+1))=1 := by field_simp [show (n:ℚ)-3≠0 by linarith,show (n:ℚ)+1≠0 by linarith]
  calc
    _ = (allowance n * (((n:ℚ)-1)/(n+1)))^B.length * ((((n:ℚ)+1)/(n-3))*(((n:ℚ)-3)/(n+1))) := by rw [mul_pow]; ring
    _ ≤ 1 := by rw [hi,hz']; simp

def loNum : ℕ := (2*3^5*257*37*31*47)*2^262
def loDen : ℕ := (2^27*48)*(2^262+1)
def hiNum : ℕ := 2*3^5*257*37*31*47
def hiDen : ℕ := 2^27*48

theorem upperIndex {T : Finset ℕ} {b n u v : ℕ} {B : List ℕ} (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p∈T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p))
    (low : (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈T,gain p))
    (gap : loDen*u<loNum*v) :
    n+1 ≤ ((2*B.length+4)*(loNum*v))/(loNum*v-loDen*u) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have nR : (4:ℚ)≤n := by exact_mod_cast hn
  have ub := tail_linear T b n B hn hpB ht hd
  have need : ((n:ℚ)+1)*((loNum:ℚ)*v-loDen*u) ≤ (2*(B.length:ℚ)+4)*(loNum*v) := by
    by_cases pos : 0≤1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)
    · have H := mul_le_mul_of_nonneg_right low pos
      have H' := mul_le_mul_of_nonneg_left ub (by positivity : 0≤(loDen:ℚ)*u)
      have res : (loNum:ℚ)*v*(1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)) ≤ (loDen:ℚ)*u := by nlinarith only [H,H']
      field_simp at res
      linarith only [res]
    · have r : (n:ℚ)+1 < 2*(B.length:ℚ)+4 := by
        have := lt_of_not_ge pos
        have h : 1 < (2*(B.length:ℚ)+4)/((n:ℚ)+1) := by linarith
        have hh := (lt_div_iff₀ (by linarith)).mp h
        linarith
      calc
        _ ≤ ((n:ℚ)+1)*(loNum*v) := mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg (α:=ℚ) loDen) (Nat.cast_nonneg u))) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right r.le (by positivity)
  have ce : ((loNum*v-loDen*u:ℕ):ℚ)=(loNum:ℚ)*v-loDen*u := by rw [Nat.cast_sub gap.le]; push_cast; rfl
  rw [←ce] at need
  exact_mod_cast need
def nonOdd3 (p : ℕ) : ℕ := (p+1).factorization 3

def Shape (T : Finset ℕ) (t : ℕ) : Prop :=
  (t=0 ∨ t=2 ∨ t=4) ∧ (∑ p∈T,nonOdd3 p)=t ∧ ∀ p∈T, nonOdd3 p=0 ∨ nonOdd3 p=2

def costs (t : ℕ) : List ℕ := if 2≤t then [0,2] else [0]

theorem take_cost {T : Finset ℕ} {p t : ℕ} (hs : Shape T t) (hp : p∈T) :
    nonOdd3 p ∈ costs t ∧ nonOdd3 p ≤ t ∧ Shape (T.erase p) (t-nonOdd3 p) := by
  obtain ⟨ht,hs,hc⟩ := hs
  have hsum : nonOdd3 p + (∑ r∈T.erase p,nonOdd3 r) = t := by
    rw [←hs]; exact Finset.add_sum_erase T nonOdd3 hp
  have h := hc p hp
  refine ⟨?_,by omega,?_,by omega,fun q hq => hc q (Finset.mem_of_mem_erase hq)⟩
  · unfold costs; split_ifs <;> simp <;> omega
  · omega

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::ps =>
    let l := splits ps
    (l.map (fun v => (v.1,p::v.2))) ++ (l.map (fun v => (p*v.1,v.2)))

theorem splits_cover {B : List ℕ} (hB : ∀ p∈B,p.Prime) {d : ℕ} (hd : d ∣ B.prod) :
    ∃ rest : List ℕ, (d,rest) ∈ splits B ∧ ∀ p∈rest,p.Prime := by
  induction B generalizing d with
  | nil =>
    have e : d=1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨[],by simp [splits,e],by simp⟩
  | cons q qs ih =>
    have qp := hB q (by simp)
    have listP : ∀ p∈qs,p.Prime := fun p h => hB p (by simp [h])
    simp only [List.prod_cons] at hd
    by_cases h : q∣d
    · obtain ⟨v,rfl⟩ := h
      have dv : v∣qs.prod := Nat.dvd_of_mul_dvd_mul_left qp.pos hd
      obtain ⟨l,hm,hl⟩ := ih listP dv
      refine ⟨l,?_,hl⟩
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(v,l),hm,rfl⟩
    · have co := (qp.coprime_iff_not_dvd.mpr h).symm
      obtain ⟨l,hm,hl⟩ := ih listP (co.dvd_of_dvd_mul_left hd)
      refine ⟨q::l,?_,?_⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(d,l),hm,rfl⟩
      · simpa using And.intro qp hl

theorem split_prod {B L : List ℕ} {d : ℕ} (h : (d,L) ∈ splits B) : d*L.prod=B.prod := by
  induction B generalizing d L with
  | nil => simp [splits] at h; simp [h.1,h.2]
  | cons p B ih =>
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨v,l⟩,hv,e⟩ | ⟨⟨v,l⟩,hv,e⟩
    · cases e
      simpa [List.prod_cons,mul_left_comm,mul_assoc,mul_comm] using congrArg (p * ·) (ih hv)
    · cases e
      simpa [List.prod_cons,mul_left_comm,mul_assoc,mul_comm] using congrArg (p * ·) (ih hv)
theorem extract_min {S : Finset ℕ} {p b t : ℕ} {B : List ℕ}
    (hB : ∀ q∈B,q.Prime) (hp : p∈S) (hbig : 4≤p) (hle : ∀ q∈S, p≤q)
    (pr : ∀ q∈S,q.Prime) (sh : Shape S t)
    (hd : (∏ q∈S,(q+1)) ∣ 2^b*(3^t*B.prod)*(∏ q∈S,q)) :
    ∃ j ∈ costs t, ∃ d : ℕ, ∃ rest : List ℕ,
      (d,rest) ∈ splits B ∧ (∀ q∈rest,q.Prime) ∧ ∃ k : ℕ, 1 ≤ k ∧
      p+1 = 2^k*(3^j*d) ∧ Shape (S.erase p) (t-j) ∧
      (∏ q∈S.erase p,(q+1)) ∣ 2^b*(3^(t-j)*(p::rest).prod)*(∏ q∈S.erase p,q) := by
  let u := ordCompl[2] (p+1)
  let d := ordCompl[3] u
  let j := nonOdd3 p
  let k := (p+1).factorization 2
  obtain ⟨hm,hjt,sh'⟩ := take_cost sh hp
  have nz : p+1 ≠ 0 := by omega
  have unz : u≠0 := (Nat.ordCompl_pos 2 nz).ne'
  have hj : u.factorization 3 = j := by simp [u,j,nonOdd3,Nat.factorization_ordCompl]
  have hu : 2^k*u=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hu' : 3^j*d=u := by simpa only [←hj] using Nat.ordProj_mul_ordCompl_eq_self u 3
  have eq : p+1 = 2^k*(3^j*d) := by rw [hu',hu]
  have oddp := (pr p hp).odd_of_ne_two (by omega)
  have even : 2 ∣ p+1 := by obtain ⟨v,hv⟩ := oddp; exact ⟨v+1,by omega⟩
  have hk : 1≤k := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even : 2^1∣p+1)
  have dpu : d∣u := Nat.ordCompl_dvd u 3
  have dp : d∣p+1 := dpu.trans (Nat.ordCompl_dvd _ 2)
  have pD : p+1 ∣ 2^b*(3^t*B.prod)*(∏ q∈S,q) :=
    (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans hd
  have co : (p+1).Coprime (∏ q∈S,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hnd : ¬q ∣ p+1 := by
      intro hdiv
      have q2 := hle q hq
      have co := (Nat.coprime_primes Nat.prime_two (pr q hq)).mpr (by omega)
      have leq := Nat.le_of_dvd (by omega : 0<p+1) (co.mul_dvd_of_dvd_of_dvd even hdiv)
      omega
    exact ((pr q hq).coprime_iff_not_dvd.mpr hnd).symm
  have dc2 : d.Coprime 2 := ((Nat.coprime_ordCompl Nat.prime_two nz).coprime_dvd_right dpu).symm
  have dc3 : d.Coprime 3 := (Nat.coprime_ordCompl Nat.prime_three unz).symm
  have dB : d∣B.prod := (dc3.pow_right t).dvd_of_dvd_mul_left <|
    (dc2.pow_right b).dvd_of_dvd_mul_left (dp.trans (co.dvd_of_dvd_mul_right pD))
  obtain ⟨rest,mem,hpr⟩ := splits_cover hB dB
  refine ⟨j,hm,d,rest,mem,hpr,k,hk,eq,sh',?_⟩
  have dpos : 0<d := Nat.ordCompl_pos 3 unz
  have divpos : 0<3^j*d := by positivity
  have hC := split_prod mem
  have pow3 : 3^t = 3^j*3^(t-j) := by rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase S (fun q : ℕ => q+1) hp,
    ←Finset.mul_prod_erase S (fun q : ℕ => q) hp] at hd
  change (p+1)*(∏ q∈S.erase p,(q+1)) ∣ 2^b*(3^t*B.prod)*(p*(∏ q∈S.erase p,q)) at hd
  obtain ⟨z,hz⟩ := hd
  refine ⟨2^k*z,?_⟩
  apply Nat.eq_of_mul_eq_mul_left divpos
  rw [eq,←hC,pow3] at hz
  simp only [List.prod_cons]
  nlinarith only [hz]

def window (m low high : ℕ) : List ℕ :=
  let start := ((low+1)/m).log2+1
  let stop := ((high+1)/m).log2+1
  (List.range (stop-start)).map (fun i => 2^(start+i)*m-1)

theorem mem_window {low high m p k : ℕ} (h : p+1=2^k*m) (hm : 0 < m)
    (hk : 1≤k) (lo : low<p) (hi : p≤high) : p ∈ window m low high := by
  let st := ((low+1)/m).log2+1
  let en := ((high+1)/m).log2+1
  have stle : st≤k := by
    dsimp [st]
    rw [Nat.log2_eq_log_two]
    apply Nat.log_lt_of_lt_pow' (by omega)
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    omega
  have kstop : k<en := by
    dsimp [en]
    rw [Nat.log2_eq_log_two]
    apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  unfold window
  apply List.mem_map.mpr
  refine ⟨k-st,List.mem_range.mpr (by change k-st<en-st; omega),?_⟩
  change 2^(st+(k-st))*m-1=p
  rw [Nat.add_sub_of_le stle]
  omega

theorem gain_one (S : Finset ℕ) (hp : ∀p∈S,0<p) :
    1≤∏ p∈S,gain p := by
  apply Finset.one_le_prod
  intro p h
  unfold gain
  apply (le_div_iff₀ (by exact_mod_cast hp p h)).mpr
  linarith

theorem lowerIndex {S : Finset ℕ} {u v p : ℕ} (hp : p∈S) (hs : ∀p∈S,0<p)
    (high : (hiDen:ℚ)*u*(∏ x∈S,gain x) < (hiNum:ℚ)*v) :
    hiDen*u/(hiNum*v-hiDen*u) < p := by
  have hden : hiDen*u<hiNum*v := by
    have le := mul_le_mul_of_nonneg_left (gain_one S hs) (show 0≤(hiDen:ℚ)*u by positivity)
    rw [mul_one] at le
    exact_mod_cast le.trans_lt high
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have hpp : (0:ℚ)<p := by exact_mod_cast hs p hp
  have hgain : gain p ≤ ∏ x∈S,gain x := by
    rw [←Finset.mul_prod_erase S gain hp]
    apply le_mul_of_one_le_right (by unfold gain; positivity)
    exact gain_one _ (fun x h => hs x (Finset.mem_of_mem_erase h))
  have hineq := (mul_le_mul_of_nonneg_left hgain (show 0≤(hiDen:ℚ)*u by positivity)).trans_lt high
  unfold gain at hineq
  field_simp at hineq
  have real : (hiDen:ℚ)*u < p*((hiNum:ℚ)*v-hiDen*u) := by nlinarith only [hineq]
  have ce : ((hiNum*v-hiDen*u:ℕ):ℚ)=(hiNum:ℚ)*v-hiDen*u := by rw [Nat.cast_sub hden.le]; push_cast; rfl
  rw [←ce] at real
  exact_mod_cast real
def factorTableBlocks : ℕ → ℕ
  | 0 => 0x14514ed22950000000000000003f57b9771334f00000000000001ad9dc91c990c73000000000000000006ad24903067000000000000000000001aa10cfb0000027dfb8a7012a17fc5efaaf50000000000000000006317e312f500000007a390f652cfd8c0d89f990000000000025d64ef8689cb4fd500000000157107ae7f381664d093000000000000d0465e6b0e3a15c1000000000000000066ec6dae058b000000000000000000000cf6871b0000000000000000006d9cc465530000000000000000005bb4b12d4d000000000000000000d0447e4d1f
  | 1 => 0x2cf797cf53963000000000000000014d760ac5f6b00000000000000000918d89122d900000000000000000000579f8b05000000000007f3e5c03336299a31000000000000001460449fd508c9000000000000000000d6637077dd00000000000000016e2cbf063569000000000000122a2924812a83470000000000000094f0254add011d00000000000000000000aa9ab0550000000000000000615128d755f70000000000000000061bad6946630000000000085947678c096ed219000000000000000000000da14575000000000000000000000e1e80e9
  | 2 => 0x56d103a3e995b10000000000000000000001a948490000000000001f03751c6c8f10e50000000000000000008bc66f39f5000000000000000000167202b2d1000049ba2dd75a5264f5a60befd500000000000000001171a81e7d3900000000000089b6e3612228868b0000000000000001614fc93fe415000000000000000000c0de44244300000000000000018b29332f8a5d0000000000000045a8d6b7514a330000000000000000000880ff2237000002567ae554fe3da1eb187415000000000000000000001df2785900000002e2ca99e6b6bcf32e1381
  | 3 => 0xbfd16051eecd000000000000000060ed183dcd7f0000000001807e843e5a48462c370000000000000000004831205ecb00000000000000000965bcd6568900000000000000000052a720f5ef0000000000000000000020481bc70000000000ffb48c20dbc59ed48900000000000000000007949f1ef100000000112d25ef709481cfe3f9000000000000002697b284cc11c30000000000000000002f49e9b9e300000000000000000036207627cf000000000000000164d2c9ea0e5f000000000000000000000000a7c100000000000000000d03d60c39d3
  | 4 => 0x1f0dc5ea372daa762b4f23000000000007158e4d022daf0dfd00000000000000138082808c97450000000000000ccea7fe16678977000000000000000000000046d63d000000000000384554969311cb2700000000000000086a1a37ab84cf00000000000000000000021e65110000000000000000000001be75bb00000003e1680fcef4ecdaa1b4df00000000000000001307b4a2d243000000000000000000000003e5170000000000000000000000465645000000000000001cbbf26be7d9cb0000000000000000000030d6df1900000000000000457ae2ce37d851
  | 5 => 0xa44b1000000000000000481df20236aa1000000000000000000038db42f8b000000000000002255559f70f32f000000000000000000cd9748d87900000000552be64df200ecf1522700000000000000000007acbd6727000000004c3c4b792cc9ad77ab370000000000003012f60d0bd187af00000000000000000056fce5c8fd00000000000000000000b6a55a49000000000000000006d2dbce0f6d0000000000000008632b0c1392d50000000000000000000009f4e11100000000000000000001a29baa61000000000000003e3933023a802f
  | 6 => 0x2e527379f40fe56c8700000000000005d327f2f99635fb0000000000000000000049fd694f000000000000000000000f0c09db000000000000031e8ae6a738109b00000000025f9f0df40a16fd9d4100000000000000309f2a84a763c1000000000000000000000000006900000000000000000000000055b90000000000000000003aac41fbdb000000008b26cd02973fc885115700000000000000003d9fd3501de1000000000000000000013ff859e50000000000000000000269f35c530000000000000000001bb94bca33000000000000004bf3505e92f985
  | 7 => 0x11749350000a08da85a6115d42f2bc273a7000000000004fbcb2e83239e7e330000000000000000000020ba93910000000000000000000000714549000000000000000001816a53d3eb000000000000000000000112870b000000000892c62afed38b9998e30000000000000000000089dfabbd0000000000000006e429ab371503000000000000000000011d33b0fd000000000000000000fec7417de30000000000000000000a6bcbbe2d0000000000000102066c3d1914e30000000000000000000000091a190000000000000000000138904bdb
  | 8 => 0x21dd358752fa7c32f036f30000000000000030923d0bdd260f0000000000000000bb374f09a70d00000000000018ee86604729267b00000000068a5923420513f5aaf70000004b80562e2652c95495c3bf0000000000000000819537fd4ba1000000000000008d8a02c47c619d000000000000000001201eb721150000000000dbe1bf697d84f387d700000000000000000866ef931eef00000000000000000004303b86730000000000002682ab25e5920e0f0000000000000a70097e4515eaa900000000000000000005ee751f77000000000000000000000003e517
  | 9 => 0x1d429be7cc50000000000000000000001fa874f00000000000000000000000a8e8500000000000c649ce65b79bff58100000000000001a73390619102170000000000000013efc82e65c8f500000000258d0f8dfe845724921f0000000000000000000a593e44a10000000000000000000005780f73000000000023f8de7411c592ba7b00000000000066c500c220b897af00000000000000552649bda7528300000000000000007630e1838feb0000000000000001208c3a9cd29900000001a31e456a0074cb2a81a1000000000000000000a77e5038c9
  | 10 => 0x306417e37000000000000394193f7aca88fc9000000000000004e8f27682845d900000000000dbbaf2eb72f6270270000000000000000000010d83bdb00000000000000000106cd4310d7000000000000000060bc34d8bc1900000000000000000ec68ec09447000000000005ba8b231e229f3c7500000000000000a9d82ae37ff7f7000000000019cf91a3d3ff004cc100000000000009b541d98db03f3f00000000000000000001a599aa1500000000000000bd0f01af5adc4b00000000000000000097f014bfc100000000000d890e30365dd915b7
  | 11 => 0x40ec1b997e9a649361ab00000000000000018b2daebb696300000000000000000000813ac67d00000000000000000000606496770000000000000000002d429dc875000000000001c0191464f78f35ef0000000000000000001024463c49000000000000000002b5357b814300000001bc98729bee6bd1599c7900000000186dc39aeb6e65ebd29d000000000000000003204bd09d23000000000d3448f8e1aff270e179000000000000000000887344efed000000000000000000c8019be2b7000000000000015a8af632befd43000000000000000000001ba5003f
  | 12 => 0x4c7fd261000000000000000000037a2e88cb00000000000000000aca864b21bf0000000000000000008cc965ee73000000000000000008a9856ce47700000000000000305beb26f1452b00000002d61925bba786f99175fd00000000002a650820fe8ff5ae1500000000000000044ada7f4045d10000000000005b8482d42bf74dfd00000000000000000000001c638f00000000000fd6936fcb740e758f0000000000000000000037be093d0000000000000de4d8a1b5facf130000000000000000002d7c21e2070000000000000000000000018a65
  | 13 => 0xc07938c0987ab9000000000000000000d22892e86b00000000000000000545691e6b3b00000000000707dcad25b081f81700000000000000063e0226a7ca21000000000000000008de7bf73c2d00000000000000000983dd7a644d00000000000000000003bcdb53e3000000000000003ce603fc548afd000000000000028d531170f0caa300000000000fc2ecb83675c9a2d90000000000000029457a306583fd0000000000000001b4e2f576e0dd0000000000000032b4789552417700000000000000000586b4a913b7000000000000a74871b0aef28c65
  | 14 => 0x14eb13538910000000000000144cc9f97d0eff500000000000000000000000136050000001fed1d07b1f73d4a82bc4f0000000005cda3c3a4db7484a6a500000000000009929407dc8617990000000000000b647f430096dae30000000000002588183b2ee6c0290000000000000000000005f16cc90000000000000018afb049c3def50000000000027134aba7b2916f510000000000003cf2314def1c5aeb000000000fe3c09c7028207597530000000000000000025565cef47f0000085124dd2e1e61ed194656ad00000000000f5997803cd80415ab
  | 15 => 0x100000000000000018c18438a4349000000000000000000000043212332aefe4d7af2e14da3ac6b13760f00000000000047d52b6d38caf0dd000000000000000000002938db770000000000000000196437e096d30000000000a07470e8079665c997000000000147c50a58c6cf7795eb000000000000000008400ffe426700000000000000824146819fe03f
  | _ => 0

def factorTable (i : ℕ) := (factorTableBlocks (i/16)).shiftRight (112*(i%16)) % 5192296858534827628530496329220096

def extraTableBlocks : ℕ → ℕ
  | 0 => 0x10101011f0101010301070307050305
  | 1 => 0x1010101010101010101010101010101
  | 2 => 0x29010101010101010101010101010101
  | 3 => 0x1010101010101010101010101010101
  | _ => 0

def extraTable (i : ℕ) := (extraTableBlocks (i/16)).shiftRight (8*(i%16)) % 256

def extraWitness (_ : ℕ) := (0:ℕ)

/-- A rejection requires an actual proper divisor, regardless of the table entry. -/
def rejects (p w : ℕ) : Bool :=
  let g := p.gcd w
  1 < g && g < p

def discarded (p : ℕ) : Bool :=
  p ∈ ([67,83,257,331,661] : List ℕ) || (p+1)%5 == 0 || (p+1)%19 == 0 || (p+1)%257 == 0 ||
  rejects p (factorTable (p%251)) || rejects p (extraTable ((p/251)%64)) ||
  rejects p (extraWitness p)

theorem prime_not_rejected {p : ℕ} (hp : p.Prime) (w : ℕ) : rejects p w = false := by
  have h := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p w)
  rcases h with e|e <;> simp [rejects,e]

def limit (u v m : ℕ) := (2*m+4)*(loNum*v)/(loNum*v-loDen*u)
def lower (u v last : ℕ) := max last (hiDen*u/(hiNum*v-hiDen*u))

def visit (top : ℕ) (test : ℕ → List ℕ → Bool) : List ℕ → ℕ → List ℕ → Bool
  | [], d, keep => test d keep.reverse
  | c::cs,d,keep =>
      visit top test cs d (c::keep) &&
        (if d*c ≤ top then visit top test cs (d*c) keep else true)

theorem visit_covers {top : ℕ} {test : ℕ → List ℕ → Bool} {L rem : List ℕ} {d : ℕ}
    (h : (d,rem)∈splits L) (hL : ∀q∈L,q.Prime) (a : ℕ) (keep : List ℕ)
    (bound : a*d≤top) (ok : visit top test L a keep=true) :
    test (a*d) (keep.reverse ++ rem) = true := by
  induction L generalizing d rem a keep with
  | nil =>
    simp [splits] at h
    simpa [h.1,h.2,visit] using ok
  | cons c cs ih =>
    simp only [visit,Bool.and_eq_true] at ok
    have hcs : ∀q∈cs,q.Prime := fun q hq => hL q (by simp [hq])
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨e,l⟩,he,eq⟩|⟨⟨e,l⟩,he,eq⟩
    · cases eq
      simpa using ih he hcs a (c::keep) bound ok.1
    · cases eq
      have hprod := split_prod he
      have hn : cs.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hcs 0 h0).ne_zero rfl)
      have ep : 0<e := Nat.pos_of_ne_zero (fun hz => hn (by rw [←hprod,hz,zero_mul]))
      have ec : a*c ≤ a*(c*e) := by
        rw [←Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ ep
      have hb := ec.trans bound
      have yes := ok.2
      rw [if_pos hb] at yes
      simpa [Nat.mul_assoc] using ih he hcs (a*c) keep (by simpa [Nat.mul_assoc] using bound) yes

abbrev Stamp := ℕ × ℕ × ℕ × ℕ × List ℕ

def Closes (s : Stamp) : Prop :=
  let (last,u,v,t,B) := s
  ∀ (b : ℕ) (S : Finset ℕ),
    (∀p∈B,p.Prime) → Shape S t →
    (∀ p∈S, last < p ∧ p.Prime ∧ p ∉ ({67,83,257,331,661} : Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) → 47≤last →
    (∏ p∈S,(p+1)) ∣ 2^b*(3^t*B.prod)*(∏ p∈S,p) →
    (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈S,gain p) →
    (hiDen:ℚ)*u*(∏ p∈S,gain p) < (hiNum:ℚ)*v → False

def search (holes : List Stamp) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1,u,v,B,t,last =>
    if holes.contains (last,u,v,t,B) then true else
    if hiNum*v ≤ hiDen*u then true else
    if loNum*v ≤ loDen*u then false else
    let bot := lower u v last
    let top := limit u v (B.length+t)
    if top ≤ bot then true else
    visit (top/2+1) (fun d rest =>
      (costs t).all fun j =>
        (window (3^j*d) bot top).all fun p =>
          discarded p || search holes f (u*(p+1)) (v*p) (p::rest) (t-j) p) B 1 []

theorem search_sound (holes : List Stamp) (proofs : ∀ s∈holes, Closes s) (f : ℕ) {u v b last t : ℕ} {B : List ℕ} {S : Finset ℕ}
    (h : search holes f u v B t last = true) (hB : ∀p∈B,p.Prime) (hs : Shape S t)
    (hP : ∀ p∈S, last < p ∧ p.Prime ∧ p ∉ ({67,83,257,331,661} : Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1)
    (lowerCut : 47≤last)
    (hd : (∏ p∈S,(p+1)) ∣ 2^b*(3^t*B.prod)*(∏ p∈S,p))
    (low : (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈S,gain p))
    (high : (hiDen:ℚ)*u*(∏ p∈S,gain p) < (hiNum:ℚ)*v) : False := by
  classical
  induction f generalizing u v last t B S with
  | zero => simp [search] at h
  | succ f ih =>
    by_cases hole : (last,u,v,t,B) ∈ holes
    · exact proofs _ hole b S hB hs hP lowerCut hd low high
    have noHole : holes.contains (last,u,v,t,B) = false := by simp [hole]
    have allp : ∀ p∈S,0<p := fun p hh => (hP p hh).2.1.pos
    have hh := gain_one S allp
    have hhi : hiDen*u < hiNum*v := by
      have le := mul_le_mul_of_nonneg_left hh (show 0≤(hiDen:ℚ)*u by positivity)
      rw [mul_one] at le
      exact_mod_cast le.trans_lt high
    simp only [search,noHole,Bool.false_eq_true,if_false,if_neg (not_le.mpr hhi)] at h
    by_cases gap : loNum*v ≤ loDen*u
    · simp [gap] at h
    rw [if_neg gap] at h
    have strict := lt_of_not_ge gap
    have ne : S.Nonempty := by
      by_contra! h0
      rw [h0,prod_empty,mul_one] at low
      exact gap (by exact_mod_cast low)
    let p := S.min' ne
    have hp : p∈S := Finset.min'_mem S ne
    have least : ∀r∈S,p≤r := fun r hr => Finset.min'_le _ _ hr
    obtain ⟨larger,prime,off,free⟩ := hP p hp
    have pre : ∀z∈(List.replicate t 3 ++ B),Nat.Prime z := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · have := List.eq_of_mem_replicate h
        rw [this]; decide
      · exact hB z h
    have budget : (∏ r∈S,(r+1)) ∣ 2^b*(List.replicate t 3 ++ B).prod*(∏ r∈S,r) := by simpa using hd
    have cap := upperIndex (n:=p) (by omega) pre (fun r hr => ⟨(hP r hr).2.1,least r hr⟩) budget low strict
    have cut : p≤limit u v (B.length+t) := by
      apply Nat.le_of_succ_le
      simpa [limit, Nat.add_comm t B.length] using cap
    have bot : lower u v last < p := max_lt larger (lowerIndex hp allp high)
    rw [if_neg (by omega : ¬limit u v (B.length+t) ≤ lower u v last)] at h
    obtain ⟨j,hj,d,rest,hit,hr,k,hk,eq,hs',hd'⟩ :=
      extract_min hB hp (by omega) least (fun q hq => (hP q hq).2.1) hs hd
    have hrest := split_prod hit
    have nzB : B.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hB 0 h0).ne_zero rfl)
    have hdpos : 0<d := Nat.pos_of_ne_zero (fun e => nzB (by rw [←hrest,e,zero_mul]))
    have hwin := mem_window eq (Nat.mul_pos (by positivity) hdpos) hk bot cut
    have dcap : d ≤ (limit u v (B.length+t))/2+1 := by
      have h2 : 2 ≤ (2:ℕ)^k := calc
        _ = 2^1 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
      have hj' : 1≤(3:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      have bd : 2*d≤p+1 := by nlinarith only [eq,Nat.mul_le_mul h2 (Nat.le_mul_of_pos_left d hj')]
      omega
    have groups := visit_covers hit hB 1 [] (by simpa using dcap) h
    simp only [one_mul,List.reverse_nil,List.nil_append] at groups
    have stateChild := List.all_eq_true.mp (List.all_eq_true.mp groups j hj) p hwin
    have good : discarded p = false := by
      obtain ⟨h5,h19,h257⟩ := free
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
      simp only [Nat.dvd_iff_mod_eq_zero] at h5 h19 h257
      simp [discarded,prime_not_rejected prime,h5,h19,h257,List.mem_cons] <;> tauto
    rw [good,Bool.false_or] at stateChild
    have hpR : (0:ℚ)<p := by exact_mod_cast prime.pos
    have same : (p:ℚ)*(∏ x∈S,gain x)=((p:ℚ)+1)*(∏ x∈S.erase p,gain x) := by
      rw [← Finset.mul_prod_erase S gain hp]
      change _ * ((((p:ℚ)+1)/p)*_) = _
      field_simp
    apply ih stateChild (by simpa using And.intro prime hr) hs' _ (by omega) hd'
    · push_cast
      calc
        _ = ((loNum:ℚ)*v)*p := by ring
        _ ≤ ((loDen:ℚ)*u*(∏ r∈S,gain r))*p := mul_le_mul_of_nonneg_right low hpR.le
        _ = (loDen:ℚ)*u*((p:ℚ)*(∏ r∈S,gain r)) := by ring
        _ = _ := by rw [same]; ring
    · push_cast
      calc
        _ = (hiDen:ℚ)*u*((p:ℚ)*(∏ r∈S,gain r)) := by rw [same]; ring
        _ = ((hiDen:ℚ)*u*(∏ r∈S,gain r))*p := by ring
        _ < ((hiNum:ℚ)*v)*p := mul_lt_mul_of_pos_right high hpR
        _ = _ := by ring
    · intro r hR
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hR
      exact ⟨lt_of_le_of_ne (least r mem) diff.symm, (hP r mem).2⟩

def run (holes : List Stamp) (fuel : ℕ) (s : Stamp) : Bool :=
  let (last,u,v,t,B) := s
  search holes fuel u v B t last

theorem certify {s : Stamp} (holes : List Stamp) (fuel : ℕ)
    (sub : ∀ x∈holes, Closes x) (ok : run holes fuel s = true) : Closes s := by
  rcases s with ⟨last,u,v,t,B⟩
  exact fun b S hB sh pr lb hd low high =>
    search_sound holes sub fuel (u:=u) (v:=v) (b:=b) (last:=last) (t:=t) (B:=B) (S:=S) ok hB sh pr lb hd low high
theorem ratio_bounds {h d f x z : ℚ} (hh : 0<h) (hx : 0≤x) (le : x≤z)
    (e : d*f=h*(z/(z+1))) : h*x ≤ d*(x+1)*f ∧ d*f<h := by
  have xp : 0<x+1 := by linarith
  have zp : 0<z+1 := by linarith
  have rat : x/(x+1) ≤ z/(z+1) := (div_le_div_iff₀ xp zp).mpr (by nlinarith only [le])
  constructor
  · calc
      _ = (h*(x/(x+1)))*(x+1) := by field_simp
      _ ≤ (h*(z/(z+1)))*(x+1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rat hh.le) xp.le
      _ = _ := by rw [←e]; ring
  · rw [e]
    exact mul_lt_of_lt_one_right hh ((div_lt_one zp).mpr (by linarith))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem root_math
    (a : ℕ) (R : Finset ℕ) (ha : 262 ≤ a)
    (pr : ∀ p∈R, 47<p ∧ p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^27*(47+1)*(∏ p∈R,(p+1)) = 2^(a+1)*(3^5*257*37*31*47)*(∏ p∈R,p))
    (free : ∀ p∈R,¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1)
    (total : (∑ p∈R,(p+1).factorization 3)+(47+1 : ℕ).factorization 3=5) :
    ∀ r∈R, ∀ s∈R, 9∣r+1 → 9∣s+1 → r≠s → ¬ Closes (47,1,1,4,[31,37,47]) := by
  classical
  intro r hr s hS dr ds diff
  have rl : 2≤nonOdd3 r := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp dr
  have sl : 2≤nonOdd3 s := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero s)).mp ds
  have hs' : s ∈ R.erase r := Finset.mem_erase.mpr ⟨diff.symm,hS⟩
  have sum4 : (∑ p∈R,nonOdd3 p)=4 := by
    rw [show (47+1 : ℕ).factorization 3=1 by decide +kernel] at total
    unfold nonOdd3; omega
  have f1 := Finset.add_sum_erase R nonOdd3 hr
  have f2 := Finset.add_sum_erase (R.erase r) nonOdd3 hs'
  have sh : Shape R 4 := by
    refine ⟨Or.inr (Or.inr rfl),sum4,?_⟩
    intro z hz
    by_cases eqr : z=r
    · subst z; right; omega
    by_cases eqs : z=s
    · subst z; right; omega
    have hm : z∈(R.erase r).erase s := Finset.mem_erase.mpr ⟨eqs,Finset.mem_erase.mpr ⟨eqr,hz⟩⟩
    have bound := Finset.single_le_sum (s:=(R.erase r).erase s) (f:=nonOdd3) (fun i _ => Nat.zero_le _) hm
    left; omega
  have div0 : (∏ p∈R,(p+1)) ∣ 257*(2^(a+1)*(3^4*([31,37,47] : List ℕ).prod)*(∏ p∈R,p)) := by
    use (2^a+1)*2^27*16
    simp only [List.prod_cons,List.prod_nil,mul_one]
    nlinarith only [balance]
  have co : (∏ p∈R,(p+1)).Coprime 257 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((show Nat.Prime 257 by decide).coprime_iff_not_dvd.mpr (free p hp).2.2).symm
  have exactD := co.dvd_of_dvd_mul_left div0
  have rp : 0 < ∏ p∈R,p := Finset.prod_pos (fun p h => (pr p h).2.1.pos)
  have rr : (0:ℚ) < ((∏ p∈R,p:ℕ):ℚ) := by exact_mod_cast rp
  let z : ℚ := ((2^a:ℕ):ℚ)
  have zpos : 0<z := by dsimp [z]; positivity
  have e : (z+1)*(hiDen:ℚ)*((∏ p∈R,(p+1):ℕ):ℚ)=z*(hiNum:ℚ)*((∏ p∈R,p:ℕ):ℚ) := by
    rw [pow_succ (2:ℕ) a,mul_comm (2^a) 2] at balance
    dsimp [z,hiNum,hiDen]
    exact_mod_cast (by nlinarith only [balance] :
      (2^a+1)*(2^27*48)*(∏ p∈R,(p+1)) = 2^a*(2*3^5*257*37*31*47)*(∏ p∈R,p))
  have e' : (hiDen:ℚ)*(∏ p∈R,gain p) = (hiNum:ℚ)*(z/(z+1)) := by
    have gainEq : (∏ p∈R,gain p) = ((∏ p∈R,(p+1):ℕ):ℚ)/((∏ p∈R,p:ℕ):ℚ) := by
      unfold gain
      rw [Finset.prod_div_distrib]
      push_cast
      rfl
    rw [gainEq]
    field_simp
    nlinarith only [e]
  have enough : (2:ℚ)^262 ≤ z := by
    dsimp [z]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) ha
  have limits := ratio_bounds (show (0:ℚ)<hiNum by norm_num [hiNum]) (show (0:ℚ)≤2^262 by positivity) enough e'
  have cn : (loNum:ℚ) = (hiNum:ℚ)*(2:ℚ)^262 := by unfold loNum hiNum; push_cast; rfl
  have cd : (loDen:ℚ) = (hiDen:ℚ)*((2:ℚ)^262+1) := by unfold loDen hiDen; push_cast; rfl
  have low : (loNum:ℚ)*1 ≤ (loDen:ℚ)*1*(∏ p∈R,gain p) := by rw [cn,cd,mul_one,mul_one]; exact limits.1
  have high : (hiDen:ℚ)*1*(∏ p∈R,gain p) < (hiNum:ℚ)*1 := by simpa only [mul_one] using limits.2
  have initPrime : ∀ p ∈ ([31,37,47] : List ℕ), p.Prime := by decide +kernel
  intro closed
  apply closed (a+1) R initPrime sh _ (by decide) exactD low high
  intro p hp
  obtain ⟨bound,prime,_,off⟩ := pr p hp
  refine ⟨bound,prime,?_,free p hp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off ⊢
  tauto

/- Each chunk proves its intermediate assumptions before they are used above it. -/

def node0 : Stamp := (0x4f864f, 0x68858316493d981c990ce30050000000000000000, 0x64018dfb185ac73f321912db275309cccaf1a9ecd, 0, [0x4f864f, 0xffffd, 0x4969, 0x3ffd, 751, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check0 : run [] 40 node0 = true := by decide +kernel
theorem done0 : Closes node0 := by
  apply certify (s:=node0) [] 40 _ check0
  simp

def node1 : Stamp := (0x11fbff, 0x17a32e2b30ae3d6754200000000000000000, 0x169dc37d3cd2bf4ddc1da7da61ae2166e361, 0, [0x11fbff, 0x7ffff, 0x4969, 0x3ffd, 751, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check1 : run [] 40 node1 = true := by decide +kernel
theorem done1 : Closes node1 := by
  apply certify (s:=node1) [] 40 _ check1
  simp

def node2 : Stamp := (0x7ffff, 0x15078009f498586f800000000000000, 0x141eeea612e5335d5b420c81744a09f, 0, [0x7ffff, 0x4969, 0x3ffd, 1151, 751, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check2 : run [node1, node0] 40 node2 = true := by decide +kernel
theorem done2 : Closes node2 := by
  apply certify (s:=node2) [node1, node0] 40 _ check2
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done1
  · exact done0

def node3 : Stamp := (0x24b47, 0x16fe519fc7496469a500000000000000000, 0x16001f74077ba51d66a4947e42d3bb0a7b3, 0, [0x24b47, 0x1ffff, 0x79ff, 8191, 1151, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check3 : run [] 40 node3 = true := by decide +kernel
theorem done3 : Closes node3 := by
  apply certify (s:=node3) [] 40 _ check3
  simp

def node4 : Stamp := (0x3ffd, 0x92a94994d7e18000000000, 0x8c554e56cd143e069aef39, 0, [0x3ffd, 9397, 1151, 751, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check4 : run [node2] 40 node4 = true := by decide +kernel
theorem done4 : Closes node4 := by
  apply certify (s:=node4) [node2] 40 _ check4
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done2

def node5 : Stamp := (9397, 0x24ab77c0f4000000000, 0x2316f8a95b355601aed, 0, [9397, 8191, 1151, 751, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check5 : run [node4, node3] 40 node5 = true := by decide +kernel
theorem done5 : Closes node5 := by
  apply certify (s:=node5) [node4, node3] 40 _ check5
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done4
  · exact done3

def node6 : Stamp := (0x7ffff, 0x12dd8d2845f577309331278f8b400000000000000000000000, 0x120cea0d5e3bdd43f3d9a88ac0832f782df45a333ac6df0295, 0, [0x7ffff, 0x7ffbd, 0x532d5, 0x1ffff, 0x79ff, 6007, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check6 : run [] 40 node6 = true := by decide +kernel
theorem done6 : Closes node6 := by
  apply certify (s:=node6) [] 40 _ check6
  simp

def node7 : Stamp := (0x7ffff, 0x25bc51a22d64e4e186a6e600000000000000000000000, 0x241b027cf14e1f762f311c50ce2b1d9973cdde429afb9, 0, [0x7ffff, 0x532d5, 0x3ffdf, 0x1ffff, 0x79ff, 6007, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check7 : run [] 40 node7 = true := by decide +kernel
theorem done7 : Closes node7 := by
  apply certify (s:=node7) [] 40 _ check7
  simp

def node8 : Stamp := (0x532d5, 0x12debfc714eb19c991a00000000000000000, 0x120e187472d7c8522eda4ff8048192121c99, 0, [0x532d5, 0x1ffff, 0x79ff, 8191, 6007, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check8 : run [] 40 node8 = true := by decide +kernel
theorem done8 : Closes node8 := by
  apply certify (s:=node8) [] 40 _ check8
  simp

def node9 : Stamp := (0x6c865, 0x25e2283973ec4f71e1000000000000000000, 0x243f4abd425aabf648ba19dc7c599db52125, 0, [0x6c865, 0x3ffdf, 0x1ffff, 0x79ff, 1151, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check9 : run [] 40 node9 = true := by decide +kernel
theorem done9 : Closes node9 := by
  apply certify (s:=node9) [] 40 _ check9
  simp

def node10 : Stamp := (0x2996b, 0x3a13e8dd17d7e700000000000000000, 0x3791c3c0bb804a90eaa5df909ae7cb5, 0, [0x2996b, 0x1ffff, 0x79ff, 8191, 6007, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check10 : run [node8, node7, node6] 40 node10 = true := by decide +kernel
theorem done10 : Closes node10 := by
  apply certify (s:=node10) [node8, node7, node6] 40 _ check10
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done8
  · exact done7
  · exact done6

def node11 : Stamp := (0x3ffdf, 0x595d0983c0ecd800000000000000000, 0x558105e337e486d14e4fe28bb5289c1, 0, [0x3ffdf, 0x1ffff, 0x79ff, 6007, 1151, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check11 : run [node9] 40 node11 = true := by decide +kernel
theorem done11 : Closes node11 := by
  apply certify (s:=node11) [node9] 40 _ check11
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done9

def node12 : Stamp := (0x3fffdf, 0x37160b321aba01ce2e44c2a7000000000000000000000000000, 0x34b4d092f008d2b1120812821550ce6c36737dd619a38e856f7, 0, [0x3fffdf, 0x11fbff, 0xfff7f, 0x7ffff, 0x118c9, 0x79ff, 6007, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check12 : run [] 40 node12 = true := by decide +kernel
theorem done12 : Closes node12 := by
  apply certify (s:=node12) [] 40 _ check12
  simp

def node13 : Stamp := (0xffffd, 0xc4087322287e27068e376400000000000000000000000, 0xbb906a0b547696798a27ea712aa479a09ea42d36d97bb, 0, [0xffffd, 0xfff7f, 0x1ffff, 0x118c9, 0x79ff, 6007, 1151, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check13 : run [] 40 node13 = true := by decide +kernel
theorem done13 : Closes node13 := by
  apply certify (s:=node13) [] 40 _ check13
  simp

def node14 : Stamp := (0xfff7f, 0xc4088ba339f28e44e00000000000000000000000, 0xbb908d366ef0cb46b0452b7e22cc2026e4ab7817, 0, [0xfff7f, 0x7ffff, 0x1ffff, 0x118c9, 0x79ff, 6007, 1151, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check14 : run [node13, node12] 40 node14 = true := by decide +kernel
theorem done14 : Closes node14 := by
  apply certify (s:=node14) [node13, node12] 40 _ check14
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done13
  · exact done12

def node15 : Stamp := (0x7ffff, 0xc40eac189ab764000000000000000000000, 0xbb9675a383671eb617e14c0697c147ad369, 0, [0x7ffff, 0x1ffff, 0x118c9, 0x79ff, 8191, 6007, 1151, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check15 : run [node14] 40 node15 = true := by decide +kernel
theorem done15 : Closes node15 := by
  apply certify (s:=node15) [node14] 40 _ check15
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done14

def node16 : Stamp := (0x1ffff, 0x1881d5831356ec80000000000000000, 0x1772d1a2caa13d2aeaa186d503d2c97, 0, [0x1ffff, 0x118c9, 0x79ff, 8191, 6007, 1151, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check16 : run [node15] 40 node16 = true := by decide +kernel
theorem done16 : Closes node16 := by
  apply certify (s:=node16) [node15] 40 _ check16
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done15

def node17 : Stamp := (0x2996b, 0x1fd9cd33c8447a82230000000000000, 0x1e7997038b358a3f4b567a0c9601de3, 0, [0x2996b, 0x118c9, 0x79ff, 8191, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check17 : run [] 40 node17 = true := by decide +kernel
theorem done17 : Closes node17 := by
  apply certify (s:=node17) [] 40 _ check17
  simp

def node18 : Stamp := (0x118c9, 0xc40eac189ab764000000000000, 0xbb96eae1ca7ace94bc5694d369, 0, [0x118c9, 0x79ff, 8191, 6007, 1151, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check18 : run [node16, node17] 40 node18 = true := by decide +kernel
theorem done18 : Closes node18 := by
  apply certify (s:=node18) [node16, node17] 40 _ check18
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done16
  · exact done17

def node19 : Stamp := (0x1ffff, 0x1657f5209940000000000000000, 0x1560f1d8993411a1e50b9a42a5f, 0, [0x1ffff, 0x79ff, 8191, 6007, 1151, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check19 : run [node10, node11] 40 node19 = true := by decide +kernel
theorem done19 : Closes node19 := by
  apply certify (s:=node19) [node10, node11] 40 _ check19
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done10
  · exact done11

def node20 : Stamp := (0x3ffdf, 0x2cae84c1e0766c0000000000000, 0x2ac09851e81b377642e312b763f, 0, [0x3ffdf, 0x79ff, 6007, 1151, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check20 : run [] 40 node20 = true := by decide +kernel
theorem done20 : Closes node20 := by
  apply certify (s:=node20) [] 40 _ check20
  simp

def node21 : Stamp := (0x8d7ff, 0x886c642d8a02ac39b80000000000000000000000, 0x8287d17c76e9b0ada67cdb2ea10c43f9bc15da2b, 0, [0x8d7ff, 0x7ffff, 0x1ffff, 0x125ad, 8191, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check21 : run [] 40 node21 = true := by decide +kernel
theorem done21 : Closes node21 := by
  apply certify (s:=node21) [] 40 _ check21
  simp

def node22 : Stamp := (0x2eedfff, 0xb2d053b4c8d157fa71671b51f807c8a37e64945fa809fd7638ed3c253735d80000000000000000000000000000000000000, 0xab16b7e899f9da3eb0ecc7c7e04aea20ebf6cae8653fd7ccf35c86ba5d4cec9c4ad852e318043a34d05d43c072c66c46309, 0, [0x2eedfff, 0x92d679, 0x46bff7, 0x3fffdf, 0x1ffefd, 0x11fbff, 0xffffd, 0x79fff])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check22 : run [] 40 node22 = true := by decide +kernel
theorem done22 : Closes node22 := by
  apply certify (s:=node22) [] 40 _ check22
  simp

def node23 : Stamp := (0x46bff7, 0x1729a08ab934fc2adbc2c1325ab406cd860d8f2acae40d3f0000000000000000000000000000000000, 0x162975ba9da121e62d626a4215a4148fb91e13809a22894ebd468f8ababa48a6e7553ae0f46eb2099b, 0, [0x46bff7, 0x3fffdf, 0x24b59f, 0x1ffefd, 0x11fbff, 0xffffd, 0x79fff, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check23 : run [node22] 40 node23 = true := by decide +kernel
theorem done23 : Closes node23 := by
  apply certify (s:=node23) [node22] 40 _ check23
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done22

def node24 : Stamp := (0x11fbff, 0x49118a0a6a0f936ddc029bb71a8594000000000000000000000000000000, 0x45e975fa7d1f413dfa8b965781d838ecd0a7b3ff98772f6bb51e7e8b3301, 0, [0x11fbff, 0xffffd, 0xfff7f, 0x8d7ff, 0x79fff, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check24 : run [node23] 40 node24 = true := by decide +kernel
theorem done24 : Closes node24 := by
  apply certify (s:=node24) [node23] 40 _ check24
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done23

def node25 : Stamp := (0x11fbff, 0x4911932c9c7526fc80e22bd36000000000000000000000000000000, 0x45e9831645b36e4f9f3a84327aa1afeb21a3ca4e4e65de1ecec4455, 0, [0x11fbff, 0xfff7f, 0x8d7ff, 0x7ffff, 0x79fff, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check25 : run [] 40 node25 = true := by decide +kernel
theorem done25 : Closes node25 := by
  apply certify (s:=node25) [] 40 _ check25
  simp

def node26 : Stamp := (0xfff7f, 0x41019fa075d7a7e95113f28000000000000000000000000000, 0x3e32bc23fb122cee36bf31427048cf3bfddb8f2a81c0db0fab, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 0x79fff, 0x1ffff, 0x125ad, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check26 : run [node25, node24] 40 node26 = true := by decide +kernel
theorem done26 : Closes node26 := by
  apply certify (s:=node26) [node25, node24] 40 _ check26
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done25
  · exact done24

def node27 : Stamp := (0xffffd, 0x759bc195b93db0b9301abea020000000000000000000000000, 0x70872d401337f70e1e53f6c14a1f8a10d86f04b1cdb5d20701, 0, [0xffffd, 0xfff7f, 0x79fff, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check27 : run [] 40 node27 = true := by decide +kernel
theorem done27 : Closes node27 := by
  apply certify (s:=node27) [] 40 _ check27
  simp

def node28 : Stamp := (0x8d7ff, 0x4103a7bdb3c5461381b00000000000000000000000000, 0x3e34b1acd39396c4264ca60c6b0cee543f62ce37205d5, 0, [0x8d7ff, 0x7ffff, 0x79fff, 0x1ffff, 0x125ad, 8191, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check28 : run [node26] 40 node28 = true := by decide +kernel
theorem done28 : Closes node28 := by
  apply certify (s:=node28) [node26] 40 _ check28
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done26

def node29 : Stamp := (0x24b59f, 0x53d273d8346d80435e0ca9fbcc17cea90400000000000000000000000000, 0x50336ce04e1d6f6ceab29f0b203fa585e742c968becc63a84b5ae98a5fd5, 0, [0x24b59f, 0xffffd, 0xfff7f, 0x8d7ff, 0x4490b, 0x1ffff, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check29 : run [] 40 node29 = true := by decide +kernel
theorem done29 : Closes node29 := by
  apply certify (s:=node29) [] 40 _ check29
  simp

def node30 : Stamp := (0x1ffefd, 0x490f460ee9dd798bf68e5cb3dea7ca0000000000000000000000000, 0x45e749fa50e22cd69e0d8d82bc516e97d30c10bb7aaf42786ab870b, 0, [0x1ffefd, 0x8d7ff, 0x7ffff, 0x4490b, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check30 : run [] 40 node30 = true := by decide +kernel
theorem done30 : Closes node30 := by
  apply certify (s:=node30) [] 40 _ check30
  simp

def node31 : Stamp := (0xfff7f, 0x2488c9964e3a937e407115e9b0000000000000000000000000, 0x22f4bfea19bfd6d401cab542093731e2a5487220190b6bf0a7, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 0x4490b, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check31 : run [node30, node29] 40 node31 = true := by decide +kernel
theorem done31 : Closes node31 := by
  apply certify (s:=node31) [node30, node29] 40 _ check31
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done30
  · exact done29

def node32 : Stamp := (0xfff7f, 0x4218f1af23b1702841ee1020000000000000000000000, 0x3f3dfdf34a65654646c7312d3415bf1fab618f88f2759, 0, [0xfff7f, 0x7ffff, 0x4490b, 0x1ffff, 0x125ad, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check32 : run [] 40 node32 = true := by decide +kernel
theorem done32 : Closes node32 := by
  apply certify (s:=node32) [] 40 _ check32
  simp

def node33 : Stamp := (0x3fffdf, 0x15fc6a1337e23e9ade5c88a308734e5500000000000000000000000000000, 0x1509439d0d3027151b1156d2a185a1beff00c8851d421f0da82983af2830b, 0, [0x3fffdf, 0x24b59f, 0x11fbff, 0x8d7ff, 0x7ffff, 0x3ffdf, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check33 : run [] 40 node33 = true := by decide +kernel
theorem done33 : Closes node33 := by
  apply certify (s:=node33) [] 40 _ check33
  simp

def node34 : Stamp := (0x3fffdedf, 0x1beb076bc20984684b545ef9c088a077f27fe551efbb12b067ef0139fda68c78a20000000000000000000000000000000000000000, 0x1ab6441e7809e45c1502d88b48834237df2f73b1c404fcbc5802d40c2b80b6f2bfbd770896d8293946a8473a2306b58e3f2889a685, 0, [0x3fffdedf, 0x1e7fffbd, 0x2eedfff, 0x24b59f, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check34 : run [] 40 node34 = true := by decide +kernel
theorem done34 : Closes node34 := by
  apply certify (s:=node34) [] 40 _ check34
  simp

def node35 : Stamp := (0xf3fffdf, 0x3a952a30fd3cab219466ad274c61a790d583ca2bb8f84b2a4ef4800000000000000000000000000000000000000, 0x380d43840cfb40594e14a412ca1cad20715c52c1be931f7bc41579050963c2874f19c5368e71d4f1966d29c87b7, 0, [0xf3fffdf, 0x2eedfff, 0x1fffef7, 0x24b59f, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check35 : run [node34] 40 node35 = true := by decide +kernel
theorem done35 : Closes node35 := by
  apply certify (s:=node35) [node34] 40 _ check35
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done34

def node36 : Stamp := (0x79ffff, 0xc051026052fc0052b851e45754e09a7ab6acd7c00000000000000000000000000000000, 0xb80211e74bd74516d7000abad473e7516de655d24b4f605b9f215c01c82ae77929a8fc3, 0, [0x79ffff, 0x496b3d, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check36 : run [] 40 node36 = true := by decide +kernel
theorem done36 : Closes node36 := by
  apply certify (s:=node36) [] 40 _ check36
  simp

def node37 : Stamp := (0x496b3d, 0x1938c9c117792e34d0d42ebbb7327096637f960000000000000000000000000000, 0x1821d8941e9b590ca9844e5670706eff02bb93abce3c149f64c6bb0e73ea77703d, 0, [0x496b3d, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check37 : run [node36] 40 node37 = true := by decide +kernel
theorem done37 : Closes node37 := by
  apply certify (s:=node37) [node36] 40 _ check37
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done36

def node38 : Stamp := (0x3fffdf, 0x15fc6753aa9fd79e96892cd7775eed469635600000000000000000000000000000, 0x15093fab5082b49c13bd61bf613e2375f0acf8b4f7a929914256f4275f7fd876df, 0, [0x3fffdf, 0x24b59f, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check38 : run [node35] 40 node38 = true := by decide +kernel
theorem done38 : Closes node38 := by
  apply certify (s:=node38) [node35] 40 _ check38
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done35

def node39 : Stamp := (0x24b59f, 0x57f1c9478f23260bed2aa9f332754e550000000000000000000000000000, 0x54252a106bbb49fce11beb0fea2cc296d709a9b4da25e6c094571d1a6901, 0, [0x24b59f, 0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check39 : run [node37, node38] 40 node39 = true := by decide +kernel
theorem done39 : Closes node39 := by
  apply certify (s:=node39) [node37, node38] 40 _ check39
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done37
  · exact done38

def node40 : Stamp := (0x11fbff, 0x2654bdec486ce46bfde8301ce824800000000000000000000000000, 0x24acd2e79c579285d16e9f4bceed92f89821057f56aab1220181d5f, 0, [0x11fbff, 0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check40 : run [node39] 40 node40 = true := by decide +kernel
theorem done40 : Closes node40 := by
  apply certify (s:=node40) [node39] 40 _ check40
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done39

def node41 : Stamp := (0xffffd, 0x221a03ef591f43c462ab6d4e6e000000000000000000000000, 0x20a0e108d25267599aed4aef714efe0b97ea6c163b89bf5ea1, 0, [0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check41 : run [node40] 40 node41 = true := by decide +kernel
theorem done41 : Closes node41 := by
  apply certify (s:=node41) [node40] 40 _ check41
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done40

def node42 : Stamp := (0x11fbff, 0x2654c2b6e0c3c08475f8bedc00000000000000000000000000, 0x24acd9c8052d137e45164c3ffd3992736396a82b9632dd4b8b, 0, [0x11fbff, 0x8d7ff, 0x7ffff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check42 : run [node33] 40 node42 = true := by decide +kernel
theorem done42 : Closes node42 := by
  apply certify (s:=node42) [node33] 40 _ check42
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done33

def node43 : Stamp := (0xffffd, 0x3db23b95e34621f40872c054000000000000000000000, 0x3b07f2d60f6065e09313974c49c03eb266d2e6b20c95f, 0, [0xffffd, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check43 : run [] 40 node43 = true := by decide +kernel
theorem done43 : Closes node43 := by
  apply certify (s:=node43) [] 40 _ check43
  simp

def node44 : Stamp := (0x3fffdf, 0x41017f1fa6076cfd7d1f49f606c0000000000000000000000000000, 0x3e329067f6c2cffaa0c41aacf2742251b9aa546d6a6567868f6cf15, 0, [0x3fffdf, 0x8d7ff, 0x7ffff, 0x79fff, 0x3ffdf, 0x125ad, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check44 : run [] 40 node44 = true := by decide +kernel
theorem done44 : Closes node44 := by
  apply certify (s:=node44) [] 40 _ check44
  simp

def node45 : Stamp := (0x92d679, 0x4191786da68b14626602b7719cb8a58ec10468d891627ca31d8f4000000000000000000000000000000, 0x3ebc503b6e051e2b32585c8973cdfed3aa39b4cccf486d1aab8317c23b6a526cce4a90fbf799152669f, 0, [0x92d679, 0x67c231, 0x3fffdf, 0x11fbff, 0x7ffff, 0x79fff, 0x3ffdf])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check45 : run [] 40 node45 = true := by decide +kernel
theorem done45 : Closes node45 := by
  apply certify (s:=node45) [] 40 _ check45
  simp

def node46 : Stamp := (0x33e119, 0xf5dc0644478f36877f4c54fdf6e013240000000000000000000000000000, 0xeb3cf6fe1f457b039bcb1371ab4d7261eaee493b2c6c1eb4073fe1a5774d, 0, [0x33e119, 0x24b59f, 0x11fbff, 0x7ffff, 0x79fff, 0x3ffdf, 0x1ffff])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check46 : run [node45] 40 node46 = true := by decide +kernel
theorem done46 : Closes node46 := by
  apply certify (s:=node46) [node45] 40 _ check46
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done45

def node47 : Stamp := (0x33e119, 0x6b28a8e1a5eb37c66d58133d57f5463cc000000000000000000000000000, 0x6687885980a94c2d85a9c2776c845693f18eb8161c18a73bf7a76286e547, 0, [0x33e119, 0x11fbff, 0xffffd, 0x79fff, 0x3ffdf, 0x1ffff, 0x125ad])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check47 : run [] 40 node47 = true := by decide +kernel
theorem done47 : Closes node47 := by
  apply certify (s:=node47) [] 40 _ check47
  simp

def node48 : Stamp := (0x67c231, 0x65b31c3811525463127fe1dc7165b7e122ed9cb1f3ae7ab810000000000000000000000000000, 0x614e5aea12a855d74cf583438846af990436eb24e197ca5fe09caa139d6b35a4bc900b3d22b85, 0, [0x67c231, 0x496b3d, 0x3fffdf, 0xffffd, 0x79fff, 0x3ffdf, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check48 : run [] 40 node48 = true := by decide +kernel
theorem done48 : Closes node48 := by
  apply certify (s:=node48) [] 40 _ check48
  simp

def node49 : Stamp := (0x3fffdf, 0x10dd4f6b99f9164b6f873db4c0f6b292a6000000000000000000000000000, 0x1022cc7b5f85322e4e44a1833baeed5e42b9ee3e84ec8ce4baa3a55e53d21, 0, [0x3fffdf, 0x24b59f, 0xffffd, 0x79fff, 0x3ffdf, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check49 : run [] 40 node49 = true := by decide +kernel
theorem done49 : Closes node49 := by
  apply certify (s:=node49) [] 40 _ check49
  simp

def node50 : Stamp := (0x24b59f, 0x43755f691798e4fa309a0f200b6ad00000000000000000000000000, 0x408b533554fc488b4e7a5a840567c8428e2a0a47c0ff331680e62ff, 0, [0x24b59f, 0xffffd, 0x79fff, 0x3ffdf, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check50 : run [node49, node48] 40 node50 = true := by decide +kernel
theorem done50 : Closes node50 := by
  apply certify (s:=node50) [node49, node48] 40 _ check50
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done49
  · exact done48

def node51 : Stamp := (0x8d7ff, 0x104067e81d75e9fa5444fca000000000000000000000000000, 0xf8cac1e86707150a29e9a8504499eca644af0d1fec5a13f8b, 0, [0x8d7ff, 0x7ffff, 0x79fff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check51 : run [node44] 40 node51 = true := by decide +kernel
theorem done51 : Closes node51 := by
  apply certify (s:=node51) [node44] 40 _ check51
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done44

def node52 : Stamp := (0xffffd, 0x1d66f0656e4f6c2e4c06afa808000000000000000000000000, 0x1c21c60984268f96ffb94ce921b0d94501155b83ab945396a1, 0, [0xffffd, 0x79fff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check52 : run [node50, node47] 40 node52 = true := by decide +kernel
theorem done52 : Closes node52 := by
  apply certify (s:=node52) [node50, node47] 40 _ check52
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done50
  · exact done47

def node53 : Stamp := (0x3cfff7f, 0x809398321ccec9decc47b224ba9ffc9d98000000000000000000000000000, 0x7b0596fbd6a2c07af08546ceec5d7a47560221285cc2c20e2dac8439fe841, 0, [0x3cfff7f, 0x24b59f, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check53 : run [] 40 node53 = true := by decide +kernel
theorem done53 : Closes node53 := by
  apply certify (s:=node53) [] 40 _ check53
  simp

def node54 : Stamp := (0x92d67f, 0x21b98ccac71c18ec724f597bf2f6739d98000000000000000000000000000, 0x204491657e027e5bce83285541aa50edb5d9c1a5fdf1ce9168985637e0f01, 0, [0x92d67f, 0x3fffdf, 0x7ffff, 0x7ffbd, 0x79fff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check54 : run [] 40 node54 = true := by decide +kernel
theorem done54 : Closes node54 := by
  apply certify (s:=node54) [] 40 _ check54
  simp

def node55 : Stamp := (0x24b59f, 0x21b99da795efe3e464418b9cb8c4d00000000000000000000000000, 0x2044a1601c50d5b45f87a68b16e521c9a6d4211b9ba84e8e293f83f, 0, [0x24b59f, 0x7ffff, 0x7ffbd, 0x79fff, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check55 : run [node53] 40 node55 = true := by decide +kernel
theorem done55 : Closes node55 := by
  apply certify (s:=node55) [node53] 40 _ check55
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done53

def node56 : Stamp := (0x4f864f, 0x490f385b9e451c35ff3f04897670280000000000000000000000000, 0x45e7376057b5dc06c2e04ff98f425233fd7c73f20b13b5c14603aef, 0, [0x4f864f, 0x7ffff, 0x7ffbd, 0x79fff, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check56 : run [] 40 node56 = true := by decide +kernel
theorem done56 : Closes node56 := by
  apply certify (s:=node56) [] 40 _ check56
  simp

def node57 : Stamp := (0x3fffdf, 0x3acbe59bdcf488d2120cab9a96adf00000000000000000000000000, 0x3841a267c05f0ed6595ee1a250bc25de2febc93ec2029e0a8435a7f, 0, [0x3fffdf, 0x7ffff, 0x7ffbd, 0x79fff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check57 : run [node54] 40 node57 = true := by decide +kernel
theorem done57 : Closes node57 := by
  apply certify (s:=node57) [node54] 40 _ check57
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done54

def node58 : Stamp := (0x8d7ff, 0x103fe1d4c43af6ed89f3c566dbd80000000000000000000000, 0xf8c2bd5ea6b88b05eb1546ae0bcf6f9714b1707c0c7e3a161, 0, [0x8d7ff, 0x7ffbd, 0x79fff, 0x1ffff, 0x125ad, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check58 : run [] 40 node58 = true := by decide +kernel
theorem done58 : Closes node58 := by
  apply certify (s:=node58) [] 40 _ check58
  simp

def node59 : Stamp := (0x11fbff, 0x210b6830ace644d83250f819fd7c0000000000000000000000, 0x1f9df5a5317e53d387065e5d1452633225bc8302cf7e68fd61, 0, [0x11fbff, 0x7ffbd, 0x79fff, 0x1ffff, 0x125ad, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check59 : run [] 40 node59 = true := by decide +kernel
theorem done59 : Closes node59 := by
  apply certify (s:=node59) [] 40 _ check59
  simp

def node60 : Stamp := (0x7ffff, 0xeb300c0779d5e033384c4a908000000000000000000000000, 0xe106fda69c4623ed900204ca4d68e762d6fe1bd60e64d7961, 0, [0x7ffff, 0x7ffbd, 0x79fff, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check60 : run [node55, node56, node57] 40 node60 = true := by decide +kernel
theorem done60 : Closes node60 := by
  apply certify (s:=node60) [node55, node56, node57] 40 _ check60
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done55
  · exact done56
  · exact done57

def node61 : Stamp := (0x7ffff, 0x1d66f4124cd1b5c882bfc000000000000000000000000, 0x1c21cb4fda45888409520ea88470721a167a3fba97875, 0, [0x7ffff, 0x79fff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check61 : run [node51, node52, node46] 40 node61 = true := by decide +kernel
theorem done61 : Closes node61 := by
  apply certify (s:=node61) [node51, node52, node46] 40 _ check61
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done51
  · exact done52
  · exact done46

def node62 : Stamp := (0x7ffbd, 0x1d660180ef3abc0667098952100000000000000000000, 0x1c20e338efefe27bae4fb663407984fb8b7f34eaa869f, 0, [0x7ffbd, 0x79fff, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check62 : run [node58, node59, node60] 40 node62 = true := by decide +kernel
theorem done62 : Closes node62 := by
  apply certify (s:=node62) [node58, node59, node60] 40 _ check62
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done58
  · exact done59
  · exact done60

def node63 : Stamp := (0x24b59f, 0x25e99bbc639a9a236f55032ac2d00000000000000000000000, 0x2446507ba99a19456a58305d3aceae381091467c1d8aa5b2a7, 0, [0x24b59f, 0x7ffff, 0x4490b, 0x3ffdf, 0x1ffff, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check63 : run [] 40 node63 = true := by decide +kernel
theorem done63 : Closes node63 := by
  apply certify (s:=node63) [] 40 _ check63
  simp

def node64 : Stamp := (0x8d7ff, 0x124464cb271d49bf20388af4d80000000000000000000, 0x117a5edd4c50ce6d3defce4e299f79cc94259378afdf9, 0, [0x8d7ff, 0x4490b, 0x3ffdf, 0x1ffff, 0x125ad, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check64 : run [] 40 node64 = true := by decide +kernel
theorem done64 : Closes node64 := by
  apply certify (s:=node64) [] 40 _ check64
  simp

def node65 : Stamp := (0x7ffbd, 0x1085b4185673226c19287c0cfebe00000000000000000, 0xfcefa15ff2c7de6b77f50fb3550bfa84fa311d14c02b, 0, [0x7ffbd, 0x4490b, 0x1ffff, 0x125ad, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check65 : run [] 40 node65 = true := by decide +kernel
theorem done65 : Closes node65 := by
  apply certify (s:=node65) [] 40 _ check65
  simp

def node66 : Stamp := (0xffffdf, 0xacf6a247623761be3659ad3834c204340d8422c000000000000000000000000000, 0xa57dba9add0daf7fdfdfc691bfdd462b3c4c95e047ebcdc3298d4d33843dc5b917, 0, [0xffffdf, 0x46bff7, 0x24b59f, 0x7ffbd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check66 : run [] 40 node66 = true := by decide +kernel
theorem done66 : Closes node66 := by
  apply certify (s:=node66) [] 40 _ check66
  simp

def node67 : Stamp := (0x2eedfff, 0x20e75645e1ee0b6b8e8ae5f29eaf1ab6646b4de44fa000000000000000000000000000000, 0x1f7b6f914367b57b62cb5c121e451a4683f00d4b70d28dd9886ba007f2dc0eea1f3f1b463, 0, [0x2eedfff, 0xffffdf, 0x496b3d, 0x8d7ff, 0x7ffbd, 0x1ffff, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check67 : run [] 40 node67 = true := by decide +kernel
theorem done67 : Closes node67 := by
  apply certify (s:=node67) [] 40 _ check67
  simp

def node68 : Stamp := (0xf3ff85f, 0x62201f695c5fcad70ec3b4689b9b8ff69462cc1a3a2906000000000000000000000000000, 0x5de2e4d3d41217a673b1633fffc4b4f6ea95835afdc0dc90f766370e84ad9c9a9bb75b8b5, 0, [0xf3ff85f, 0x92d679, 0x8d7ff, 0x7ffff, 0x7ffbd, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check68 : run [] 40 node68 = true := by decide +kernel
theorem done68 : Closes node68 := by
  apply certify (s:=node68) [] 40 _ check68
  simp

def node69 : Stamp := (0x92d679, 0x66f3bd59b94c1e9448bf5729c0274d2724e20c4100000000000000000000000000, 0x6281215bd3f9a419e2192884528482af72837458f6fe7555af71b694a481f3b76b, 0, [0x92d679, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check69 : run [node68] 40 node69 = true := by decide +kernel
theorem done69 : Closes node69 := by
  apply certify (s:=node69) [node68] 40 _ check69
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done68

def node70 : Stamp := (0xb2eb5f, 0x7d720898ae6ea157e39c89208e1fa79b53cc837000000000000000000000000000, 0x7806a84fdc7e8de1f01a8edfa5835ed3c178a7e78d6cba06b2422b9ccb3acc6e1d, 0, [0xb2eb5f, 0x496b3d, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check70 : run [] 40 node70 = true := by decide +kernel
theorem done70 : Closes node70 := by
  apply certify (s:=node70) [] 40 _ check70
  simp

def node71 : Stamp := (0x496b3d, 0xb37d21af3974c02d9524b8cb00af5122aa80000000000000000000000000, 0xabbc0fbebbc70c3229090645cf3f97ca86162ada96d0c70f16593fd7d403, 0, [0x496b3d, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check71 : run [node69, node70, node67] 40 node71 = true := by decide +kernel
theorem done71 : Closes node71 := by
  apply certify (s:=node71) [node69, node70, node67] 40 _ check71
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done69
  · exact done70
  · exact done67

def node72 : Stamp := (0x79ffff, 0x8fb49d17531bd0bf6b516d46baee72bc4dec000000000000000000000000000000, 0x897f4b00375d167d170ce7fdef051461e6a393584b425e208174298188f36de677, 0, [0x79ffff, 0x46bff7, 0x3fffdf, 0x7ffff, 0x7ffbd, 0x125ad, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check72 : run [] 40 node72 = true := by decide +kernel
theorem done72 : Closes node72 := by
  apply certify (s:=node72) [] 40 _ check72
  simp

def node73 : Stamp := (0x46bff7, 0x12d8bc789131cfd5f4e4e88f923873c4c2e00000000000000000000000000, 0x12084d21ab90ae52a3ed62ea97c3a36479d107bb74f32894f1d5b37dc1989, 0, [0x46bff7, 0x3fffdf, 0x7ffff, 0x7ffbd, 0x125ad, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check73 : run [node72] 40 node73 = true := by decide +kernel
theorem done73 : Closes node73 := by
  apply certify (s:=node73) [node72] 40 _ check73
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done72

def node74 : Stamp := (0x24b59f, 0x271d943b07152f2320589cae6d622c0000000000000000000000000, 0x256cfacbd8a271159c5b6577d850ac9ece749ce87a480b31707303f, 0, [0x24b59f, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check74 : run [node71, node66] 40 node74 = true := by decide +kernel
theorem done74 : Closes node74 := by
  apply certify (s:=node74) [node71, node66] 40 _ check74
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done71
  · exact done66

def node75 : Stamp := (0x3fffdf, 0x4431bb9ebe2c6821cfb044ef19c7a40000000000000000000000000, 0x413f8a2206f3cbc6dedc4777b8a24623075a806b3e49eb45cf8927f, 0, [0x3fffdf, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x125ad, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check75 : run [node73] 40 node75 = true := by decide +kernel
theorem done75 : Closes node75 := by
  apply certify (s:=node75) [node73] 40 _ check75
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done73

def node76 : Stamp := (0xcf8461, 0x2e5375bf3f689e516b8a43373d800cb6bbb15d2fb81c1ffcdab03f05780000000000000000000000000000000, 0x2c531d234b6aa999aacea9078cac6e32693e703c7e9dec3bf4c3ef2005662dbc0acca311e7bb25e920d031cdb, 0, [0xcf8461, 0x79ffff, 0x496b3d, 0x3fffdf, 0x11fbff, 0x7ffff, 0x7ffbd])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check76 : run [] 40 node76 = true := by decide +kernel
theorem done76 : Closes node76 := by
  apply certify (s:=node76) [] 40 _ check76
  simp

def node77 : Stamp := (0x79ffff, 0x392639167b9fde10f7130243c4417058bd213c2a0438b86ce37c0000000000000000000000000000000, 0x36ae2d466f3c20b5d1d2f490185f8dd745dfa6440bc9a92a7182417cc8a642c1b2dd645962775a5aabb, 0, [0x79ffff, 0x67c231, 0x496b3d, 0x3fffdf, 0x11fbff, 0x7ffff, 0x7ffbd])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check77 : run [node76] 40 node77 = true := by decide +kernel
theorem done77 : Closes node77 := by
  apply certify (s:=node77) [node76] 40 _ check77
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done76

def node78 : Stamp := (0x67c231, 0x77eb7bfcd10c4fe07390ce31def66dd795418ad61140766696000000000000000000000000000, 0x72bd3a2c6e159dabdd40440b37e5f9d44b39a90b0fa0f3e2c636dac757172a2b9f8992d3c5545, 0, [0x67c231, 0x496b3d, 0x3fffdf, 0x11fbff, 0x7ffff, 0x7ffbd, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check78 : run [node77] 40 node78 = true := by decide +kernel
theorem done78 : Closes node78 := by
  apply certify (s:=node78) [node77] 40 _ check78
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done77

def node79 : Stamp := (0x3fffdf, 0x407aa79c12987d70459991da7cee5cbda03b18e800000000000000000000000000, 0x3db18d3afa2e03da0a83d1654ba57f6495c14dde3489bdb5af98ef1a56901d41f9, 0, [0x3fffdf, 0x33e119, 0x24b59f, 0x11fbff, 0x7ffff, 0x7ffbd, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check79 : run [node78] 40 node79 = true := by decide +kernel
theorem done79 : Closes node79 := by
  apply certify (s:=node79) [node78] 40 _ check79
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done78

def node80 : Stamp := (0x33e119, 0x101eb1f65da14e2cb87cc0b4ff9616fa738c0000000000000000000000000, 0xf6c6b42a5d9de7ad9584c6ada50786aa3874fc952463dd9a3ca743af9927, 0, [0x33e119, 0x24b59f, 0x11fbff, 0x7ffff, 0x7ffbd, 0x1ffff, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check80 : run [node79] 40 node80 = true := by decide +kernel
theorem done80 : Closes node80 := by
  apply certify (s:=node80) [node79] 40 _ check80
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done79

def node81 : Stamp := (0x33e119, 0x706a3d13ca696b9ab0ceab3e43cfd9e000000000000000000000000, 0x6b8f027274acb826388445a6c81146b14218c89d12a01cfdd789f79, 0, [0x33e119, 0x11fbff, 0x7ffff, 0x7ffbd, 0x1ffff, 0x125ad, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check81 : run [] 40 node81 = true := by decide +kernel
theorem done81 : Closes node81 := by
  apply certify (s:=node81) [] 40 _ check81
  simp

def node82 : Stamp := (0x24b59f, 0x4f8b4d8cd7ace379a3059cb337fe5e0000000000000000000000000, 0x4c1b9973dd067e6ee48f7d6782f73ddd77a83d68fff611fa067543f, 0, [0x24b59f, 0x11fbff, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check82 : run [node80] 40 node82 = true := by decide +kernel
theorem done82 : Closes node82 := by
  apply certify (s:=node82) [node80] 40 _ check82
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done80

def node83 : Stamp := (0x3cfe011f, 0x4bce1b94d9ea4f5e56943a624c07e34619e2b819b08a70000000000000000000000000000, 0x4887bbbb61f7204ba23d033b4454c1a8c1afe1782c02326b89a42b5db5a86300a87c75443, 0, [0x3cfe011f, 0x3fffdf, 0x24b59f, 0x11fbff, 0xffffd, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check83 : run [] 40 node83 = true := by decide +kernel
theorem done83 : Closes node83 := by
  apply certify (s:=node83) [] 40 _ check83
  simp

def node84 : Stamp := (0x7fffe7ff, 0x9f1619d76deaf67bae16652efa9aab80edb3367809cc00000000000000000000000000000, 0x9836ab558311a5c7d9d267ab9b9ea3da26a7bf9f7b3b1e90afffa44b1dd738f6de351b3a3, 0, [0x7fffe7ff, 0x3fffdf, 0x24b59f, 0x11fbff, 0x7ffbd, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check84 : run [] 40 node84 = true := by decide +kernel
theorem done84 : Closes node84 := by
  apply certify (s:=node84) [] 40 _ check84
  simp

def node85 : Stamp := (0x79ffffff, 0x97a12d0f8d36dd682b70e095f0f788a54c2dce33000000000000000000000000000000000, 0x911436813ce023c3f5ee44e47575c4a3b564d63a071967abc2ec6f5a132b9c0163b3a6ba3, 0, [0x79ffffff, 0x3fffdf, 0x24b59f, 0x11fbff, 0xffffd, 0x7ffbd, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check85 : run [] 40 node85 = true := by decide +kernel
theorem done85 : Closes node85 := by
  apply certify (s:=node85) [] 40 _ check85
  simp

def node86 : Stamp := (0x92d679f, 0x266130b626ac009ca316ecdd54b287e046b3064286aec2f2a000000000000000000000000000000, 0x24b8ba049bc78cedf280e93d7dee3a4b6052d1ccbf012c5125d94f285d144a53786a975a7c84c97, 0, [0x92d679f, 0x2eedfff, 0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check86 : run [] 40 node86 = true := by decide +kernel
theorem done86 : Closes node86 := by
  apply certify (s:=node86) [] 40 _ check86
  simp

def node87 : Stamp := (0x1fffeff7, 0x68ada558ef11653e2d5d8c0c6d7be872ed762ca68fcada26e6ff0a53000000000000000000000000000000, 0x6427f212fbeefcd5121ac94fba91f9fd97686e5d5b7b282c7650e4a37c7d679eab2f1a0dade50eac1220b1, 0, [0x1fffeff7, 0x92d679f, 0x11fbff, 0xffffd, 0x7ffbd, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check87 : run [] 40 node87 = true := by decide +kernel
theorem done87 : Closes node87 := by
  apply certify (s:=node87) [] 40 _ check87
  simp

def node88 : Stamp := (0x3fffdff, 0x5b3ff561294c73f8b9ced79701a0c4cbf54f9a01b9310000000000000000000000000000, 0x574ec59ae7589d0af648c56bf77ddb029a802df2077aaaba9ed0b4ac8b40441412a54a09, 0, [0x3fffdff, 0x496b3d, 0x11fbff, 0xffffd, 0x7ffbd, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check88 : run [node87] 40 node88 = true := by decide +kernel
theorem done88 : Closes node88 := by
  apply certify (s:=node88) [node87] 40 _ check88
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done87

def node89 : Stamp := (0x33e119f, 0x49f80e721966a2ac4af13feeebbaa48d06bf399ac1003000000000000000000000000000, 0x46c5fd3d01a348010d438d5d2e5ed10449fe036d58ae698245b14afbd49a5ae0f50b9969, 0, [0x33e119f, 0x496b3d, 0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check89 : run [] 40 node89 = true := by decide +kernel
theorem done89 : Closes node89 := by
  apply certify (s:=node89) [] 40 _ check89
  simp

def node90 : Stamp := (0x496b3d, 0x16d008c04eb34457d09f9e358f82f8f479ce236780000000000000000000000000, 0x15d3bc560cf0433e1b420e82d5a4824850e4c6031e11ba7f0962519ea433cac7f7, 0, [0x496b3d, 0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check90 : run [node88, node89, node86] 40 node90 = true := by decide +kernel
theorem done90 : Closes node90 := by
  apply certify (s:=node90) [node88, node89, node86] 40 _ check90
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done88
  · exact done89
  · exact done86

def node91 : Stamp := (0x24b59f, 0x4f8b439b6dfb4884069668528467f7003440000000000000000000000000, 0x4c1b8b2eb040c4fdacdab28c9b73d54f1c0eb6f9747261fbe31662ba0343, 0, [0x24b59f, 0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check91 : run [node90, node83, node84, node85] 40 node91 = true := by decide +kernel
theorem done91 : Closes node91 := by
  apply certify (s:=node91) [node90, node83, node84, node85] 40 _ check91
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done90
  · exact done83
  · exact done84
  · exact done85

def node92 : Stamp := (0x33e119, 0x706a2f0682c6f24d835b55246e68116604c4000000000000000000000000, 0x6b8eee47a4374245d5fd1b0dfb02012e04d78c386d02a97fd21a5f262195, 0, [0x33e119, 0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 0x125ad, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check92 : run [] 40 node92 = true := by decide +kernel
theorem done92 : Closes node92 := by
  apply certify (s:=node92) [] 40 _ check92
  simp

def node93 : Stamp := (0x496b3d, 0x1073a2e91b658d3a446a8f5695dae5af6b880dd75456ec18000000000000000000000000, 0xfbdb03e0a2cbaf5af97e11bb26f65aac7b64d962c7d3b49a4e01e364b74d948e9ac65ff, 0, [0x496b3d, 0x3fffdf, 0x33e119, 0xffffd, 0x7ffbd, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check93 : run [] 40 node93 = true := by decide +kernel
theorem done93 : Closes node93 := by
  apply certify (s:=node93) [] 40 _ check93
  simp

def node94 : Stamp := (0x79ffff, 0xc04a6f9e977f54030bcd98dfff3641b5ad199691d1b8f9f800000000000000000000000000000, 0xb7fbcab06d73fb5e4516ca48d90c9558b5950e8e0d5ee2209f3fc7f0833f959c08557fff97da7, 0, [0x79ffff, 0x4f864f, 0x496b3d, 0x3fffdf, 0xffffd, 0x7ffbd, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check94 : run [] 40 node94 = true := by decide +kernel
theorem done94 : Closes node94 := by
  apply certify (s:=node94) [] 40 _ check94
  simp

def node95 : Stamp := (0x3fffdf, 0x11b11116dd1ed1dab83bb1f0473a351cbdaa2000000000000000000000000, 0x10ed6859d1dd8f242e0dffc35b436e16bd6839cbf01bbe9a52576db31dfa3, 0, [0x3fffdf, 0x24b59f, 0xffffd, 0x7ffbd, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check95 : run [node94] 40 node95 = true := by decide +kernel
theorem done95 : Closes node95 := by
  apply certify (s:=node95) [node94] 40 _ check95
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done94

def node96 : Stamp := (0x33e119, 0xe575a79e8c42dcaabe57474040069e57ab4c600000000000000000000000, 0xdb8bf7a6e8093f0e8176ab06271d73230d7b3a5a3834f879b9d5b2faf775, 0, [0x33e119, 0x24b59f, 0xffffd, 0x7ffbd, 0x1ffff, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96 : run [node93] 40 node96 = true := by decide +kernel
theorem done96 : Closes node96 := by
  apply certify (s:=node96) [node93] 40 _ check96
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done93

def node97 : Stamp := (0x11fbff, 0x22ab6d2d6064ea35f1020a4b675086a000000000000000000000000, 0x212bffe838167cfc927a8af4d777a9f506c6b6f784852158be227dd, 0, [0x11fbff, 0xffffd, 0x7ffbd, 0x1ffff, 0x125ad, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check97 : run [node91, node92] 40 node97 = true := by decide +kernel
theorem done97 : Closes node97 := by
  apply certify (s:=node97) [node91, node92] 40 _ check97
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done91
  · exact done92

def node98 : Stamp := (0x24b59f, 0x46c467bda85a1b97eebabf1e7c7812af00000000000000000000000, 0x43b5c45100b000eb78b16948e7574fa3fab17473407a67a866d08bd, 0, [0x24b59f, 0xffffd, 0x7ffbd, 0x1ffff, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check98 : run [node95, node96] 40 node98 = true := by decide +kernel
theorem done98 : Closes node98 := by
  apply certify (s:=node98) [node95, node96] 40 _ check98
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done95
  · exact done96

def node99 : Stamp := (0x33e119, 0x6402d518b29fa58620ca3fbcc4fa0e24f0000000000000000000000, 0x5fb0c7840fbbf3c5cd0b509ef8b3a8913c2a5ebb56e7326d396326b, 0, [0x33e119, 0xffffd, 0x7ffbd, 0x1ffff, 0x125ad, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check99 : run [] 40 node99 = true := by decide +kernel
theorem done99 : Closes node99 := by
  apply certify (s:=node99) [] 40 _ check99
  simp

def node100 : Stamp := (0x24b59f, 0x46c47096366ce2658b07707f6a880000000000000000000000, 0x43b5d10317e0956594b4752abd4f5322da47fd60bffc8ba7c1, 0, [0x24b59f, 0x7ffff, 0x7ffbd, 0x1ffff, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check100 : run [] 40 node100 = true := by decide +kernel
theorem done100 : Closes node100 := by
  apply certify (s:=node100) [] 40 _ check100
  simp

def node101 : Stamp := (0xffffd, 0x1ed81f4bbbd8c778b82abd50a6a58000000000000000000000, 0x1d830239becfd28c9eed63c41b50aa842cde64c5e041634c23, 0, [0xffffd, 0x7ffbd, 0x1ffff, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check101 : run [node97, node98, node99] 40 node101 = true := by decide +kernel
theorem done101 : Closes node101 := by
  apply certify (s:=node101) [node97, node98, node99] 40 _ check101
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done97
  · exact done98
  · exact done99

def node102 : Stamp := (0x8d7ff, 0x110c776deb420fa97bc0cf1c2e000000000000000000000000, 0x104feaf1b6e1953e08ab0e56218cfad5732caf7dda0f5f4161, 0, [0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 0x125ad, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check102 : run [node74, node75] 40 node102 = true := by decide +kernel
theorem done102 : Closes node102 := by
  apply certify (s:=node102) [node74, node75] 40 _ check102
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done74
  · exact done75

def node103 : Stamp := (0x11fbff, 0x2653867b9a5f023581b3f197d9690000000000000000000000, 0x24abab35daa8a379d644046dbf2f619725432ac63b1e9ac561, 0, [0x11fbff, 0x8d7ff, 0x7ffbd, 0x1ffff, 0x125ad, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check103 : run [] 40 node103 = true := by decide +kernel
theorem done103 : Closes node103 := by
  apply certify (s:=node103) [] 40 _ check103
  simp

def node104 : Stamp := (0x7ffff, 0x1ed82326c03d9f806c1acad4000000000000000000000, 0x1d8307c2504441996b3a27df02ca7b0a23f04b82ee69f, 0, [0x7ffff, 0x7ffbd, 0x1ffff, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check104 : run [node100, node101, node102, node81, node82] 40 node104 = true := by decide +kernel
theorem done104 : Closes node104 := by
  apply certify (s:=node104) [node100, node101, node102, node81, node82] 40 _ check104
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact done100
  · exact done101
  · exact done102
  · exact done81
  · exact done82

def node105 : Stamp := (0x7ffff, 0x3db2434c2bafa769fd6000000000000000000000, 0x3b07fde78efbd0afca348d36243a657d59da678b, 0, [0x7ffff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check105 : run [node43, node41, node42] 40 node105 = true := by decide +kernel
theorem done105 : Closes node105 := by
  apply certify (s:=node105) [node43, node41, node42] 40 _ check105
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done43
  · exact done41
  · exact done42

def node106 : Stamp := (0x4490b, 0x210c78d791d8b81420f708100000000000000000, 0x1f9efcff8534f769070e3d0da9f3eeab8e22ea07, 0, [0x4490b, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check106 : run [node64, node65, node63] 40 node106 = true := by decide +kernel
theorem done106 : Closes node106 := by
  apply certify (s:=node106) [node64, node65, node63] 40 _ check106
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done64
  · exact done65
  · exact done63

def node107 : Stamp := (0x79fff, 0x3acde82499a36b91057f80000000000000000000, 0x38439da82840161015661ffdcce09dd040ae878b, 0, [0x79fff, 0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check107 : run [node61, node62] 40 node107 = true := by decide +kernel
theorem done107 : Closes node107 := by
  apply certify (s:=node107) [node61, node62] 40 _ check107
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done61
  · exact done62

def node108 : Stamp := (0x79fff, 0xeb3efa8a3adf85404000000000000000000, 0xe115b793cb83a73e795be92d77398edbdd5, 0, [0x79fff, 0x1ffff, 0x125ad, 8191, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check108 : run [node28, node27] 40 node108 = true := by decide +kernel
theorem done108 : Closes node108 := by
  apply certify (s:=node108) [node28, node27] 40 _ check108
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done28
  · exact done27

def node109 : Stamp := (0x3ffdf, 0x7b648698575f4ed3fac0000000000000000, 0x76100a911f49c548cd12340e8ef69cd9875, 0, [0x3ffdf, 0x1ffff, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check109 : run [node105, node106, node107, node104, node103] 40 node109 = true := by decide +kernel
theorem done109 : Closes node109 := by
  apply certify (s:=node109) [node105, node106, node107, node104, node103] 40 _ check109
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact done105
  · exact done106
  · exact done107
  · exact done104
  · exact done103

def node110 : Stamp := (0x4490b, 0x8436050e6fd65f037bf8000000000000000, 0x7e80079e53ae10002039fe1517fdc09bad9, 0, [0x4490b, 0x1ffff, 0x125ad, 8191, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check110 : run [node32, node31] 40 node110 = true := by decide +kernel
theorem done110 : Closes node110 := by
  apply certify (s:=node110) [node32, node31] 40 _ check110
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done32
  · exact done31

def node111 : Stamp := (0x1ffff, 0x1eda1876d98ea02a000000000000000, 0x1d84f62d36c7753fba92503ab9a222b, 0, [0x1ffff, 0x125ad, 8191, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check111 : run [node108, node109, node110, node21] 40 node111 = true := by decide +kernel
theorem done111 : Closes node111 := by
  apply certify (s:=node111) [node108, node109, node110, node21] 40 _ check111
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done108
  · exact done109
  · exact done110
  · exact done21

def node112 : Stamp := (0x3ffdf, 0x3db2434c2bafa769fd6000000000000, 0x3b0822cca10b332a001e1a16548678b, 0, [0x3ffdf, 0x125ad, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check112 : run [] 40 node112 = true := by decide +kernel
theorem done112 : Closes node112 := by
  apply certify (s:=node112) [] 40 _ check112
  simp

def node113 : Stamp := (0x1ffff, 0x1ae4c113c2f3000000000000000, 0x19bb79deac62b2b850655647237, 0, [0x1ffff, 0x92d7, 8191, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check113 : run [] 40 node113 = true := by decide +kernel
theorem done113 : Closes node113 := by
  apply certify (s:=node113) [] 40 _ check113
  simp

def node114 : Stamp := (0x92d7, 0xd726089e17980000000000, 0xcddc35e37e0754c62d8dc9, 0, [0x92d7, 8191, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check114 : run [node113, node111, node112] 40 node114 = true := by decide +kernel
theorem done114 : Closes node114 := by
  apply certify (s:=node114) [node113, node111, node112] 40 _ check114
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done113
  · exact done111
  · exact done112

def node115 : Stamp := (0x118c9, 0x19b6621c6839a0000000000, 0x189a4a093c34457cfe72297, 0, [0x118c9, 8191, 6007, 1151, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check115 : run [] 40 node115 = true := by decide +kernel
theorem done115 : Closes node115 := by
  apply certify (s:=node115) [] 40 _ check115
  simp

def node116 : Stamp := (0x79ffff, 0x1808d6dcc6981443b11c8967594d37d77c0000000000000000000000000000, 0x16ff0714d849b8bcc54bf823900d4ac12b96b4cebb43ad6019c40e0917053d, 0, [0x79ffff, 0x3fffdf, 0x125a37, 0x11fbff, 0x8d7ff, 0x7ffff, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check116 : run [] 40 node116 = true := by decide +kernel
theorem done116 : Closes node116 := by
  apply certify (s:=node116) [] 40 _ check116
  simp

def node117 : Stamp := (0x79ffff, 0x1a91cfcddc9573de8c315bda5c789fcddf0000000000000000000000000000, 0x196bf6b3d94f4cdb33c176406252e4146a46f68beeb6e56a0664e3307f9e85, 0, [0x79ffff, 0x46bff7, 0x125a37, 0x11fbff, 0x7ffff, 0x1ffff, 6007])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check117 : run [] 40 node117 = true := by decide +kernel
theorem done117 : Closes node117 := by
  apply certify (s:=node117) [] 40 _ check117
  simp

def node118 : Stamp := (0x3fffdf, 0x326ee03c61c569790eec2484edbf6896000000000000000000000000, 0x30411bd856dd845b9065684b745fa84ec7dc5b76c041586577d6fac3, 0, [0x3fffdf, 0x125a37, 0x11fbff, 0x8d7ff, 0x7ffff, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check118 : run [node116] 40 node118 = true := by decide +kernel
theorem done118 : Closes node118 := by
  apply certify (s:=node118) [node116] 40 _ check118
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done116

def node119 : Stamp := (0x125a37, 0xc9bbe5cf79fd62e2ed2208a4bb500000000000000000000000, 0xc104d2e7d8359ce9e67e3c06e872311600c0c63e673d8ed19d, 0, [0x125a37, 0x11fbff, 0x8d7ff, 0x7ffff, 0x1ffff, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check119 : run [node118, node117] 40 node119 = true := by decide +kernel
theorem done119 : Closes node119 := by
  apply certify (s:=node119) [node118, node117] 40 _ check119
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done118
  · exact done117

def node120 : Stamp := (0x92d1b7, 0x19bb870a1f4432fdd52493bf7e9dcff53d86e4e80000000000000000000000, 0x189eefa81d968ccd6508a283d3d1e52d41110c4c14b11b4b53f215664ea12f, 0, [0x92d1b7, 0x3fffdf, 0xffffd, 0x8d7ff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check120 : run [] 40 node120 = true := by decide +kernel
theorem done120 : Closes node120 := by
  apply certify (s:=node120) [] 40 _ check120
  simp

def node121 : Stamp := (0x92d1b7, 0x1c725949ec5416a01f8fc47800bc856ea3bcc93a0000000000000000000000, 0x1b37bd813cb86cccfafd5add272886c0682eb129c87ea1a4a94eed26c031c7, 0, [0x92d1b7, 0x46bff7, 0xffffd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check121 : run [] 40 node121 = true := by decide +kernel
theorem done121 : Closes node121 := by
  apply certify (s:=node121) [] 40 _ check121
  simp

def node122 : Stamp := (0x46bff7, 0x3199cd4784342bdadd8f098cf89ab71f72c000000000000000000000, 0x2f753d2239ff507c1390fba332eb792dd9a5395231d2c2900f1b6071, 0, [0x46bff7, 0x125a37, 0xffffd, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check122 : run [node121] 40 node122 = true := by decide +kernel
theorem done122 : Closes node122 := by
  apply certify (s:=node122) [node121] 40 _ check122
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done121

def node123 : Stamp := (0x11fbff, 0xafe015d29c9da438ad7f70ce23740000000000000000000000, 0xa846fd490d66cac1c5733a96bc5bc1adfba9c1e3a2c6e1159f, 0, [0x11fbff, 0xffffd, 0x8d7ff, 0x24b47, 0x1ffff, 6007, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check123 : run [] 40 node123 = true := by decide +kernel
theorem done123 : Closes node123 := by
  apply certify (s:=node123) [] 40 _ check123
  simp

def node124 : Stamp := (0xffffd, 0x9c782e1aca0e5c46e2dc954a300000000000000000000, 0x95b5bc83254e80a28570a9dca90360f77fa490e576661, 0, [0xffffd, 0x8d7ff, 0x24b47, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check124 : run [node123, node122, node120] 40 node124 = true := by decide +kernel
theorem done124 : Closes node124 := by
  apply certify (s:=node124) [node123, node122, node120] 40 _ check124
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done123
  · exact done122
  · exact done120

def node125 : Stamp := (0x11fbff, 0x13e31009575ce80da541f8dab380000000000000000000, 0x1307218160aafcc4d5bc29a5de4dfa92166a45b028c261, 0, [0x11fbff, 0xffffd, 0x24b47, 0x1ffff, 6007, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check125 : run [] 40 node125 = true := by decide +kernel
theorem done125 : Closes node125 := by
  apply certify (s:=node125) [] 40 _ check125
  simp

def node126 : Stamp := (0x8d7ff, 0x9c7841a9d243968f55ae80000000000000000000, 0x95b5d8953dea7c3e7cbc613ffb3f601361a83335, 0, [0x8d7ff, 0x7ffff, 0x24b47, 0x1ffff, 6007, 1151, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check126 : run [node124, node119] 40 node126 = true := by decide +kernel
theorem done126 : Closes node126 := by
  apply certify (s:=node126) [node124, node119] 40 _ check126
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done124
  · exact done119

def node127 : Stamp := (0x125a37, 0xadeee4e58aa6003a27d15b945cc00000000000000000000000, 0xa66b4560985196ae12ea24e067b7a7fa428f2b949abf46299d, 0, [0x125a37, 0x11fbff, 0x7ffff, 0x79fff, 0x1ffff, 6007, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check127 : run [] 40 node127 = true := by decide +kernel
theorem done127 : Closes node127 := by
  apply certify (s:=node127) [] 40 _ check127
  simp

def node128 : Stamp := (0x125a37, 0x9abdd93531bb0d53196a690d000000000000000000000, 0x940e8201c7e6d28f3c5745bf5fedddb96274c62864a63, 0, [0x125a37, 0x7ffff, 0x79fff, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check128 : run [] 40 node128 = true := by decide +kernel
theorem done128 : Closes node128 := by
  apply certify (s:=node128) [] 40 _ check128
  simp

def node129 : Stamp := (0xffffd, 0x86e8120a6ee3acbbc2b1853d400000000000000000000, 0x811416b3d385cbe11387df20c32a46473eb5a925d9e61, 0, [0xffffd, 0x79fff, 0x24b47, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check129 : run [] 40 node129 = true := by decide +kernel
theorem done129 : Closes node129 := by
  apply certify (s:=node129) [] 40 _ check129
  simp

def node130 : Stamp := (0x8d7ff, 0x95229e95dc686b809daa52000000000000000000, 0x8eb1518dae228c7290ea0f36b1373e5174dc1335, 0, [0x8d7ff, 0x79fff, 0x24b47, 0x1ffff, 6007, 1151])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check130 : run [] 40 node130 = true := by decide +kernel
theorem done130 : Closes node130 := by
  apply certify (s:=node130) [] 40 _ check130
  simp

def node131 : Stamp := (0x7ffff, 0x11b15450b6fbe1fc4e700000000000000000, 0x10edac0b2f42ad2c74e8933d93471e3b14cb, 0, [0x7ffff, 0x24b47, 0x1ffff, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check131 : run [node126, node125] 40 node131 = true := by decide +kernel
theorem done131 : Closes node131 := by
  apply certify (s:=node131) [node126, node125] 40 _ check131
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done126
  · exact done125

def node132 : Stamp := (0x79fff, 0x10dd045cee6813647ac2c000000000000000, 0x102287e144864fb6d3bef8317cfe460734cb, 0, [0x79fff, 0x24b47, 0x1ffff, 6007, 1151, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check132 : run [node130, node128, node129, node127] 40 node132 = true := by decide +kernel
theorem done132 : Closes node132 := by
  apply certify (s:=node132) [node130, node128, node129, node127] 40 _ check132
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done130
  · exact done128
  · exact done129
  · exact done127

def node133 : Stamp := (0x24b47, 0x2362a8a16df7c3f89ce000000000000, 0x21db5c51ca0f939adc448203b6ceb35, 0, [0x24b47, 0x1ffff, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check133 : run [node131, node132] 40 node133 = true := by decide +kernel
theorem done133 : Closes node133 := by
  apply certify (s:=node133) [node131, node132] 40 _ check133
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done131
  · exact done132

def node134 : Stamp := (0x24b47, 0x11b15450b6fbe1fc4e700000000, 0x10edb69fc057a9f9431ee2914cb, 0, [0x24b47, 6007, 1151, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check134 : run [] 40 node134 = true := by decide +kernel
theorem done134 : Closes node134 := by
  apply certify (s:=node134) [] 40 _ check134
  simp

def node135 : Stamp := (8191, 0x1771445490000000000, 0x166e556691129ef705f, 0, [8191, 6007, 1151, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check135 : run [node114, node115, node18, node19, node20] 40 node135 = true := by decide +kernel
theorem done135 : Closes node135 := by
  apply certify (s:=node135) [node114, node115, node18, node19, node20] 40 _ check135
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact done114
  · exact done115
  · exact done18
  · exact done19
  · exact done20

def node136 : Stamp := (0xfff7f, 0x4f6d03cd6614fd0000000000000000000, 0x4bfea40311a0e4e15f7530d8aca7afe3d, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 4603, 751, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check136 : run [] 40 node136 = true := by decide +kernel
theorem done136 : Closes node136 := by
  apply certify (s:=node136) [] 40 _ check136
  simp

def node137 : Stamp := (0x8bf5d, 0x4e923e19b94fb800000000000000, 0x4b2d565430ca6f2517af411722a9, 0, [0x8bf5d, 0x7ffff, 8191, 4603, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check137 : run [] 40 node137 = true := by decide +kernel
theorem done137 : Closes node137 := by
  apply certify (s:=node137) [] 40 _ check137
  simp

def node138 : Stamp := (0x3cfff7f, 0x34eae543f037089b67270171d89c0000000000000000000000000000, 0x32a1a610d61f29620a56d3f21ada6bf6c24e16daf9f2d8dc08ce345d, 0, [0x3cfff7f, 0xffffdf, 0x5ddfff, 0xfff7f, 0x8d7ff, 4603, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check138 : run [] 40 node138 = true := by decide +kernel
theorem done138 : Closes node138 := by
  apply certify (s:=node138) [] 40 _ check138
  simp

def node139 : Stamp := (0x5ddfff, 0xde14c47db3c9f7589c0000000000000000000000000, 0xd47ca4ddcef3329e9186a65c01637a9dcbe994b7e3d, 0, [0x5ddfff, 0xfff7f, 0x8d7ff, 0x7ffff, 0x79fff, 4603, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check139 : run [node138] 40 node139 = true := by decide +kernel
theorem done139 : Closes node139 := by
  apply certify (s:=node139) [node138] 40 _ check139
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done138

def node140 : Stamp := (0x46bff7, 0xa764d568f9b01e29c5dedc000000000000000000000, 0xa029869788159a1a5495ce53da36387d5ccc2dab8ef, 0, [0x46bff7, 0xffffd, 0x79fff, 8191, 4603, 751, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check140 : run [] 40 node140 = true := by decide +kernel
theorem done140 : Closes node140 := by
  apply certify (s:=node140) [] 40 _ check140
  simp

def node141 : Stamp := (0x8d7ff, 0x25db22a8f7edc00000000000000000000, 0x24387970df448411c1feef67596b9ffbd, 0, [0x8d7ff, 0x7ffff, 0x79fff, 8191, 4603, 751, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check141 : run [node140, node139] 40 node141 = true := by decide +kernel
theorem done141 : Closes node141 := by
  apply certify (s:=node141) [node140, node139] 40 _ check141
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done140
  · exact done139

def node142 : Stamp := (0xcf8d3f7, 0x1681a79ccb3d9059694c32eb0e65380000000000000000000000, 0x1588be02e7ce5ca6933f2842db43b90f1e8451a3ae0d4b6a5ab1, 0, [0xcf8d3f7, 0x79ffff, 0xffffd, 0x3ffdf, 4603, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check142 : run [] 40 node142 = true := by decide +kernel
theorem done142 : Closes node142 := by
  apply certify (s:=node142) [] 40 _ check142
  simp

def node143 : Stamp := (0x19f1a7f, 0x1bc295176367481beba29d90000000000000000000000, 0x1a8f9122a5f60520e51495d600a36f9fb546e8a084c97, 0, [0x19f1a7f, 0x79ffff, 0xffffd, 0x3ffdf, 4603, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check143 : run [node142] 40 node143 = true := by decide +kernel
theorem done143 : Closes node143 := by
  apply certify (s:=node143) [node142] 40 _ check143
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done142

def node144 : Stamp := (0x118c9fff, 0xa98c7b8330070a538bd87ac693a6800000000000000000000000, 0xa239573751dca35bc2e57cd4ddb6e7b4418100a8bf2e68430f09, 0, [0x118c9fff, 0xbbbffdf, 0xffffd, 0x3ffdf, 4603, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check144 : run [] 40 node144 = true := by decide +kernel
theorem done144 : Closes node144 := by
  apply certify (s:=node144) [] 40 _ check144
  simp

def node145 : Stamp := (0x127f675f, 0xb2b608fea4f1e73f0ff0405b416aa98000000000000000000000, 0xaafd8fd255055cc2372f9b785717e4dddf88589f8a5d85ef6ca9, 0, [0x127f675f, 0xbbbffdf, 0xffffd, 4603, 283, 127, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check145 : run [] 40 node145 = true := by decide +kernel
theorem done145 : Closes node145 := by
  apply certify (s:=node145) [] 40 _ check145
  simp

def node146 : Stamp := (0x10ba087f, 0xa199e5b909c6b5d7a14a550544bab20000000000000000000000, 0x9a9ea7204b190f226cd12b754808ae922d911db19d527b3ae289, 0, [0x10ba087f, 0xbbbffdf, 0xffffd, 0x3ffdf, 4603, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check146 : run [] 40 node146 = true := by decide +kernel
theorem done146 : Closes node146 := by
  apply certify (s:=node146) [] 40 _ check146
  simp

def node147 : Stamp := (0xbbbffdf, 0x9a94945d5d9535919ff19f32400000000000000000000, 0x93e6fb6c0becbf5ccf0cddb22bd273e9a1325586b50f7, 0, [0xbbbffdf, 0xffffd, 0x3ffdf, 4603, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check147 : run [node144, node145, node146] 40 node147 = true := by decide +kernel
theorem done147 : Closes node147 := by
  apply certify (s:=node147) [node144, node145, node146] 40 _ check147
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done144
  · exact done145
  · exact done146

def node148 : Stamp := (0x92d7fff, 0x78e6a9a701ab45d31fe28d00000000000000000000000, 0x73ad8ba8dee3979a38970487985d616e2e5c9ca870e17, 0, [0x92d7fff, 0x5ddfff, 0xffffd, 0x3ffdf, 4603, 283, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check148 : run [] 40 node148 = true := by decide +kernel
theorem done148 : Closes node148 := by
  apply certify (s:=node148) [] 40 _ check148
  simp

def node149 : Stamp := (0x127f675f, 0xe840c79a07306db659605a0b390000000000000000000, 0xde38273faa80732852fe8c1183407ad5d039a35e9a9f7, 0, [0x127f675f, 0x59797f, 0xffffd, 4603, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check149 : run [] 40 node149 = true := by decide +kernel
theorem done149 : Closes node149 := by
  apply certify (s:=node149) [] 40 _ check149
  simp

def node150 : Stamp := (0x59797f, 0xc8e48dc71b57f98d720d800000000000000000, 0xc036c273ebf43a1a9c1f252d4a3b86b9523c69, 0, [0x59797f, 0xffffd, 0x3ffdf, 4603, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check150 : run [node149] 40 node150 = true := by decide +kernel
theorem done150 : Closes node150 := by
  apply certify (s:=node150) [node149] 40 _ check150
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done149

def node151 : Stamp := (0x5ddfff, 0xd2c5d3b3859b409466e0000000000000000000, 0xc9aac3ba70a9ac003d5b2cea23f536a56271e9, 0, [0x5ddfff, 0xffffd, 0x3ffdf, 4603, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check151 : run [node147, node148] 40 node151 = true := by decide +kernel
theorem done151 : Closes node151 := by
  apply certify (s:=node151) [node147, node148] 40 _ check151
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done147
  · exact done148

def node152 : Stamp := (0xffffd, 0x23ec8a588c08bc4390000000000000000, 0x225f3ca7c77dcfacd7d562ec7b14cae17, 0, [0xffffd, 0x3ffdf, 4603, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check152 : run [node150, node151, node143] 40 node152 = true := by decide +kernel
theorem done152 : Closes node152 := by
  apply certify (s:=node152) [node150, node151, node143] 40 _ check152
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done150
  · exact done151
  · exact done143

def node153 : Stamp := (0x7ffff, 0x23ec8ed61de38000000000000000, 0x225f4319a4129e70558a72f670a3, 0, [0x7ffff, 0x3ffdf, 4603, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check153 : run [node152] 40 node153 = true := by decide +kernel
theorem done153 : Closes node153 := by
  apply certify (s:=node153) [node152] 40 _ check153
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done152

def node154 : Stamp := (0x7ffff, 0x8fb6b90e400000000000000, 0x89817ad2c59557d16aa97bd, 0, [0x7ffff, 8191, 4603, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check154 : run [node137, node136] 40 node154 = true := by decide +kernel
theorem done154 : Closes node154 := by
  apply certify (s:=node154) [node137, node136] 40 _ check154
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done137
  · exact done136

def node155 : Stamp := (0x3ffdf, 0x47d91dac3bc700000000000, 0x44be8ecb19fea0207f18f5d, 0, [0x3ffdf, 4603, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check155 : run [node153] 40 node155 = true := by decide +kernel
theorem done155 : Closes node155 := by
  apply certify (s:=node155) [node153] 40 _ check155
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done153

def node156 : Stamp := (0x79fff, 0x88fa2861950000000000000, 0x830f6842a2005340f9177bd, 0, [0x79fff, 8191, 4603, 751, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check156 : run [node141] 40 node156 = true := by decide +kernel
theorem done156 : Closes node156 := by
  apply certify (s:=node156) [node141] 40 _ check156
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done141

def node157 : Stamp := (0x165e5, 0x1ccfe085aed41b990000000, 0x1b914f36e4b1cd5d4198105, 0, [0x165e5, 9397, 4603, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check157 : run [] 40 node157 = true := by decide +kernel
theorem done157 : Closes node157 := by
  apply certify (s:=node157) [] 40 _ check157
  simp

def node158 : Stamp := (8191, 0x11f6d721c8000000000, 0x113031805ee2b6d6843, 0, [8191, 4603, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check158 : run [node154, node155, node156] 40 node158 = true := by decide +kernel
theorem done158 : Closes node158 := by
  apply certify (s:=node158) [node154, node155, node156] 40 _ check158
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done154
  · exact done155
  · exact done156

def node159 : Stamp := (4513, 0x8ce7879ee000000, 0x86d57bc2a12c707, 0, [4513, 1151, 751, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check159 : run [] 40 node159 = true := by decide +kernel
theorem done159 : Closes node159 := by
  apply certify (s:=node159) [] 40 _ check159
  simp

def node160 : Stamp := (6007, 0xbb8a22a48000000, 0xb37846f6c04afa1, 0, [6007, 1151, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check160 : run [node135, node134, node133] 40 node160 = true := by decide +kernel
theorem done160 : Closes node160 := by
  apply certify (s:=node160) [node135, node134, node133] 40 _ check160
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done135
  · exact done134
  · exact done133

def node161 : Stamp := (0x118c9, 0x1c561edf8e5c81740000000000, 0x1b1ce64ca6c71b840906ea65a1, 0, [0x118c9, 8191, 6007, 2663, 1951])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check161 : run [] 40 node161 = true := by decide +kernel
theorem done161 : Closes node161 := by
  apply certify (s:=node161) [] 40 _ check161
  simp

def node162 : Stamp := (0x299b, 0x2197bfaf41c7e3c0000000, 0x2024c5b184eaa24daa21dd, 0, [0x299b, 6007, 1951, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check162 : run [] 40 node162 = true := by decide +kernel
theorem done162 : Closes node162 := by
  apply certify (s:=node162) [] 40 _ check162
  simp

def node163 : Stamp := (8191, 0x119cf0f3dc000000000, 0x10db07e1f55447e4eef, 0, [8191, 2663, 1951, 751, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check163 : run [] 40 node163 = true := by decide +kernel
theorem done163 : Closes node163 := by
  apply certify (s:=node163) [] 40 _ check163
  simp

def node164 : Stamp := (2663, 0x8ce7879ee000000, 0x86dc75f35a3d111, 0, [2663, 1951, 751, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check164 : run [node163, node162, node161] 40 node164 = true := by decide +kernel
theorem done164 : Closes node164 := by
  apply certify (s:=node164) [node163, node162, node161] 40 _ check164
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done163
  · exact done162
  · exact done161

def node165 : Stamp := (6007, 0x13dc681cfa000000, 0x13035becaf4fc881, 2, [6007, 1951, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check165 : run [] 40 node165 = true := by decide +kernel
theorem done165 : Closes node165 := by
  apply certify (s:=node165) [] 40 _ check165
  simp

def node166 : Stamp := (0xffffd, 0x14b1758de3d825150e61eb960000000000000000000000, 0x13cc9c43a8d850c5c6a68bb46b2534c20695db99db2d51, 0, [0xffffd, 0x8d7ff, 0x3ffdf, 0x1ffff, 0x448f, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check166 : run [] 40 node166 = true := by decide +kernel
theorem done166 : Closes node166 := by
  apply certify (s:=node166) [] 40 _ check166
  simp

def node167 : Stamp := (0x3fffdf, 0x58a828e295efa23a3ee047812d775f60000000000000000000000000, 0x54d3a8004e93104b319ef8e86ab1663adcd127450fc71e9f3290c6b1, 0, [0x3fffdf, 0x22477f, 0x8d7ff, 0x7ffff, 0x7ffbd, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check167 : run [] 40 node167 = true := by decide +kernel
theorem done167 : Closes node167 := by
  apply certify (s:=node167) [] 40 _ check167
  simp

def node168 : Stamp := (0x46bff7, 0x62020b1e7c32d3b1d91393b98e2f97d8000000000000000000000000, 0x5dc61f24bb4b78895bb6fd78eda3c78a929e62f599f20c02cac91919, 0, [0x46bff7, 0x22477f, 0x7ffff, 0x7ffbd, 0x1ffff, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check168 : run [] 40 node168 = true := by decide +kernel
theorem done168 : Closes node168 := by
  apply certify (s:=node168) [] 40 _ check168
  simp

def node169 : Stamp := (0xffffd, 0xa58656aed02c6aeee3a1a77143540000000000000000000000, 0x9e5fb390610d55911171600cc8f19b5365e7239660262b23cd, 0, [0xffffd, 0x8d7ff, 0x7ffbd, 0x1ffff, 0x448f, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check169 : run [] 40 node169 = true := by decide +kernel
theorem done169 : Closes node169 := by
  apply certify (s:=node169) [] 40 _ check169
  simp

def node170 : Stamp := (0x22477f, 0x162a154db022c09ff00809e4505000000000000000000000000, 0x1534f4ef61f03292a67b5c11b6257b7a0adf376c5c85a75cb6f, 0, [0x22477f, 0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check170 : run [node167, node168] 40 node170 = true := by decide +kernel
theorem done170 : Closes node170 := by
  apply certify (s:=node170) [node167, node168] 40 _ check170
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done167
  · exact done168

def node171 : Stamp := (0x8d7ff, 0xa5866b5f9d985ea1ef75e560000000000000000000000, 0x9e5fd1425849c61ee6972b49210f51864530508f6f411, 0, [0x8d7ff, 0x7ffff, 0x7ffbd, 0x1ffff, 0x448f, 9397, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check171 : run [node169, node170] 40 node171 = true := by decide +kernel
theorem done171 : Closes node171 := by
  apply certify (s:=node171) [node169, node170] 40 _ check171
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done169
  · exact done170

def node172 : Stamp := (0x7ffff, 0x12b7742b6085045e4becc40000000000000000000, 0x11e877c3b5d44b872553efc964816ff265e52b3ef, 0, [0x7ffff, 0x7ffbd, 0x1ffff, 0x448f, 9397, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check172 : run [node171] 40 node172 = true := by decide +kernel
theorem done172 : Closes node172 := by
  apply certify (s:=node172) [node171] 40 _ check172
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done171

def node173 : Stamp := (0x7ffff, 0x25701d33b1f484dde0000000000000000000, 0x23d21b871233cf803479970d1a109a2fd71b, 0, [0x7ffff, 0x3ffdf, 0x1ffff, 0x448f, 9397, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check173 : run [node166] 40 node173 = true := by decide +kernel
theorem done173 : Closes node173 := by
  apply certify (s:=node173) [node166] 40 _ check173
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done166

def node174 : Stamp := (0xfff7f, 0x140d62c4164ab5c24ee0400000000000000000000, 0x132f9dff0651ce7822996efc19ee851074c93426d, 0, [0xfff7f, 0x7ffff, 0x22477, 0x1ffff, 9397, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check174 : run [] 40 node174 = true := by decide +kernel
theorem done174 : Closes node174 := by
  apply certify (s:=node174) [] 40 _ check174
  simp

def node175 : Stamp := (0x8d7ff, 0x162b7d8ab0fa1ebec3280000000000000000, 0x15364eef892505c64b80d3ba7039cb52ac13, 0, [0x8d7ff, 0x22477, 0x1ffff, 9397, 8191, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check175 : run [] 40 node175 = true := by decide +kernel
theorem done175 : Closes node175 := by
  apply certify (s:=node175) [] 40 _ check175
  simp

def node176 : Stamp := (0x7ffff, 0x140e03342fec3523f8000000000000000000, 0x133038b3cf7b874c156edbc9e5fa5342b413, 0, [0x7ffff, 0x22477, 0x1ffff, 9397, 8191, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check176 : run [node174] 40 node176 = true := by decide +kernel
theorem done176 : Closes node176 := by
  apply certify (s:=node176) [node174] 40 _ check176
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done174

def node177 : Stamp := (0x3ffdf, 0x4ae03a6763e909bbc00000000000000, 0x47a44002ac67f48d6784db0acf828e5, 0, [0x3ffdf, 0x1ffff, 0x448f, 9397, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check177 : run [node173, node172] 40 node177 = true := by decide +kernel
theorem done177 : Closes node177 := by
  apply certify (s:=node177) [node173, node172] 40 _ check177
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done173
  · exact done172

def node178 : Stamp := (0x22477, 0x140e03342fec3523f8000000000, 0x133044b1f937bec3cd15c00b413, 0, [0x22477, 9397, 8191, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check178 : run [] 40 node178 = true := by decide +kernel
theorem done178 : Closes node178 := by
  apply certify (s:=node178) [] 40 _ check178
  simp

def node179 : Stamp := (0x1ffff, 0x12b8a45efbf2220000000000000, 0x11e9a3c8324d9c23a2072f7dfbb, 0, [0x1ffff, 0x448f, 9397, 8191, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check179 : run [node177, node175, node176] 40 node179 = true := by decide +kernel
theorem done179 : Closes node179 := by
  apply certify (s:=node179) [node177, node175, node176] 40 _ check179
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done177
  · exact done175
  · exact done176

def node180 : Stamp := (0xffffd, 0x4d43c1a93ea9078a982e600000000000000000000, 0x49ed45880c34524ebbcfb027f011816672d6888bd, 0, [0xffffd, 0x8d7ff, 0x1ffff, 0x3ffd, 9397, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check180 : run [] 40 node180 = true := by decide +kernel
theorem done180 : Closes node180 := by
  apply certify (s:=node180) [] 40 _ check180
  simp

def node181 : Stamp := (0x1ffefd, 0x1f39fe3108ca41e4711c2631c902a3341d900000000000000000000000000, 0x1de0a51930c4b302715cff32494b213582d8b1d41a2bb890cf9d31092e6e9, 0, [0x1ffefd, 0x125a37, 0x1123ff, 0x8d7ff, 0x7ffff, 0x1ffff, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check181 : run [] 40 node181 = true := by decide +kernel
theorem done181 : Closes node181 := by
  apply certify (s:=node181) [] 40 _ check181
  simp

def node182 : Stamp := (0x92d1b7, 0x188532c79c99d5315ba4f23b0b039a0ea2970e843c82025e900000000000000000000000000000, 0x17760399ddbed40137493ce638886a1e1fbdb6891f20f7add32ec6b4c36ff60f537a4f780ae64d, 0, [0x92d1b7, 0x5ddfff, 0x3fffdf, 0x1ffefd, 0xffffd, 0x8d7ff, 1097])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check182 : run [] 40 node182 = true := by decide +kernel
theorem done182 : Closes node182 := by
  apply certify (s:=node182) [] 40 _ check182
  simp

def node183 : Stamp := (0x3fffdf, 0x7497d794d36a97d1af2b399e571f2749561af31110000000000000000000000000, 0x6f8e60ecff28081814dddf4ff4149504e0a1263747ab9de65b57c848e9f151e7e5, 0, [0x3fffdf, 0x1ffefd, 0x125a37, 0xffffd, 0x8d7ff, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check183 : run [node182] 40 node183 = true := by decide +kernel
theorem done183 : Closes node183 := by
  apply certify (s:=node183) [node182] 40 _ check183
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done182

def node184 : Stamp := (0x1ffefd, 0x1d2604783716c17fcc8ab4acf01e41e176777800000000000000000000000, 0x1be3a69ca1b2c56633002a2012bdaeeb065978d3f4383166904ed47ae00bb, 0, [0x1ffefd, 0x125a37, 0xffffd, 0x8d7ff, 0x1ffff, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check184 : run [node183] 40 node184 = true := by decide +kernel
theorem done184 : Closes node184 := by
  apply certify (s:=node184) [node183] 40 _ check184
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done183

def node185 : Stamp := (0x1123ff, 0xd9d1528afa7e96e6db4115023654be0000000000000000000000000, 0xd0686654f55ed2f56e9245ed59d7cf91530b4ca5868f605733ec2df, 0, [0x1123ff, 0xffffd, 0xfff7f, 0x8d7ff, 0x24b47, 0x1ffff, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check185 : run [] 40 node185 = true := by decide +kernel
theorem done185 : Closes node185 := by
  apply certify (s:=node185) [] 40 _ check185
  simp

def node186 : Stamp := (0xffffd, 0xcb52ada9a2a63d0cb375ecdf4b380000000000000000000000, 0xc28a1a20c13a743f8df75c75705c8d80af6290c955479ae121, 0, [0xffffd, 0xfff7f, 0x8d7ff, 0x24b47, 0x1ffff, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check186 : run [node185, node184] 40 node186 = true := by decide +kernel
theorem done186 : Closes node186 := by
  apply certify (s:=node186) [node185, node184] 40 _ check186
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done185
  · exact done184

def node187 : Stamp := (0x1123ff, 0xd9d16dc528373bedc2becd5a10000000000000000000000000, 0xd0688d688fe26defe32f408635f0f9ae81dc04fec77f25bf0b, 0, [0x1123ff, 0xfff7f, 0x8d7ff, 0x7ffff, 0x24b47, 0x1ffff, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check187 : run [node181] 40 node187 = true := by decide +kernel
theorem done187 : Closes node187 := by
  apply certify (s:=node187) [node181] 40 _ check187
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done181

def node188 : Stamp := (0xfff7f, 0xcb52c713fb88bc7dcb05a640000000000000000000000, 0xc28a3e9aacf774adf3d7fa2def452a5da75420291b4f5, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 0x24b47, 0x1ffff, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check188 : run [node186, node187] 40 node188 = true := by decide +kernel
theorem done188 : Closes node188 := by
  apply certify (s:=node188) [node186, node187] 40 _ check188
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done186
  · exact done187

def node189 : Stamp := (0x8d7ff, 0xcb5921dd0a7110064b3800000000000000000000, 0xc2905f46ad21488a4cb3049144185f62285b858b, 0, [0x8d7ff, 0x7ffff, 0x24b47, 0x1ffff, 8191, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check189 : run [node188] 40 node189 = true := by decide +kernel
theorem done189 : Closes node189 := by
  apply certify (s:=node189) [node188] 40 _ check189
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done188

def node190 : Stamp := (0x125a37, 0x697bbf6ba76b08d943b61bc3d00000000000000000000, 0x64ed2a9834cae99d0a1678e1c744642fe9d7a3841e27d, 0, [0x125a37, 0x7ffff, 0x3ffdf, 0x1ffff, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check190 : run [] 40 node190 = true := by decide +kernel
theorem done190 : Closes node190 := by
  apply certify (s:=node190) [] 40 _ check190
  simp

def node191 : Stamp := (0x8d7ff, 0x65a96389fdc45e3ee582d3200000000000000000, 0x6145193870b42832602551ead97251fad4f836eb, 0, [0x8d7ff, 0x3ffdf, 0x24b47, 0x1ffff, 1097, 751])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check191 : run [] 40 node191 = true := by decide +kernel
theorem done191 : Closes node191 := by
  apply certify (s:=node191) [] 40 _ check191
  simp

def node192 : Stamp := (0x7ffff, 0x5bf666b4e92ca87a06cb60000000000000000000, 0x57fd5f09799af1ce733280b8fca68639500e7eeb, 0, [0x7ffff, 0x3ffdf, 0x24b47, 0x1ffff, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check192 : run [node190] 40 node192 = true := by decide +kernel
theorem done192 : Closes node192 := by
  apply certify (s:=node192) [node190] 40 _ check192
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done190

def node193 : Stamp := (0x7ffff, 0x16fe519fc7496469a5000000000000000000, 0x16000d42cbcdcdd57eedf75977cbbddf3275, 0, [0x7ffff, 0x24b47, 0x1ffff, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check193 : run [node189] 40 node193 = true := by decide +kernel
theorem done193 : Closes node193 := by
  apply certify (s:=node193) [node189] 40 _ check193
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done189

def node194 : Stamp := (0x24b47, 0x2dfca33f8e92c8d34a0000000000000, 0x2c0020059b9c4f1e87bfbfaae78cd8b, 0, [0x24b47, 0x1ffff, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check194 : run [node193, node191, node192] 40 node194 = true := by decide +kernel
theorem done194 : Closes node194 := by
  apply certify (s:=node194) [node193, node191, node192] 40 _ check194
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done193
  · exact done191
  · exact done192

def node195 : Stamp := (0x24b47, 0x16fe519fc7496469a5000000000, 0x16001b02db4f95370e7b6713275, 0, [0x24b47, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check195 : run [] 40 node195 = true := by decide +kernel
theorem done195 : Closes node195 := by
  apply certify (s:=node195) [] 40 _ check195
  simp

def node196 : Stamp := (0x1ffff, 0x140bc667b05eb74000000000000, 0x132e24bb46f172c41f1e945c59d, 0, [0x1ffff, 0x4969, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check196 : run [node194] 40 node196 = true := by decide +kernel
theorem done196 : Closes node196 := by
  apply certify (s:=node196) [node194] 40 _ check196
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done194

def node197 : Stamp := (0x4969, 0xa05e333d82f5ba00000000, 0x99717292f0d50e8b803a63, 0, [0x4969, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check197 : run [node195, node196] 40 node197 = true := by decide +kernel
theorem done197 : Closes node197 := by
  apply certify (s:=node197) [node195, node196] 40 _ check197
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done195
  · exact done196

def node198 : Stamp := (9397, 0x22f36e23e8900000000, 0x2171875a03f7e4c3feb, 0, [9397, 8191, 1097, 751, 283])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check198 : run [node197, node180, node178, node179] 40 node198 = true := by decide +kernel
theorem done198 : Closes node198 := by
  apply certify (s:=node198) [node197, node180, node178, node179] 40 _ check198
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done197
  · exact done180
  · exact done178
  · exact done179

def node199 : Stamp := (0x3ffd, 0x3cec986201500000000, 0x3a4c97d9494ee71bda3, 0, [0x3ffd, 1097, 751, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check199 : run [] 40 node199 = true := by decide +kernel
theorem done199 : Closes node199 := by
  apply certify (s:=node199) [] 40 _ check199
  simp

def node200 : Stamp := (0x1123ff, 0xd3a9601786ef035570bc4f8000000000000000000000000, 0xca84865e7ebbbbacddc2b5da1d2800befa9a8c2ac067dbb, 0, [0x1123ff, 0xffffd, 0xfff7f, 0x8d7ff, 0x1ffff, 6007, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check200 : run [] 40 node200 = true := by decide +kernel
theorem done200 : Closes node200 := by
  apply certify (s:=node200) [] 40 _ check200
  simp

def node201 : Stamp := (0x1b2197, 0x14f07e9db16ba5b70e2051c4500000000000000000000000, 0x1408eb31b820a7537f061e5ba4d9d45918bf30d666b5e7b3, 0, [0x1b2197, 0xffffd, 0xfff7f, 0x8d7ff, 0x1ffff, 1097, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check201 : run [] 40 node201 = true := by decide +kernel
theorem done201 : Closes node201 := by
  apply certify (s:=node201) [] 40 _ check201
  simp

def node202 : Stamp := (0x1123ff, 0xd3a97a8cb6409a1d84000000000000000000000000, 0xca84ac575f0c1d7f234a8c78177e8526b391cdd617, 0, [0x1123ff, 0xfff7f, 0x8d7ff, 0x7ffff, 0x1ffff, 6007, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check202 : run [] 40 node202 = true := by decide +kernel
theorem done202 : Closes node202 := by
  apply certify (s:=node202) [] 40 _ check202
  simp

def node203 : Stamp := (0xfff7f, 0xc593b3094c8ba590000000000000000000000, 0xbd0ab4c4ff27d668aa88d5e15494fb81fede9, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 0x1ffff, 6007, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check203 : run [node202, node200, node201] 40 node203 = true := by decide +kernel
theorem done203 : Closes node203 := by
  apply certify (s:=node203) [node202, node200, node201] 40 _ check203
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done202
  · exact done200
  · exact done201

def node204 : Stamp := (0x9e8cf, 0x7a61cde7c89b9df6000000000000000000000, 0x75185ebaf672324be903dd657af3a34bc6c19, 0, [0x9e8cf, 0x8d7ff, 0x7ffff, 0x1ffff, 8191, 6007, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check204 : run [] 40 node204 = true := by decide +kernel
theorem done204 : Closes node204 := by
  apply certify (s:=node204) [] 40 _ check204
  simp

def node205 : Stamp := (0xffffd, 0x16573f9607ef17f89940000000000000000000, 0x15602fcbe4878d777db74271dbb1d1ca9d91bb, 0, [0xffffd, 0xfff7f, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check205 : run [] 40 node205 = true := by decide +kernel
theorem done205 : Closes node205 := by
  apply certify (s:=node205) [] 40 _ check205
  simp

def node206 : Stamp := (0xfff7f, 0x16574260f03b360000000000000000000, 0x156033cdee3e2a23259dd97f7479b7a17, 0, [0xfff7f, 0x7ffff, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check206 : run [node205] 40 node206 = true := by decide +kernel
theorem done206 : Closes node206 := by
  apply certify (s:=node206) [node205] 40 _ check206
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done205

def node207 : Stamp := (0x8d7ff, 0xc599dfd84b4e00000000000000000000, 0xbd10a91b52942032ee2375df3aecc697, 0, [0x8d7ff, 0x7ffff, 0x1ffff, 8191, 6007, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check207 : run [node203, node204] 40 node207 = true := by decide +kernel
theorem done207 : Closes node207 := by
  apply certify (s:=node207) [node203, node204] 40 _ check207
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done203
  · exact done204

def node208 : Stamp := (0xfff7f, 0x53c204ef064c77a5c7760000000000000000000000, 0x5023b2f1133fed0ad5bbb325c6778a850c29ece4ed, 0, [0xfff7f, 0x8d7ff, 0x7ffff, 0x6c865, 0x1ffff, 1097, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check208 : run [] 40 node208 = true := by decide +kernel
theorem done208 : Closes node208 := by
  apply certify (s:=node208) [] 40 _ check208
  simp

def node209 : Stamp := (0xfff7f, 0x9788a0e5cfb13dc7840000000000000000000, 0x90fcce40e7d48c44f6f4422f1d22594432313, 0, [0xfff7f, 0x7ffff, 0x6c865, 0x1ffff, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check209 : run [] 40 node209 = true := by decide +kernel
theorem done209 : Closes node209 := by
  apply certify (s:=node209) [] 40 _ check209
  simp

def node210 : Stamp := (0x7ffff, 0x978d5d50ba370f800000000000000000, 0x91015f5bf8aa112021074c79f5b9a66d, 0, [0x7ffff, 0x6c865, 0x1ffff, 8191, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check210 : run [node209, node208] 40 node210 = true := by decide +kernel
theorem done210 : Closes node210 := by
  apply certify (s:=node210) [node209, node208] 40 _ check210
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done209
  · exact done208

def node211 : Stamp := (0x3fffdf, 0x17eeeee4dbed41ebc8b340000000000000000000000, 0x16e63e0f49dfbd9d639335b22b1f4837e566c8af457, 0, [0x3fffdf, 0x1123ff, 0x7ffff, 0x3ffdf, 6007, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check211 : run [] 40 node211 = true := by decide +kernel
theorem done211 : Closes node211 := by
  apply certify (s:=node211) [] 40 _ check211
  simp

def node212 : Stamp := (0x33e119, 0x13669dca9bc885e04a945c000000000000000000000, 0x12900d6a93c6eebe01d6d42b071c500940cb004a061, 0, [0x33e119, 0x1123ff, 0x7ffff, 0x3ffdf, 0x1ffff, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check212 : run [] 40 node212 = true := by decide +kernel
theorem done212 : Closes node212 := by
  apply certify (s:=node212) [] 40 _ check212
  simp

def node213 : Stamp := (0xd90cb7f, 0x2268bfd03216b49b8988fe8f82d8f440000000000000000000000000, 0x20ec328d18005fb051e5549a6a0b7f3b65f9ac8b375b92e2ff513ded, 0, [0xd90cb7f, 0x448ffff, 0xffffd, 0x3ffdf, 0x1ffff, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check213 : run [] 40 node213 = true := by decide +kernel
theorem done213 : Closes node213 := by
  apply certify (s:=node213) [] 40 _ check213
  simp

def node214 : Stamp := (0xd90cb7f, 0x201e81da072bbd51264115f9f20f965b800000000000000000000000, 0x1ebb4830f5077497956b7be3a6a6b9c6683c4fa1ab48cc42746217ed, 0, [0xd90cb7f, 0x3fffdff, 0xffffd, 0x3ffdf, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check214 : run [] 40 node214 = true := by decide +kernel
theorem done214 : Closes node214 := by
  apply certify (s:=node214) [] 40 _ check214
  simp

def node215 : Stamp := (0x118c9fff, 0x233ac7b651bca87278189b7105b28f9a000000000000000000000000, 0x21b5279623b4bc00d6ee22e47788421972ab7268894a333a22e4fa0d, 0, [0x118c9fff, 0x36432df, 0xffffd, 0x3ffdf, 0x1ffff, 1097])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check215 : run [] 40 node215 = true := by decide +kernel
theorem done215 : Closes node215 := by
  apply certify (s:=node215) [] 40 _ check215
  simp

def node216 : Stamp := (0x3fffdff, 0x25e2108c1d268981c69798571e10000000000000000000000, 0x243f17d1b4863380958b878ccedbc6e4ec481d2d1bf79c293, 0, [0x3fffdff, 0x1b2197, 0xffffd, 0x3ffdf, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check216 : run [node214] 40 node216 = true := by decide +kernel
theorem done216 : Closes node216 := by
  apply certify (s:=node216) [node214] 40 _ check216
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done214

def node217 : Stamp := (0x448ffff, 0x28958284db7cf68dc246c816b800000000000000000000000, 0x26d4aaaf62612d488d9772c054f5e92f39407075098559c93, 0, [0x448ffff, 0x1b2197, 0xffffd, 0x3ffdf, 0x1ffff, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check217 : run [node213] 40 node217 = true := by decide +kernel
theorem done217 : Closes node217 := by
  apply certify (s:=node217) [node213] 40 _ check217
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done213

def node218 : Stamp := (0x891fffd, 0x14c896d094ab1d3ce413d184a84139340440e491fdc0000000000000000000000000, 0x13e2bb3679adc2a904fe4032198efbce241e8d437cb9b7311135ad7e1b35929281d1, 0, [0x891fffd, 0x1fffef7, 0x33e119, 0xffffd, 0x3ffdf, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check218 : run [] 40 node218 = true := by decide +kernel
theorem done218 : Closes node218 := by
  apply certify (s:=node218) [] 40 _ check218
  simp

def node219 : Stamp := (0x1fffef7, 0x90e040b02b113f6a6bae0ed44952b2b82000000000000000000000, 0x8a9dfb8972e11cb1413ca70f7969f914bf89ccd94738c65930809b, 0, [0x1fffef7, 0x33e119, 0xffffd, 0x3ffdf, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check219 : run [node218] 40 node219 = true := by decide +kernel
theorem done219 : Closes node219 := by
  apply certify (s:=node219) [node218] 40 _ check219
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done218

def node220 : Stamp := (0xcf8461, 0x5f32dfb34d6650916edee4ba1cb0a6873480000000000000000000, 0x5b1603ed2d60537ba4e9dd0b30ac52a2313f9813d0fadffff2b8d3, 0, [0xcf8461, 0xffffd, 0x3ffdf, 0x1ffff, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check220 : run [] 40 node220 = true := by decide +kernel
theorem done220 : Closes node220 := by
  apply certify (s:=node220) [] 40 _ check220
  simp

def node221 : Stamp := (0x127f675, 0x715102ead47d4a4a985eb476ef4b17fa0000000000000000000000, 0x6c6bc7508b38e7351d8b76ee496cf8faf7db62f09e6a1952d6d137, 0, [0x127f675, 0x46327f, 0x3fffdf, 0xffffd, 6007, 1097])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check221 : run [] 40 node221 = true := by decide +kernel
theorem done221 : Closes node221 := by
  apply certify (s:=node221) [] 40 _ check221
  simp

def node222 : Stamp := (0x46327f, 0x6204088ef7768963bd5a0e72270000000000000000000000, 0x5dc8056b897775a99ce1cb498ab7294966cb1e2dcf0eeb7b, 0, [0x46327f, 0x3fffdf, 0xffffd, 0x3ffdf, 6007, 1097, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check222 : run [node221] 40 node222 = true := by decide +kernel
theorem done222 : Closes node222 := by
  apply certify (s:=node222) [node221] 40 _ check222
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done221

def node223 : Stamp := (0x33e119, 0x121c1a7a8b9b5ee381d6c3420000000000000000000, 0x1153d158438804e7b1033466a195bc23c108a29cd23, 0, [0x33e119, 0xffffd, 0x3ffdf, 0x1ffff, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check223 : run [node219, node220] 40 node223 = true := by decide +kernel
theorem done223 : Closes node223 := by
  apply certify (s:=node223) [node219, node220] 40 _ check223
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done219
  · exact done220

def node224 : Stamp := (0x1b2197, 0x97888df4bb9483d15c470f80000000000000000000, 0x90fca7e965377af761888ccfe3fa4189d075bf636d, 0, [0x1b2197, 0xffffd, 0x3ffdf, 0x1ffff, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check224 : run [node216, node217, node215] 40 node224 = true := by decide +kernel
theorem done224 : Closes node224 := by
  apply certify (s:=node224) [node216, node217, node215] 40 _ check224
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done216
  · exact done217
  · exact done215

def node225 : Stamp := (0x3fffdf, 0x1657346a682414010d43b3600000000000000000000, 0x156020c424abe13f68dfb6cc78dce82351c9dea9105, 0, [0x3fffdf, 0xffffd, 0x3ffdf, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check225 : run [node222] 40 node225 = true := by decide +kernel
theorem done225 : Closes node225 := by
  apply certify (s:=node225) [node222] 40 _ check225
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done222

def node226 : Stamp := (0x22036f, 0xbdf8e7350545bde2680000000000000000000, 0xb5c3ef950af58f7095a7c36f004c88dd50799, 0, [0x22036f, 0x7ffff, 0x3ffdf, 0x1ffff, 6007, 283, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check226 : run [] 40 node226 = true := by decide +kernel
theorem done226 : Closes node226 := by
  apply certify (s:=node226) [] 40 _ check226
  simp

def node227 : Stamp := (0x1123ff, 0x5fbbeb71656dba66000000000000000000000, 0x5b9927781fd8e6e165590f0a983e975fdba89, 0, [0x1123ff, 0x7ffff, 0x3ffdf, 0x1ffff, 6007, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check227 : run [node211, node212] 40 node227 = true := by decide +kernel
theorem done227 : Closes node227 := by
  apply certify (s:=node227) [node211, node212] 40 _ check227
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done211
  · exact done212

def node228 : Stamp := (0xffffd, 0x595cfe581fbc5fe2650000000000000000000, 0x5580af26ecff97316d7457a1e0a318615fb9b, 0, [0xffffd, 0x3ffdf, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check228 : run [node223, node224, node225] 40 node228 = true := by decide +kernel
theorem done228 : Closes node228 := by
  apply certify (s:=node228) [node223, node224, node225] 40 _ check228
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done223
  · exact done224
  · exact done225

def node229 : Stamp := (0x8d7ff, 0x62c9d984a645d2c80000000000000000, 0x5e8554799a488ebf8417952049e19977, 0, [0x8d7ff, 0x3ffdf, 0x1ffff, 6007, 1097, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check229 : run [] 40 node229 = true := by decide +kernel
theorem done229 : Closes node229 := by
  apply certify (s:=node229) [] 40 _ check229
  simp

def node230 : Stamp := (0x7ffbd, 0x595a2844326de05e0a00000000000000, 0x557dfdc88f674f327099ba485e4a6225, 0, [0x7ffbd, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check230 : run [] 40 node230 = true := by decide +kernel
theorem done230 : Closes node230 := by
  apply certify (s:=node230) [] 40 _ check230
  simp

def node231 : Stamp := (0x7ffff, 0x595d0983c0ecd8000000000000000000, 0x5580bf2f10d86a5a016537e4db1e0177, 0, [0x7ffff, 0x3ffdf, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check231 : run [node226, node227, node228] 40 node231 = true := by decide +kernel
theorem done231 : Closes node231 := by
  apply certify (s:=node231) [node226, node227, node228] 40 _ check231
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done226
  · exact done227
  · exact done228

def node232 : Stamp := (0x7ffff, 0x1657f52099400000000000000000, 0x1560e02afd98c6c2e821490bd169, 0, [0x7ffff, 0x1ffff, 8191, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check232 : run [node206, node207] 40 node232 = true := by decide +kernel
theorem done232 : Closes node232 := by
  apply certify (s:=node232) [node206, node207] 40 _ check232
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done206
  · exact done207

def node233 : Stamp := (0x3ffdf, 0xb2ba130781d9b00000000000000, 0xab0193be54289f3916b1929fe89, 0, [0x3ffdf, 0x1ffff, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check233 : run [node229, node230, node231] 40 node233 = true := by decide +kernel
theorem done233 : Closes node233 := by
  apply certify (s:=node233) [node229, node230, node231] 40 _ check233
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done229
  · exact done230
  · exact done231

def node234 : Stamp := (0x6c865, 0x12f1abaa1746e1f0000000000000, 0x12202e2f84db32bf6a78d6de5993, 0, [0x6c865, 0x1ffff, 8191, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check234 : run [node210] 40 node234 = true := by decide +kernel
theorem done234 : Closes node234 := by
  apply certify (s:=node234) [node210] 40 _ check234
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done210

def node235 : Stamp := (0x6c865, 0x25e2283973ec4f71e10000000000, 0x243f436bb15c2e0c26a164438bf3, 0, [0x6c865, 0x3ffdf, 1097, 283, 127])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check235 : run [] 40 node235 = true := by decide +kernel
theorem done235 : Closes node235 := by
  apply certify (s:=node235) [] 40 _ check235
  simp

def node236 : Stamp := (0x1ffff, 0x2cafea41328000000000000, 0x2ac1c5ae33e75402bac2e97, 0, [0x1ffff, 8191, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check236 : run [node232, node233, node234] 40 node236 = true := by decide +kernel
theorem done236 : Closes node236 := by
  apply certify (s:=node236) [node232, node233, node234] 40 _ check236
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done232
  · exact done233
  · exact done234

def node237 : Stamp := (0x3ffdf, 0x595d0983c0ecd8000000000, 0x5580f49fa46421ce9c40177, 0, [0x3ffdf, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check237 : run [node235] 40 node237 = true := by decide +kernel
theorem done237 : Closes node237 := by
  apply certify (s:=node237) [node235] 40 _ check237
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done235

def node238 : Stamp := (0x7ffff, 0xb2bfa904ca0000000000000, 0xab0756db983402314222e97, 0, [0x7ffff, 8191, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check238 : run [] 40 node238 = true := by decide +kernel
theorem done238 : Closes node238 := by
  apply certify (s:=node238) [] 40 _ check238
  simp

def node239 : Stamp := (8191, 0x1657f52099400000000, 0x1560ed8790b7725d169, 0, [8191, 6007, 1097, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check239 : run [node236, node237, node238] 40 node239 = true := by decide +kernel
theorem done239 : Closes node239 := by
  apply certify (s:=node239) [node236, node237, node238] 40 _ check239
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done236
  · exact done237
  · exact done238

def node240 : Stamp := (1151, 0x7fdb47000000, 0x7a6013bfe7a7, 0, [1151, 751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check240 : run [node159, node160, node158, node157, node5] 40 node240 = true := by decide +kernel
theorem done240 : Closes node240 := by
  apply certify (s:=node240) [node159, node160, node158, node157, node5] 40 _ check240
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact done159
  · exact done160
  · exact done158
  · exact done157
  · exact done5

def node241 : Stamp := (1097, 0x79dcffac0000, 0x74a24c34c9e1, 0, [1097, 751, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check241 : run [node239, node198, node199] 40 node241 = true := by decide +kernel
theorem done241 : Closes node241 := by
  apply certify (s:=node241) [node239, node198, node199] 40 _ check241
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done239
  · exact done198
  · exact done199

def node242 : Stamp := (1951, 0xd8a554c00000, 0xcf6e96778dc7, 2, [1951, 751, 283, 127, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check242 : run [node164, node165] 40 node242 = true := by decide +kernel
theorem done242 : Closes node242 := by
  apply certify (s:=node242) [node164, node165] 40 _ check242
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done164
  · exact done165

def node243 : Stamp := (8191, 0x24e03a0000000, 0x234bc0f1673df, 2, [8191, 487, 283, 127, 37, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check243 : run [] 40 node243 = true := by decide +kernel
theorem done243 : Closes node243 := by
  apply certify (s:=node243) [] 40 _ check243
  simp

def node244 : Stamp := (2663, 0xbfdeadc80000, 0xb79a3ed98b47, 0, [2663, 487, 283, 127, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check244 : run [] 40 node244 = true := by decide +kernel
theorem done244 : Closes node244 := by
  apply certify (s:=node244) [] 40 _ check244
  simp

def node245 : Stamp := (751, 0x1c699e0000, 0x1b37d7e8d9, 2, [751, 283, 127, 61, 37])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check245 : run [node240, node241, node242] 40 node245 = true := by decide +kernel
theorem done245 : Closes node245 := by
  apply certify (s:=node245) [node240, node241, node242] 40 _ check245
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done240
  · exact done241
  · exact done242

def node246 : Stamp := (283, 0x9ac2000, 0x94730b7, 2, [283, 127, 61, 37, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check246 : run [node245, node243, node244] 40 node246 = true := by decide +kernel
theorem done246 : Closes node246 := by
  apply certify (s:=node246) [node245, node243, node244] 40 _ check246
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done245
  · exact done243
  · exact done244

def node247 : Stamp := (0x3ffdf, 0x754e4993fd2a8dc4000000000000, 0x703d24f818a154958f682de2ee2f, 0, [0x3ffdf, 0x224ef, 0x1ffff, 0x50fb, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check247 : run [] 40 node247 = true := by decide +kernel
theorem done247 : Closes node247 := by
  apply certify (s:=node247) [] 40 _ check247
  simp

def node248 : Stamp := (0x1ffff, 0xdad9fe3820000000000, 0xd1669092034c142895f, 0, [0x1ffff, 0x50fb, 8783, 8191, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check248 : run [node247] 40 node248 = true := by decide +kernel
theorem done248 : Closes node248 := by
  apply certify (s:=node248) [node247] 40 _ check248
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done247

def node249 : Stamp := (0x224eff, 0x970d103f1c57f6207e39000000000000000000000000, 0x90868054a24d98e4fddaa860567276d9e88e19a48855, 0, [0x224eff, 0x11bfff, 0xffffd, 0xbbfff, 0x1ffff, 0x3ffd, 73])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check249 : run [] 40 node249 = true := by decide +kernel
theorem done249 : Closes node249 := by
  apply certify (s:=node249) [] 40 _ check249
  simp

def node250 : Stamp := (0xbbfff, 0x3f7f9b3745e000000000000000000, 0x3cc15fe55af975e2893720211d439, 0, [0xbbfff, 0x7ffff, 0x1ffff, 0x3ffd, 8783, 73, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check250 : run [node249] 40 node250 = true := by decide +kernel
theorem done250 : Closes node250 := by
  apply certify (s:=node250) [node249] 40 _ check250
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done249

def node251 : Stamp := (0x7ffff, 0x1b5a64ed05c7e0000000000000000, 0x1a2be2425a58f2e069c9c1d341279, 0, [0x7ffff, 0x50fbf, 0x1ffff, 0x3ffd, 8783, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check251 : run [] 40 node251 = true := by decide +kernel
theorem done251 : Closes node251 := by
  apply certify (s:=node251) [] 40 _ check251
  simp

def node252 : Stamp := (0x50fbf, 0x36b4c9da0b8fc00000000000, 0x3457cb0fae13db834f03ed87, 0, [0x50fbf, 0x1ffff, 0x3ffd, 8783, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check252 : run [node251] 40 node252 = true := by decide +kernel
theorem done252 : Closes node252 := by
  apply certify (s:=node252) [node251] 40 _ check252
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done251

def node253 : Stamp := (0x224ef, 0xb9686cc94e278000000, 0xb1662949d0c8da49ac9, 0, [0x224ef, 0x3ffd, 73, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check253 : run [] 40 node253 = true := by decide +kernel
theorem done253 : Closes node253 := by
  apply certify (s:=node253) [] 40 _ check253
  simp

def node254 : Stamp := (0x1ffff, 0xacee966010000000000, 0xa576432977db1779439, 0, [0x1ffff, 0x3ffd, 8783, 73, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check254 : run [node252, node250] 40 node254 = true := by decide +kernel
theorem done254 : Closes node254 := by
  apply certify (s:=node254) [node252, node250] 40 _ check254
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done252
  · exact done250

def node255 : Stamp := (0x3ffd, 0x56774b300800000, 0x52bb4af26166bc7, 0, [0x3ffd, 8783, 73, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check255 : run [node253, node254] 40 node255 = true := by decide +kernel
theorem done255 : Closes node255 := by
  apply certify (s:=node255) [node253, node254] 40 _ check255
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done253
  · exact done254

def node256 : Stamp := (0xfff7f, 0xd2674dafe13dae5800000000000000000, 0xc9505cfee1c01477189f2ebb3bf457e71, 0, [0xfff7f, 0x7ffff, 0x27eef, 0x1ffff, 0x359b, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check256 : run [] 40 node256 = true := by decide +kernel
theorem done256 : Closes node256 := by
  apply certify (s:=node256) [] 40 _ check256
  simp

def node257 : Stamp := (0x27eef, 0x1a4dbc23dd46a00000000000, 0x192ad9ae992058e5c49a85f1, 0, [0x27eef, 0x1ffff, 0x359b, 8191, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check257 : run [node256] 40 node257 = true := by decide +kernel
theorem done257 : Closes node257 := by
  apply certify (s:=node257) [node256] 40 _ check257
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done256

def node258 : Stamp := (0x1ffff, 0xa89f918360000000000, 0xa157104d951a395491f, 0, [0x1ffff, 0x359b, 0x27ef, 8191, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check258 : run [node257] 40 node258 = true := by decide +kernel
theorem done258 : Closes node258 := by
  apply certify (s:=node258) [node257] 40 _ check258
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done257

def node259 : Stamp := (0x4fddd, 0x1658973c8121262c78b00000000000000, 0x15617bc323c1ce9ad1de9c6108881e465, 0, [0x4fddd, 0x247ff, 0x1ffff, 0x3ffd, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check259 : run [] 40 node259 = true := by decide +kernel
theorem done259 : Closes node259 := by
  apply certify (s:=node259) [] 40 _ check259
  simp

def node260 : Stamp := (0x247ff, 0x1cb2c637a158000000000000, 0x1b757c92a2add6e52dca4667, 0, [0x247ff, 0x1ffff, 0x3ffd, 0x27ef, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check260 : run [node259] 40 node260 = true := by decide +kernel
theorem done260 : Closes node260 := by
  apply certify (s:=node260) [node259] 40 _ check260
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done259

def node261 : Stamp := (0x1ffff, 0xc9480f8d30000000000, 0xc09707c86a5dbdac199, 0, [0x1ffff, 0x3ffd, 0x27ef, 73, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check261 : run [node260] 40 node261 = true := by decide +kernel
theorem done261 : Closes node261 := by
  apply certify (s:=node261) [node260] 40 _ check261
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done260

def node262 : Stamp := (0x3ffd, 0x64a407c69800000, 0x604bb40a0f33e67, 0, [0x3ffd, 0x27ef, 73, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check262 : run [node261] 40 node262 = true := by decide +kernel
theorem done262 : Closes node262 := by
  apply certify (s:=node262) [node261] 40 _ check262
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done261

def node263 : Stamp := (0x359b, 0x544fc8c1b000000, 0x50abb07ca2cb6e1, 0, [0x359b, 0x27ef, 8191, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check263 : run [node258] 40 node263 = true := by decide +kernel
theorem done263 : Closes node263 := by
  apply certify (s:=node263) [node258] 40 _ check263
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done258

def node264 : Stamp := (0x64cac9, 0x9d75ba16af67ac3590cf1601186ff3cc0000000000000000000000, 0x96a84921cfa80b3caac547aba7530607e1ab40dbd770cc5fcc29f9, 0, [0x64cac9, 0x3fffdf, 0x11bfff, 0xffffd, 0x3ffd, 9343])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check264 : run [] 40 node264 = true := by decide +kernel
theorem done264 : Closes node264 := by
  apply certify (s:=node264) [] 40 _ check264
  simp

def node265 : Stamp := (0x3fffdf, 0x18fede35b14d569ea7b6d3e7eee0000000000000000000000, 0x17ea6d9b0bb9a3e093f66618d8ce5a6e614aece8e5971cdb1, 2, [0x3fffdf, 0x11bfff, 0xffffd, 0x5997d, 0x3ffd, 9343])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check265 : run [node264] 40 node265 = true := by decide +kernel
theorem done265 : Closes node265 := by
  apply certify (s:=node265) [node264] 40 _ check265
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done264

def node266 : Stamp := (0x5997d, 0xb44063bf38dc3d44000000000000, 0xac77104941abcb849ff8b6ceb3db, 2, [0x5997d, 0x1ffff, 0x3ffd, 9343, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check266 : run [node265] 40 node266 = true := by decide +kernel
theorem done266 : Closes node266 := by
  apply certify (s:=node266) [node265] 40 _ check266
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done265

def node267 : Stamp := (0x47fff, 0x33bce38bf400000000000000, 0x3180cd64dc257448931faf77, 0, [0x47fff, 0x1ffff, 0x3ffd, 9343, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check267 : run [] 40 node267 = true := by decide +kernel
theorem done267 : Closes node267 := by
  apply certify (s:=node267) [] 40 _ check267
  simp

def node268 : Stamp := (0x2ccbf, 0x2030b076afde000000000000, 0x1eccbba2ae945ff20692c237, 2, [0x2ccbf, 0x1ffff, 0x3ffd, 9343, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check268 : run [node266] 40 node268 = true := by decide +kernel
theorem done268 : Closes node268 := by
  apply certify (s:=node268) [node266] 40 _ check268
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done266

def node269 : Stamp := (0x7ffff, 0x5bfa78154000000000000000, 0x580175b373e245c76cff2f77, 2, [0x7ffff, 0x1ffff, 0x3ffd, 9343, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check269 : run [] 40 node269 = true := by decide +kernel
theorem done269 : Closes node269 := by
  apply certify (s:=node269) [] 40 _ check269
  simp

def node270 : Stamp := (0x43abf, 0x30a0b36c7c0e000000000000, 0x2e870062c922133c20b6a037, 2, [0x43abf, 0x1ffff, 0x3ffd, 9343, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check270 : run [] 40 node270 = true := by decide +kernel
theorem done270 : Closes node270 := by
  apply certify (s:=node270) [] 40 _ check270
  simp

def node271 : Stamp := (0x79fff, 0x315008e16490000000000000, 0x2f2eb5b6dda2630eb453ef77, 0, [0x79fff, 0x11fff, 0x3ffd, 9343, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check271 : run [] 40 node271 = true := by decide +kernel
theorem done271 : Closes node271 := by
  apply certify (s:=node271) [] 40 _ check271
  simp

def node272 : Stamp := (0x79ffff, 0x2130e8094ab9ad0cb7800000000000000000000000000, 0x1fc1d3c91a50da019dcd997a47c1f90866c7f1d46ac37, 0, [0x79ffff, 0x69bfbf, 0x11bfff, 0x7ffff, 0x1ffff, 0x3ffd, 9343])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check272 : run [] 40 node272 = true := by decide +kernel
theorem done272 : Closes node272 := by
  apply certify (s:=node272) [] 40 _ check272
  simp

def node273 : Stamp := (0x3fffdf, 0x2a267e0e6b68658360000000000000000000000, 0x285453c7abe7816c58af02e2dd62bb8dec4e2a9, 0, [0x3fffdf, 0x11bfff, 0x7ffff, 0x1a6ff, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check273 : run [] 40 node273 = true := by decide +kernel
theorem done273 : Closes node273 := by
  apply certify (s:=node273) [] 40 _ check273
  simp

def node274 : Stamp := (0x79ffff, 0x486d83fd5a121e8990000000000000000000000, 0x454c7ec466c50be70fbbac955ad41c944dd549b, 0, [0x79ffff, 0xffffd, 0x1ffff, 0x1a6ff, 0x3ffd, 9343, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check274 : run [] 40 node274 = true := by decide +kernel
theorem done274 : Closes node274 := by
  apply certify (s:=node274) [] 40 _ check274
  simp

def node275 : Stamp := (0xffffd, 0x97fac96bc1329c6800000000000000000, 0x9169f6362b808aa4dace4e8f06944ab65, 0, [0xffffd, 0x1ffff, 0x1a6ff, 0x3ffd, 9343, 71, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check275 : run [node274] 40 node275 = true := by decide +kernel
theorem done275 : Closes node275 := by
  apply certify (s:=node275) [node274] 40 _ check275
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done274

def node276 : Stamp := (0x7ffff, 0x97fadc6b1cc00000000000000000, 0x916a117a0ec76d6a3f523a6e7189, 0, [0x7ffff, 0x1ffff, 0x1a6ff, 0x3ffd, 9343, 71, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check276 : run [node275, node273, node272] 40 node276 = true := by decide +kernel
theorem done276 : Closes node276 := by
  apply certify (s:=node276) [node275, node273, node272] 40 _ check276
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done275
  · exact done273
  · exact done272

def node277 : Stamp := (0x1ffe7ff, 0x15124a071e1d353233baf0000000000000000000000000, 0x14293f622fd041448f69ab7cb909e280c46994befbb4c5, 0, [0x1ffe7ff, 0x11fffff, 0xffffd, 0x1ffff, 0x1a11f, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check277 : run [] 40 node277 = true := by decide +kernel
theorem done277 : Closes node277 := by
  apply certify (s:=node277) [] 40 _ check277
  simp

def node278 : Stamp := (0x11fffc9, 0xa89a17d69fee7b9398f75e00000000000000000, 0xa1516cf5638b05f83667448d35380f43383f1ad, 0, [0x11fffc9, 0x1ffff, 0x1a11f, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check278 : run [] 40 node278 = true := by decide +kernel
theorem done278 : Closes node278 := by
  apply certify (s:=node278) [] 40 _ check278
  simp

def node279 : Stamp := (0xffffd, 0x95de6a2dd04acc0300000000000000000, 0x8f64ee039ed360f88e6ed1063c8e93cc5, 2, [0xffffd, 0x1ffff, 0x1a11f, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check279 : run [node278, node277] 40 node279 = true := by decide +kernel
theorem done279 : Closes node279 := by
  apply certify (s:=node279) [node278, node277] 40 _ check279
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done278
  · exact done277

def node280 : Stamp := (0x3aa85b, 0x2256f82adc6f75b7600000000000000000, 0x20db314afe3577cf1d51c4354ee7415f53, 0, [0x3aa85b, 0x7ffff, 0x1ffff, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check280 : run [] 40 node280 = true := by decide +kernel
theorem done280 : Closes node280 := by
  apply certify (s:=node280) [] 40 _ check280
  simp

def node281 : Stamp := (0x290edf, 0x1809574eecaf529b000000000000000000, 0x16ff82dc6c8105c96ef5d26a0d9276c377, 0, [0x290edf, 0x7ffff, 0x1ffff, 0x1a11f, 0x3ffd, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check281 : run [] 40 node281 = true := by decide +kernel
theorem done281 : Closes node281 := by
  apply certify (s:=node281) [] 40 _ check281
  simp

def node282 : Stamp := (0x7ffff, 0x95de7ce99fe80000000000000000, 0x8f6508e6907e9c104bb1df379669, 2, [0x7ffff, 0x1ffff, 0x1a11f, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check282 : run [node279, node280, node281] 40 node282 = true := by decide +kernel
theorem done282 : Closes node282 := by
  apply certify (s:=node282) [node279, node280, node281] 40 _ check282
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact done279
  · exact done280
  · exact done281

def node283 : Stamp := (0x11fff, 0x6779c717e8000000000, 0x63018a495ce8dc0b089, 0, [0x11fff, 0x3ffd, 9343, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check283 : run [node271] 40 node283 = true := by decide +kernel
theorem done283 : Closes node283 := by
  apply certify (s:=node283) [node271] 40 _ check283
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done271

def node284 : Stamp := (0x1a11f, 0x95de7ce99fe80000000, 0x8f656285e51bf519669, 2, [0x1a11f, 0x3ffd, 9343, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check284 : run [node282] 40 node284 = true := by decide +kernel
theorem done284 : Closes node284 := by
  apply certify (s:=node284) [node282] 40 _ check284
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done282

def node285 : Stamp := (0x1ffff, 0xb7f4f02a80000000000, 0xb003016747f1748d089, 2, [0x1ffff, 0x3ffd, 9343, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check285 : run [node267, node268, node269, node270] 40 node285 = true := by decide +kernel
theorem done285 : Closes node285 := by
  apply certify (s:=node285) [node267, node268, node269, node270] 40 _ check285
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done267
  · exact done268
  · exact done269
  · exact done270

def node286 : Stamp := (0x1a6ff, 0x97fadc6b1cc00000000, 0x916a6c5c896a9c87189, 0, [0x1a6ff, 0x3ffd, 9343, 71, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check286 : run [node276] 40 node286 = true := by decide +kernel
theorem done286 : Closes node286 := by
  apply certify (s:=node286) [node276] 40 _ check286
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done276

def node287 : Stamp := (0x1127f, 0x62a011c2c9200000000, 0x5e5d73add8757bfea09, 0, [0x1127f, 0x3ffd, 9343, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check287 : run [] 40 node287 = true := by decide +kernel
theorem done287 : Closes node287 := by
  apply certify (s:=node287) [] 40 _ check287
  simp

def node288 : Stamp := (0x2ccbf, 0x1018583b57ef00000000, 0xf6665848a0c74ff3dc9, 2, [0x2ccbf, 0x3ffd, 9343, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check288 : run [] 40 node288 = true := by decide +kernel
theorem done288 : Closes node288 := by
  apply certify (s:=node288) [] 40 _ check288
  simp

def node289 : Stamp := (0x79ff, 0xaf5aefc00000000, 0xa7c9aea5861e87d, 2, [0x79ff, 9343, 8191, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check289 : run [] 40 node289 = true := by decide +kernel
theorem done289 : Closes node289 := by
  apply certify (s:=node289) [] 40 _ check289
  simp

def node290 : Stamp := (0x3ffd, 0x5bfa78154000000, 0x5801acb47a52f77, 2, [0x3ffd, 9343, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check290 : run [node283, node284, node285, node286, node287, node288] 40 node290 = true := by decide +kernel
theorem done290 : Closes node290 := by
  apply certify (s:=node290) [node283, node284, node285, node286, node287, node288] 40 _ check290
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact done283
  · exact done284
  · exact done285
  · exact done286
  · exact done287
  · exact done288

def node291 : Stamp := (8783, 0x159e7fc00000, 0x14afcafa1c13, 0, [8783, 8191, 73, 71, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check291 : run [node255, node248] 40 node291 = true := by decide +kernel
theorem done291 : Closes node291 := by
  apply certify (s:=node291) [node255, node248] 40 _ check291
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done255
  · exact done248

def node292 : Stamp := (0x359b, 0x21c706500000, 0x2052699ebe2f, 2, [0x359b, 8191, 71, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check292 : run [] 40 node292 = true := by decide +kernel
theorem done292 : Closes node292 := by
  apply certify (s:=node292) [] 40 _ check292
  simp

def node293 : Stamp := (0x3ffd, 0x2851bd680000, 0x2695142c9909, 2, [0x3ffd, 73, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check293 : run [] 40 node293 = true := by decide +kernel
theorem done293 : Closes node293 := by
  apply certify (s:=node293) [] 40 _ check293
  simp

def node294 : Stamp := (0x27ef, 0x1929cb400000, 0x18140df32b33, 0, [0x27ef, 8191, 73, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check294 : run [node262, node263] 40 node294 = true := by decide +kernel
theorem done294 : Closes node294 := by
  apply certify (s:=node294) [node262, node263] 40 _ check294
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done262
  · exact done263

def node295 : Stamp := (0x2ccb, 0x1c3998900000, 0x1b0222d4489f, 2, [0x2ccb, 8191, 73, 71])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check295 : run [] 40 node295 = true := by decide +kernel
theorem done295 : Closes node295 := by
  apply certify (s:=node295) [] 40 _ check295
  simp

def node296 : Stamp := (0x1ffff, 0x24f56286000000000000, 0x235ccac81a45de256ecd, 0, [0x1ffff, 0x11fff, 8191, 6673, 73, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check296 : run [] 40 node296 = true := by decide +kernel
theorem done296 : Closes node296 := by
  apply certify (s:=node296) [] 40 _ check296
  simp

def node297 : Stamp := (0x1ffff, 0x20da1eb000000000, 0x1f6f09149133f133, 2, [0x1ffff, 8191, 6673, 73, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check297 : run [] 40 node297 = true := by decide +kernel
theorem done297 : Closes node297 := by
  apply certify (s:=node297) [] 40 _ check297
  simp

def node298 : Stamp := (0x79ff, 0x7d3f94ff0000000, 0x77d693116a7a333, 2, [0x79ff, 8191, 6673, 73])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check298 : run [] 40 node298 = true := by decide +kernel
theorem done298 : Closes node298 := by
  apply certify (s:=node298) [] 40 _ check298
  simp

def node299 : Stamp := (0x1127f, 0x119cf0f3dc000000, 0x10da4053e278c1b3, 0, [0x1127f, 8191, 6673, 73])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check299 : run [] 40 node299 = true := by decide +kernel
theorem done299 : Closes node299 := by
  apply certify (s:=node299) [] 40 _ check299
  simp

def node300 : Stamp := (8191, 0x106d0f580000, 0xfb78c660ecd, 2, [8191, 6673, 73, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check300 : run [node297, node298, node299, node296] 40 node300 = true := by decide +kernel
theorem done300 : Closes node300 := by
  apply certify (s:=node300) [node297, node298, node299, node296] 40 _ check300
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact done297
  · exact done298
  · exact done299
  · exact done296

def node301 : Stamp := (8191, 0xa14c0000, 0x9a5b8cfd, 2, [8191, 73, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check301 : run [node291, node292, node293, node294, node295, node289, node290] 40 node301 = true := by decide +kernel
theorem done301 : Closes node301 := by
  apply certify (s:=node301) [node291, node292, node293, node294, node295, node289, node290] 40 _ check301
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done291
  · exact done292
  · exact done293
  · exact done294
  · exact done295
  · exact done289
  · exact done290

def node302 : Stamp := (6673, 0x83687ac0, 0x7dc05133, 2, [6673, 73, 61])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check302 : run [node300] 40 node302 = true := by decide +kernel
theorem done302 : Closes node302 := by
  apply certify (s:=node302) [node300] 40 _ check302
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst st
  exact done300

def node303 : Stamp := (73, 0x50a60, 0x4d303, 2, [73, 71, 61, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check303 : run [node301, node302] 40 node303 = true := by decide +kernel
theorem done303 : Closes node303 := by
  apply certify (s:=node303) [node301, node302] 40 _ check303
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done301
  · exact done302

def node304 : Stamp := (71, 4464, 4331, 2, [71, 61, 37, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check304 : run [node303, node246] 40 node304 = true := by decide +kernel
theorem done304 : Closes node304 := by
  apply certify (s:=node304) [node303, node246] 40 _ check304
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done303
  · exact done246

def node305 : Stamp := (71, 72, 71, 2, [71, 31, 37, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check305 : run [] 40 node305 = true := by decide +kernel
theorem done305 : Closes node305 := by
  apply certify (s:=node305) [] 40 _ check305
  simp

def node306 : Stamp := (47, 1, 1, 4, [31, 37, 47])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check306 : run [node305, node304] 40 node306 = true := by decide +kernel
theorem done306 : Closes node306 := by
  apply certify (s:=node306) [node305, node304] 40 _ check306
  intro st hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact done305
  · exact done304

end TernarySearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro a R ha pr E free total r hr s hs dr ds
  by_contra diff
  exact TernarySearch.root_math a R ha pr E free total r hr s hs dr ds diff TernarySearch.done306
