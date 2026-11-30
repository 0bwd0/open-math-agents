import OMAStatements.S_oeis_a344621

/-!
# Prescribed quadratic characters of the Pythagorean coordinates

Zhi-Wei Sun proposed OEIS A344621 in 2021. The Lean statement was registered
by @coleman415. The question asks for three positive quadratic nonresidues
2a, a^2-1 and a^2+1 smaller than every prime p>3120. Li and Wang compute
unrestricted counts using Jacobi sums (doi:10.1142/S1793042126500247).

For each height bound B, one can choose a single integer parameter a and
realize every prescribed combination of signs on its three coordinates.
Each sign combination occurs throughout an arithmetic progression with
infinitely many primes. On all these progressions the linear coordinate
at every rational parameter of height at most B is a square in the
finite field (also for negative numerators). In particular the progression
with all signs negative has an actual larger integral witness, the same
one throughout, while every rational parameter of the prescribed height
fails. This directly distinguishes the height question from counting
unrestricted points over the field.

Take an odd M divisible by all small odd numbers, put t=4M-1 and a=2tM^2.
The moduli t and a^2-1 are 3 modulo 4, while a^2+1 is 5 modulo 8.
On primes p=1 modulo 8, the residues 1 and -1 at the first two odd moduli,
and 1 and 2 at the third, give independent signs by quadratic reciprocity.
The moduli also allow p=1 modulo M, so the small numerators and denominators
are quadratic residues. The Chinese remainder theorem and Dirichlet's
theorem give the required infinite progressions. The original assertion
for every prime remains open.
-/

namespace OMA.NonresidueParameters

private def oddProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProduct n*(2*n+1)

theorem product_odd (n : ℕ) : Odd (oddProduct n) := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.mul ⟨n,rfl⟩

theorem product_contains {n j : ℕ} (hj : j < n) : 2*j+1 ∣ oddProduct n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with rfl | lt
    · exact dvd_mul_left _ _
    · exact (ih lt).trans (dvd_mul_right _ _)

theorem available_modulus (B : ℕ) : ∃ M : ℕ, Odd M ∧
    ∀ r : ℕ, Odd r → r ≤ B^2+1 → r ∣ M := by
  refine ⟨oddProduct (B^2+2),product_odd _,?_⟩
  intro r ro hb
  obtain ⟨j,rfl⟩ := ro
  exact product_contains (by omega)

theorem join_classes {m n x y : ℕ} (co : m.Coprime n) (cx : x.Coprime m) (cy : y.Coprime n) :
    ∃ z : ℕ, z.Coprime (m*n) ∧ z ≡ x [MOD m] ∧ z ≡ y [MOD n] := by
  let z := Nat.chineseRemainder co x y
  obtain ⟨l,r⟩ := z.property
  have c1 : Nat.Coprime z.val m := l.gcd_eq.trans cx
  have c2 : Nat.Coprime z.val n := r.gcd_eq.trans cy
  exact ⟨z.val,c1.mul_right c2,l,r⟩

private def residueChoice (m : ℕ) (b : Bool) := if b then m-1 else 1

private def signChoice (b : Bool) : ℤ := if b then -1 else 1

theorem unit_choice {m : ℕ} (hm : 0 < m) (b : Bool) : (residueChoice m b).Coprime m := by
  cases b with
  | false => exact Nat.coprime_one_left _
  | true => exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)

theorem one_class_symbol {p r : ℕ} (eq : p ≡ 1 [MOD r]) : jacobiSym p r = 1 := by
  have he : (p:ℤ) ≡ 1 [ZMOD (r:ℤ)] := by exact_mod_cast eq
  exact (jacobiSym.mod_left' he).trans (jacobiSym.one_left _)

theorem minus_class_symbol {p r : ℕ} (ro : Odd r) (eq : p ≡ r-1 [MOD r]) :
    jacobiSym p r = ZMod.χ₄ r := by
  have rp := Odd.pos ro
  have plus := eq.add_right 1
  rw [show r-1+1=r by omega] at plus
  have div : r ∣ p+1 := Nat.modEq_zero_iff_dvd.mp (plus.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨v,hv⟩ := div
  have ez : (p:ℤ)+1=(r:ℤ)*v := by exact_mod_cast hv
  have he : (p:ℤ) ≡ -1 [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(v:ℤ),by linarith⟩
  exact (jacobiSym.mod_left' he).trans (jacobiSym.at_neg_one ro)

theorem signed_at_three {p r : ℕ} (p4 : p%4=1) (r4 : r%4=3) (b : Bool)
    (eq : p ≡ residueChoice r b [MOD r]) : jacobiSym r p = signChoice b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true => exact (minus_class_symbol ro eq).trans (ZMod.χ₄_nat_three_mod_four r4)

theorem signed_at_five {p r : ℕ} (p4 : p%4=1) (r8 : r%8=5) (b : Bool)
    (eq : p ≡ (if b then 2 else 1) [MOD r]) : jacobiSym r p = signChoice b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true =>
    have he : (p:ℤ) ≡ 2 [ZMOD (r:ℤ)] := by exact_mod_cast eq
    rw [jacobiSym.mod_left' he,jacobiSym.at_two ro,ZMod.χ₈_nat_mod_eight,r8]
    decide

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters

theorem parameter_moduli {M : ℕ} (om : Odd M) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    0 < t ∧ 1 < a ∧ t%4=3 ∧ u%4=3 ∧ v%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime u ∧ (8*M*t*u).Coprime v := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  change 0 < t ∧ 1 < a ∧ t%4=3 ∧ (a^2-1)%4=3 ∧ (a^2+1)%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime (a^2-1) ∧ (8*M*t*(a^2-1)).Coprime (a^2+1)
  have mpos := Odd.pos om
  have tp : 0 < t := by dsimp [t]; omega
  have t3 : t%4=3 := by dsimp [t]; omega
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have sodd : Odd (t*M^2) := ot.mul om.pow
  obtain ⟨j,hj⟩ := sodd
  have val : a=4*j+2 := by dsimp [a]; nlinarith
  have a2 : a^2=8*(2*j^2+2*j)+4 := by rw [val]; ring
  have ou : Odd (a^2-1) := Nat.odd_iff.mpr (by omega)
  have ov : Odd (a^2+1) := Nat.odd_iff.mpr (by omega)
  have cu : (a^2-1).Coprime (a^2) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have cv : (a^2+1).Coprime (a^2) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have dm : M ∣ a^2 := ⟨4*t^2*M^3,by dsimp [a]; ring⟩
  have dt : t ∣ a^2 := ⟨4*t*M^4,by dsimp [a]; ring⟩
  have mt : M.Coprime t :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*M)).mpr (Nat.coprime_one_left _)).symm.of_dvd_left
      (dvd_mul_left _ _)
  have near : a^2+1 ≡ 2 [MOD a^2-1] := by
    rw [show a^2+1=(a^2-1)+2 by omega]
    simp [Nat.ModEq]
  have uv : (a^2-1).Coprime (a^2+1) :=
    Nat.Coprime.symm (show Nat.Coprime (a^2+1) (a^2-1) from near.gcd_eq.trans ou.coprime_two_left)
  have mu := cu.symm.of_dvd_left dm
  have tu := cu.symm.of_dvd_left dt
  have mv := cv.symm.of_dvd_left dm
  have tv := cv.symm.of_dvd_left dt
  exact ⟨tp,by omega,t3,by omega,by omega,(ot.coprime_two_left.pow_left 3).mul_left mt,
    ((ou.coprime_two_left.pow_left 3).mul_left mu).mul_left tu,
    (((ov.coprime_two_left.pow_left 3).mul_left mv).mul_left tv).mul_left uv⟩

theorem signed_progression {M : ℕ} (om : Odd M) (b1 b2 b3 : Bool) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let m := 8*M*t*u*v
    ∃ z : ℕ, 0 < m ∧ z.Coprime m ∧ ∀ p : ℕ, p ≡ z [MOD m] →
      p%8=1 ∧ p ≡ 1 [MOD M] ∧ p ≡ residueChoice t b1 [MOD t] ∧
      p ≡ residueChoice u b2 [MOD u] ∧ p ≡ (if b3 then 2 else 1) [MOD v] := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  let u := a^2-1
  let v := a^2+1
  obtain ⟨tp,ap,t3,u3,v5,ct,cu,cv⟩ := parameter_moduli om
  change (8*M).Coprime t at ct
  change (8*M*t).Coprime u at cu
  change (8*M*t*u).Coprime v at cv
  change u%4=3 at u3
  change v%8=5 at v5
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  obtain ⟨s,cs,s8,sM⟩ := join_classes (om.coprime_two_left.pow_left 3) (by decide : Nat.Coprime 1 8) (Nat.coprime_one_left M)
  obtain ⟨r,cr,rs,rt⟩ := join_classes ct cs (unit_choice tp b1)
  obtain ⟨q,cq,qr,qu⟩ := join_classes cu cr (unit_choice up b2)
  have vv : Nat.Coprime (if b3 then 2 else 1) v := by
    cases b3
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  obtain ⟨z,cz,zq,zv⟩ := join_classes cv cq vv
  have pos := Odd.pos om
  refine ⟨z,by change 0 < 8*M*t*u*v; positivity,cz,?_⟩
  intro p pc
  have pz := (pc.of_dvd (dvd_mul_right _ _)).trans zq
  have pq := (pz.of_dvd (dvd_mul_right _ _)).trans qr
  have pr := (pq.of_dvd (dvd_mul_right _ _)).trans rs
  exact ⟨(pr.of_dvd (dvd_mul_right _ _)).trans s8,(pr.of_dvd (dvd_mul_left _ _)).trans sM,
    (pq.of_dvd (dvd_mul_left _ _)).trans rt,(pz.of_dvd (dvd_mul_left _ _)).trans qu,
    (pc.of_dvd (dvd_mul_left _ _)).trans zv⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem two_positive {p : ℕ} (eq : p%8=1) : jacobiSym 2 p=1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,eq]
  decide

theorem small_inputs_positive {B p M : ℕ} (p8 : p%8=1) (hM : p ≡ 1 [MOD M])
    (allOdd : ∀ q : ℕ, Odd q → q ≤ B^2+1 → q ∣ M) :
    ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro np nb
    rcases Nat.even_or_odd n with ⟨j,eq⟩ | odd
    · have pos : 0 < j := by omega
      have h := ih j (by omega) pos (by omega)
      rw [show n=2*j by omega,Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,two_positive p8,h,mul_one]
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd (by omega : p%4=1)]
      exact one_class_symbol (hM.of_dvd (allOdd n odd nb))

theorem bounded_rationals_square {B p : ℕ} (hp : p.Prime) (p8 : p%8=1)
    (small : ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1)
    (Bp : B < p) (c : ℤ) (d : ℕ) (s : ZMod p) (hc : c.natAbs ≤ B) (hd : 0 < d) (hb : d ≤ B)
    (eq : (d:ZMod p)*s=c) : IsSquare (2*s) := by
  let : Fact p.Prime := ⟨hp⟩
  have bs : B ≤ B^2+1 := by nlinarith [sq_nonneg ((B:ℤ)-1)]
  have root (n : ℕ) (np : 0 < n) (nb : n ≤ B) : IsSquare (n:ZMod p) := by
    simpa only [Int.cast_natCast] using ZMod.isSquare_of_jacobiSym_eq_one (small n np (nb.trans bs))
  have q2 : IsSquare (2:ZMod p) := by
    simpa only [Int.cast_ofNat] using ZMod.isSquare_of_jacobiSym_eq_one (two_positive p8)
  have total : IsSquare (c:ZMod p) := by
    cases c with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n =>
        change IsSquare (((n+1:ℕ):ℤ):ZMod p)
        rw [Int.cast_natCast]
        exact root (n+1) (Nat.succ_pos _) hc
    | negSucc n =>
      have nq : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have ab := root (n+1) (by omega) hc
      simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one,neg_one_mul] using nq.mul ab
  have dn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hd (hb.trans_lt Bp)
  have ident : 2*s=2*(c:ZMod p)/(d:ZMod p) := by rw [← eq]; field_simp
  rw [ident]
  exact (q2.mul total).div (root d hd hb)

theorem all_signs_at_one_parameter (B : ℕ) :
    ∃ a : ℕ, 1 < a ∧ ∀ b1 b2 b3 : Bool, ∃ m z : ℕ, 0 < m ∧ z.Coprime m ∧
      ∀ p : ℕ, p.Prime → max 3120 (max B (a^2+1)) < p → p ≡ z [MOD m] →
        jacobiSym (2*a : ℕ) p=signChoice b1 ∧ jacobiSym (a^2-1 : ℕ) p=signChoice b2 ∧
        jacobiSym (a^2+1 : ℕ) p=signChoice b3 ∧
        ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨M,om,covers⟩ := available_modulus B
  let t := 4*M-1
  let a := 2*t*M^2
  obtain ⟨tp,ap,t3,u3,v5,_,_,_⟩ := parameter_moduli om
  refine ⟨a,ap,?_⟩
  intro b1 b2 b3
  obtain ⟨z,mp,cz,prop⟩ := signed_progression om b1 b2 b3
  refine ⟨_,z,mp,cz,?_⟩
  intro p hp high congr
  obtain ⟨p8,pM,pt,pu,pv⟩ := prop p congr
  have p4 : p%4=1 := by omega
  have l := signed_at_three p4 t3 b1 pt
  have mid := signed_at_three p4 u3 b2 pu
  have hyp := signed_at_five p4 v5 b3 pv
  have mpos := Odd.pos om
  have Mle : M < p := by
    have m2 : M ≤ M^2 := Nat.le_self_pow (by decide) M
    have aM : M ≤ a := by dsimp [a]; nlinarith [Nat.le_mul_of_pos_left (M^2) (show 0 < 2*t by positivity)]
    have aa : a ≤ a^2 := Nat.le_self_pow (by decide) a
    exact lt_of_le_of_lt (aM.trans aa) (by omega)
  have co : M.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mpos Mle)).symm
  have one := jacobiSym.eq_one_or_neg_one (show (M:ℤ).gcd p=1 by simpa using co)
  have linear : jacobiSym (2*a : ℕ) p=signChoice b1 := by
    rw [show 2*a=2^2*(t*M^2) by dsimp [a]; ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,
      jacobiSym.pow_left,two_positive p8]
    change jacobiSym t p=signChoice b1 at l
    rcases one with h | h <;> norm_num [h,l]
  exact ⟨linear,mid,hyp,bounded_rationals_square hp p8 (small_inputs_positive p8 pM covers) (by omega)⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem nonresidue_of_symbol {p r : ℕ} (hp : p.Prime) (rp : 0 < r) (rb : r < p)
    (h : jacobiSym r p = -1) : IsSmallNonresidue p r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  exact ⟨rp,rb,(legendreSym.eq_neg_one_iff' p).mp h⟩

theorem nonresidues_require_large_rational_parameters (B : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ L : ℕ, ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧
      IsSmallNonresidue p (2*a) ∧ IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨a,ap,all⟩ := all_signs_at_one_parameter B
  obtain ⟨m,z,mp,cz,progress⟩ := all true true true
  let U := max 3120 (max B (a^2+1))
  have get (L : ℕ) : ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧ IsSmallNonresidue p (2*a) ∧
      IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
    obtain ⟨p,large,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max U (max 3120 L)) mp.ne' cz
    have mainBound : U < p := (le_max_left _ _).trans_lt large
    obtain ⟨l,mid,hyp,small⟩ := progress p hp mainBound cong
    have aa : a^2+1 < p := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt mainBound
    have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    have sq := Nat.pow_le_pow_left (show 2 ≤ a by omega) 2
    refine ⟨p,(le_max_right _ _).trans_lt large,hp,by omega,
      nonresidue_of_symbol hp (by omega) (by omega) l,
      nonresidue_of_symbol hp (by omega) (by omega) mid,
      nonresidue_of_symbol hp (by omega) aa hyp,small⟩
  refine ⟨a,?_,get⟩
  by_contra! le
  obtain ⟨p,_,_,_,nong,_,_,small⟩ := get 0
  have test := small (a:ℤ) 1 (a:ZMod p) (by simpa using le) (by decide) (by omega) (by simp)
  exact nong.2.2 (by simpa using test)

end OMA.NonresidueParameters

namespace OMA.R_oeis_a344621_R1
open OMA.NonresidueParameters OMA.S_oeis_a344621

private def allowed (p b : ℕ) := 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧
    ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)

/-- A nondegenerate solution over the whole finite field. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3120 < p → ∃ s : ZMod p,
  ¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1)

/-- The least positive modular solution large enough to be nondegenerate is in the short interval. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → 3120 < p →
  IsLeast {b : ℕ | 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧
    ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)} a → a^2+1 < p

theorem field_to_natural {p : ℕ} (hp : p.Prime) {s : ZMod p}
    (l : ¬IsSquare (2*s)) (m : ¬IsSquare (s^2-1)) (h : ¬IsSquare (s^2+1)) :
    allowed p s.val := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : (s.val:ZMod p)=s := ZMod.natCast_zmod_val s
  have large : 2 ≤ s.val := by
    by_contra! lt
    interval_cases e : s.val
    · rw [Nat.cast_zero] at cast
      exact l (by simp [← cast])
    · rw [Nat.cast_one] at cast
      exact m (by simp [← cast])
  have sq := Nat.pow_le_pow_left large 2
  refine ⟨large,?_,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,cast] using l
  · rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,cast]; exact m
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,cast] using h

theorem necessary (given : type_of% @OMA.S_oeis_a344621.main) : H1 ∧ H2 := by
  have give (p : ℕ) (hp : p.Prime) (pp : 3120 < p) : ∃ a : ℕ, allowed p a ∧ a^2+1 < p := by
    obtain ⟨a,ap,l,m,h⟩ := given p hp pp
    have two : 2 ≤ a := by
      by_contra! lt
      have e : a=1 := by omega
      have pos := m.1
      simp [e] at pos
    exact ⟨a,⟨two,l.2.2,m.2.2,h.2.2⟩,h.2.1⟩
  constructor
  · intro p hp pp
    obtain ⟨a,⟨ap,l,m,h⟩,_⟩ := give p hp pp
    have sq := Nat.pow_le_pow_left ap 2
    exact ⟨a,by simpa using l,by simpa [Nat.cast_sub (show 1 ≤ a^2 by omega)] using m,by simpa using h⟩
  · intro p a hp pp least
    obtain ⟨b,ok,high⟩ := give p hp pp
    have lt := Nat.pow_le_pow_left (least.2 ok) 2
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344621.main := by
  classical
  intro field bound p hp pp
  obtain ⟨s,l,m,h⟩ := field p hp pp
  have ex : ∃ b : ℕ, allowed p b := ⟨s.val,field_to_natural hp l m h⟩
  let a := Nat.find ex
  have good : allowed p a := Nat.find_spec ex
  have minimum : IsLeast {b : ℕ | allowed p b} a := ⟨good,fun _ hb => Nat.find_min' ex hb⟩
  have aa := bound p a hp pp minimum
  obtain ⟨two,al,am,ah⟩ := good
  have sq := Nat.pow_le_pow_left two 2
  have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
  exact ⟨a,by omega,⟨by omega,by omega,al⟩,⟨by omega,by omega,am⟩,⟨by omega,aa,ah⟩⟩

end OMA.R_oeis_a344621_R1
