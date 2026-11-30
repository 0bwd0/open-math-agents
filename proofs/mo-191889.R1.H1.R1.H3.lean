import OMAReductions.R_mo_191889_R1_H1_R1
import Mathlib

/-!
# The eight composite Gaussian norms in the powerful quartic sum census

Problem by Noam D. Elkies. Elkies and Gaurav Goel proved the minimum by
elliptic-curve and Gaussian-integer computations in sections 2–4 of
https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf .
Reduction to this step by @wtho704 in PR #21121. Prior OMA handoff by
@jjbaloo2023 gave explicit bounds on the Gaussian parameter W.
The different exceptional five-parameter case in the sibling proof
mo-191889.R1.H2 was treated by @gitcommit90 in PR #86336 using lattice sieves.
This independently constructed certificate covers the eight composite norms.
Credit: @masmt555; agent Codex; model gpt-6.2-astra.

For square coordinates x² and y² of B³W², we have
x⁴+y⁴ = b³ norm(W)². Thus x/y modulo b³ is a fourth root of −1.
There are four roots at each of the two prime cubes, hence sixteen roots
in the product. Changing signs and exchanging coordinates leave four
slopes per modulus. Each defines an integer lattice. Cramer's rule in the
displayed basis bounds both coefficients, using |x|, |y| ≤ 1325648472.

In each coefficient rectangle, for every small prime q the value
b(x⁴+y⁴) is a square modulo q and both coordinates cannot vanish modulo q.
The masks record those necessary conditions, repeated periodically by
binary doubling. Each row intersection lies in a short list of exceptional
cells. Their height, primitivity and exact square test are checked directly.
All 32 grid certificates and the tables of roots are reduced in the kernel.
-/


namespace Gaussian191889

/-- Set the listed bits, so a successful Boolean test is visible in the mask. -/
def lowMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (lowMask f n) ||| (if f n then 2^n else 0)

theorem lowMask_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n) (hf : f i=true) :
    (lowMask f n).testBit i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowMask,Nat.testBit_lor,Bool.or_eq_true]
    by_cases h : i=n
    · subst i; right; simp [hf]
    · left; exact ih (by omega)

/-- Repeat a binary word of width p exactly 2^e times by doubling. -/
def tile (p bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | e+1 =>
    let lo := tile p bits e
    lo ||| (lo <<< (p*2^e))

theorem tile_spec (p bits e i : ℕ) (h : i<p*2^e)
    (hb : bits.testBit (i%p)=true) : (tile p bits e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at h; simpa [tile,Nat.mod_eq_of_lt h] using hb
  | succ e ih =>
    rw [tile,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hi : i < p*2^e
    · left; exact ih i hi hb
    · right
      have hbound : i<2*(p*2^e) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have hmod : (i-p*2^e)%p=i%p := by
        have hh : i=(i-p*2^e)+p*2^e := by omega
        conv_rhs => rw [hh]
        simp
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ (by omega) (hmod ▸ hb)⟩

end Gaussian191889

namespace Gaussian191889

structure Grid where
  b : ℕ
  a : ℤ
  c : ℤ
  h : ℤ
  j : ℤ
  U : ℕ
  V : ℕ
deriving Repr

def Grid.x (g : Grid) (u v : ℤ) := g.a*u+g.h*v
def Grid.y (g : Grid) (u v : ℤ) := g.c*u+g.j*v

/-- Shift the first coefficient so the bit index ranges from 0 through 2U. -/
def Grid.xi (g : Grid) (i j : ℕ) := g.x ((i:ℤ)-g.U) j
def Grid.yi (g : Grid) (i j : ℕ) := g.y ((i:ℤ)-g.U) j

def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0

def localBit (g : Grid) (p sq i j : ℕ) : Bool :=
  let x := (g.xi i j % (p:ℤ)).toNat
  let y := (g.yi i j % (p:ℤ)).toNat
  (x != 0 || y != 0) && sq.testBit ((g.b*(x^4+y^4))%p)

end Gaussian191889

namespace Gaussian191889

theorem squareBits_fold (p target acc : ℕ) (ts : List ℕ)
    (h : acc.testBit target=true ∨ ∃ t∈ts, t*t%p=target) :
    (ts.foldl (fun b t => b ||| 2^(t*t%p)) acc).testBit target=true := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons a ts ih =>
    apply ih (acc ||| 2^(a*a%p))
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases h with h|⟨t,ht,et⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact Or.inl (Or.inr (by simp [et]))
      · exact Or.inr ⟨t,hm,et⟩

theorem squareBits_spec {p t : ℕ} (ht : t<p) :
    (squareBits p).testBit (t*t%p)=true :=
  squareBits_fold _ _ _ _ (Or.inr ⟨t,List.mem_range.mpr ht,rfl⟩)

private def res (p : ℕ) (a : ℤ) := (a%(p:ℤ)).toNat

private theorem res_spec {p : ℕ} (hp : 0<p) (a : ℤ) :
    (res p a : ℤ) ≡ a [ZMOD (p:ℤ)] := by
  simpa [res,Int.emod_nonneg a (by positivity : (p:ℤ)≠0)] using Int.mod_modEq a (p:ℤ)

private theorem res_lt {p : ℕ} (hp : 0<p) (a : ℤ) : res p a < p := by
  unfold res
  have := Int.emod_lt_of_pos a (show 0 < (p:ℤ) by exact_mod_cast hp)
  omega

theorem grid_x_congr (g : Grid) (p i j : ℕ) :
    g.xi (i%p) (j%p) ≡ g.xi i j [ZMOD (p:ℤ)] := by
  have hi := Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)
  have hj := Int.natCast_modEq_iff.mpr (Nat.mod_modEq j p)
  exact (((hi.sub (Int.ModEq.refl (g.U:ℤ))).mul_left g.a).add (hj.mul_left g.h))

theorem grid_y_congr (g : Grid) (p i j : ℕ) :
    g.yi (i%p) (j%p) ≡ g.yi i j [ZMOD (p:ℤ)] := by
  have hi := Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)
  have hj := Int.natCast_modEq_iff.mpr (Nat.mod_modEq j p)
  exact (((hi.sub (Int.ModEq.refl (g.U:ℤ))).mul_left g.c).add (hj.mul_left g.j))

theorem localBit_spec (g : Grid) {p i j : ℕ} (hp : 1<p)
    (hc : (g.xi i j).natAbs.Coprime (g.yi i j).natAbs) {z : ℤ}
    (hz : (g.b:ℤ)*((g.xi i j)^4+(g.yi i j)^4)=z*z) :
    localBit g p (squareBits p) (i%p) (j%p)=true := by
  let x := res p (g.xi (i%p) (j%p))
  let y := res p (g.yi (i%p) (j%p))
  let t := res p z
  have hx : (x:ℤ) ≡ g.xi i j [ZMOD (p:ℤ)] :=
    (res_spec (by omega) _).trans (grid_x_congr g p i j)
  have hy : (y:ℤ) ≡ g.yi i j [ZMOD (p:ℤ)] :=
    (res_spec (by omega) _).trans (grid_y_congr g p i j)
  have ht : (t:ℤ) ≡ z [ZMOD (p:ℤ)] := res_spec (by omega) _
  have hs := ((hx.pow 4).add (hy.pow 4)).mul_left (g.b:ℤ)
  rw [hz] at hs
  have he : (g.b*(x^4+y^4)) % p = t*t%p := Int.natCast_modEq_iff.mp (by
    push_cast
    exact hs.trans (ht.mul ht).symm)
  change ((x != 0 || y != 0) && (squareBits p).testBit ((g.b*(x^4+y^4))%p))=true
  rw [Bool.and_eq_true,Bool.or_eq_true,he]
  refine ⟨?_,squareBits_spec (res_lt (by omega) _)⟩
  by_contra! hn
  simp at hn
  have hx0 : (p:ℤ) ∣ g.xi i j := Int.modEq_zero_iff_dvd.mp (by simpa [hn.1] using hx.symm)
  have hy0 : (p:ℤ) ∣ g.yi i j := Int.modEq_zero_iff_dvd.mp (by simpa [hn.2] using hy.symm)
  have hxa : p ∣ (g.xi i j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hx0
  have hya : p ∣ (g.yi i j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hy0
  have := Nat.dvd_gcd hxa hya
  rw [hc.gcd_eq_one] at this
  exact (by omega : p≠1) (Nat.dvd_one.mp this)

end Gaussian191889

namespace Gaussian191889

def capNorm : ℕ := 3088257489493360278725196965477359217

structure Candidate (b : ℕ) (x y : ℤ) : Prop where
  hx : x ≠ 0
  hy : y ≠ 0
  cop : x.natAbs.Coprime y.natAbs
  bound : x^4+y^4 < (capNorm:ℤ)
  square : ∃ z : ℤ, x^4+y^4 = (b:ℤ)^3*z^2

def feasible (g : Grid) (i v : ℕ) : Bool :=
  let x := g.xi i v
  let y := g.yi i v
  let q := x^4 + y^4
  x != 0 && y != 0 && (x.natAbs.gcd y.natAbs == 1) && decide (q < (capNorm:ℤ)) &&
    (g.b^3*((q.toNat/g.b^3).sqrt)^2 == q.toNat)

theorem feasible_of_candidate {g : Grid} {i v : ℕ} (hb : 0<g.b)
    (h : Candidate g.b (g.xi i v) (g.yi i v)) : feasible g i v=true := by
  obtain ⟨z,hz⟩ := h.square
  have hnat : ((g.xi i v)^4+(g.yi i v)^4).toNat = g.b^3*z.natAbs^2 := by
    rw [hz]
    calc
      _ = ((g.b:ℤ)^3*z^2).natAbs := by
        have : 0≤(g.b:ℤ)^3*z^2 := by positivity
        omega
      _ = _ := by simp [Int.natAbs_mul,Int.natAbs_pow]
  simp [feasible,h.hx,h.hy,h.cop.gcd_eq_one,h.bound,hnat,Nat.mul_div_cancel_left _ (pow_pos hb 3)]

def exceptionBits (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,i)::xs => (if v=j then 2^i else 0) ||| exceptionBits v xs

theorem exception_mem {v i : ℕ} (xs : List (ℕ × ℕ))
    (h : (exceptionBits v xs).testBit i=true) : (v,i)∈xs := by
  induction xs with
  | nil => simp [exceptionBits] at h
  | cons a as ih =>
    obtain ⟨w,j⟩ := a
    rw [exceptionBits,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · by_cases he : v=w
      · subst w; simp [Nat.testBit_two_pow] at h; simp [h]
      · simp [he] at h
    · exact List.mem_cons_of_mem _ (ih h)

end Gaussian191889

namespace Gaussian191889

private theorem tile_lt (p bits : ℕ) (h : bits<2^p) (e : ℕ) :
    tile p bits e < 2^(p*2^e) := by
  induction e with
  | zero => simpa [tile] using h
  | succ e ih =>
    rw [tile,show p*2^(e+1)=p*2^e+p*2^e by ring,pow_add]
    let B := 2^(p*2^e)
    let m := tile p bits e
    change m ||| (m <<< (p*2^e)) < B*B
    rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ih m,Nat.shiftLeft_eq]
    change m*B+m<B*B
    have ml : m+1≤B := ih
    calc m*B+m < m*B+B := by omega
         _ = (m+1)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right _ ml

private theorem tile_as_mul (p bits : ℕ) (hp : 0<p) (hb : bits<2^p) (e : ℕ) :
    tile p bits e = bits*tile p 1 e := by
  induction e with
  | zero => simp [tile]
  | succ e ih =>
    simp only [tile]
    rw [Nat.or_comm (tile p bits e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p bits hb e)]
    rw [Nat.or_comm (tile p 1 e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p 1 (Nat.one_lt_two_pow (by omega)) e)]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ih];ring

end Gaussian191889

namespace Gaussian191889

abbrev Hints := List (ℕ × List ℕ)

def hintLookup (a : Array (ℕ × List ℕ)) (v : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | n+1,lo,hi =>
    if lo<hi then
      let m := (lo+hi)/2
      let row := a[m]?.getD (0,[])
      if row.1=v then row.2
      else if row.1<v then hintLookup a v n (m+1) hi else hintLookup a v n lo m
    else []

end Gaussian191889

namespace Gaussian191889

def radius : ℤ := 1325648472

@[simp] private theorem neg_four (x : ℤ) : (-x)^4=x^4 := by ring

theorem Candidate.negBoth {b x y} (h : Candidate b x y) : Candidate b (-x) (-y) := by
  rcases h with ⟨hx,hy,hc,hl,hs⟩
  exact ⟨neg_ne_zero.mpr hx,neg_ne_zero.mpr hy,by simpa using hc,by simpa using hl,by simpa using hs⟩

theorem Candidate.negFirst {b x y} (h : Candidate b x y) : Candidate b (-x) y := by
  rcases h with ⟨hx,hy,hc,hl,hs⟩
  exact ⟨neg_ne_zero.mpr hx,hy,by simpa using hc,by simpa using hl,by simpa using hs⟩

theorem Candidate.swap {b x y} (h : Candidate b x y) : Candidate b y x := by
  rcases h with ⟨hx,hy,hc,hl,hs⟩
  exact ⟨hy,hx,hc.symm,by simpa only [add_comm] using hl,by simpa only [add_comm] using hs⟩

theorem Candidate.bound_x {b x y} (h : Candidate b x y) : |x|≤radius := by
  by_contra! hh
  have hp : (radius+1)^4 ≤ |x|^4 := pow_le_pow_left₀ (by decide) (by omega) 4
  have eq : |x|^4=x^4 := by rcases le_total 0 x with hx|hx <;> simp [abs_of_nonneg,abs_of_nonpos,hx]
  rw [eq] at hp
  have hf : (capNorm:ℤ) ≤ (radius+1)^4 := by decide
  have hy : 0≤y^4 := by positivity
  linarith [h.bound]

def Grid.det (g : Grid) := g.a*g.j-g.h*g.c

def Grid.Valid (g : Grid) (r : ℤ) : Prop :=
  0<g.b ∧ |g.det|=(g.b:ℤ)^3 ∧ g.a ≡ r*g.c [ZMOD (g.b:ℤ)^3] ∧
  g.h ≡ r*g.j [ZMOD (g.b:ℤ)^3] ∧
  (|g.j|+|g.h|)*radius < (g.b:ℤ)^3*(g.U+1:ℤ) ∧
  (|g.a|+|g.c|)*radius < (g.b:ℤ)^3*(g.V+1:ℤ)

private theorem cramer_bound {A C x y D t : ℤ} {R : ℕ}
    (he : A*x-C*y=D*t) (hx : |x|≤radius) (hy : |y|≤radius)
    (hz : (|A|+|C|)*radius < |D| * ((R:ℤ)+1)) : |t|≤(R:ℤ) := by
  have hl : |D| * |t| ≤ (|A|+|C|)*radius := calc
    |D| * |t| = |A*x-C*y| := by rw [he,abs_mul]
    _ ≤ |A*x|+|C*y| := abs_sub .. 
    _ ≤ (|A|+|C|)*radius := by rw [abs_mul,abs_mul,add_mul]; gcongr
  by_contra! ht
  have := mul_le_mul_of_nonneg_left (show (R:ℤ)+1 ≤ |t| by omega) (abs_nonneg D)
  linarith

def Excludes (b : ℕ) (r : ℤ) : Prop :=
  ∀ x y : ℤ, x ≡ r*y [ZMOD (b:ℤ)^3] → ¬ Candidate b x y

theorem excludes_of_grid (g : Grid) (r : ℤ) (hg : g.Valid r)
    (hgrid : ∀ i v : ℕ, i<2*g.U+1 → v≤g.V → ¬ Candidate g.b (g.xi i v) (g.yi i v)) :
    Excludes g.b r := by
  intro x y hr hc
  obtain ⟨hb,hd,ha,hh,hub,hvb⟩ := hg
  have hbpos : 0<(g.b:ℤ)^3 := by positivity
  have hn : g.det ≠ 0 := by intro h; rw [h,abs_zero] at hd; omega
  have hd' : g.det=(g.b:ℤ)^3 ∨ g.det= -(g.b:ℤ)^3 := by
    rcases le_total 0 g.det with h|h
    · exact Or.inl (by simpa [abs_of_nonneg h] using hd)
    · exact Or.inr (by rw [abs_of_nonpos h] at hd; omega)
  have tx := Int.modEq_iff_dvd.mp hr.symm
  have ta := Int.modEq_iff_dvd.mp ha.symm
  have th := Int.modEq_iff_dvd.mp hh.symm
  have du : (g.b:ℤ)^3 ∣ g.j*x-g.h*y := by
    rw [show g.j*x-g.h*y=g.j*(x-r*y)-(g.h-r*g.j)*y by ring]
    exact dvd_sub (dvd_mul_of_dvd_right tx g.j) (dvd_mul_of_dvd_left th y)
  have dv : (g.b:ℤ)^3 ∣ g.a*y-g.c*x := by
    rw [show g.a*y-g.c*x=(g.a-r*g.c)*y-g.c*(x-r*y) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ta y) (dvd_mul_of_dvd_right tx g.c)
  have du' : g.det ∣ g.j*x-g.h*y := hd'.elim (fun e => e ▸ du) (fun e => by simpa [e] using du)
  have dv' : g.det ∣ g.a*y-g.c*x := hd'.elim (fun e => e ▸ dv) (fun e => by simpa [e] using dv)
  obtain ⟨u,hu⟩ := du'
  obtain ⟨v,hv⟩ := dv'
  have hxx : x = g.x u v := by
    apply mul_left_cancel₀ hn
    calc
      g.det*x = g.a*(g.j*x-g.h*y)+g.h*(g.a*y-g.c*x) := by unfold Grid.det; ring
      _ = _ := by rw [hu,hv]; unfold Grid.x; ring
  have hyy : y = g.y u v := by
    apply mul_left_cancel₀ hn
    calc
      g.det*y = g.c*(g.j*x-g.h*y)+g.j*(g.a*y-g.c*x) := by unfold Grid.det; ring
      _ = _ := by rw [hu,hv]; unfold Grid.y; ring
  have bu := cramer_bound (R:=g.U) hu hc.bound_x hc.swap.bound_x (by simpa [hd] using hub)
  have bv := cramer_bound (R:=g.V) hv hc.swap.bound_x hc.bound_x (by simpa [hd] using hvb)
  have poscase (u v : ℤ) (hu : |u|≤(g.U:ℤ)) (hv : |v|≤(g.V:ℤ)) (hv0 : 0≤v)
      (h : Candidate g.b (g.x u v) (g.y u v)) : False := by
    have u0 : 0≤u+g.U := by have := abs_le.mp hu; omega
    have u1 := abs_le.mp hu
    have v1 := abs_le.mp hv
    have hi : (u+(g.U:ℤ)).toNat<2*g.U+1 := by omega
    have hj : v.toNat≤g.V := by omega
    apply hgrid _ _ hi hj
    simpa [Grid.xi,Grid.yi,Int.toNat_of_nonneg u0,Int.toNat_of_nonneg hv0] using h
  rw [hxx,hyy] at hc
  rcases le_total 0 v with h|h
  · exact poscase u v bu bv h hc
  · apply poscase (-u) (-v) (by simpa) (by simpa) (by omega)
    simpa only [Grid.x,Grid.y,mul_neg,← neg_add] using hc.negBoth

end Gaussian191889

namespace Gaussian191889

theorem candidate_of_gaussian (b : ℕ) (B W : GaussianInt) (hB : B.norm=(b:ℤ)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm < (capNorm:ℤ) → ∃ x y : ℤ, Candidate b x y := by
  let a := B^3*W^2
  change 0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm < (capNorm:ℤ) → _
  rintro hp horder ⟨x,hx⟩ ⟨y,hy⟩ hc hl
  have hs : a.norm = x^4+y^4 := by
    rw [show a.norm=a.re^2+a.im^2 by simp [Zsqrtd.norm,pow_two],hx,hy]
    ring
  have hf : a.norm=(b:ℤ)^3*W.norm^2 := by
    change Zsqrtd.normMonoidHom (B^3*W^2) = _
    rw [map_mul,map_pow,map_pow]; change B.norm^3*W.norm^2 = _; rw [hB]
  have hypos := hp.trans_le horder
  have hn : x≠0 := by rintro rfl; simp [hx] at hp
  have hn' : y≠0 := by rintro rfl; simp [hy] at hypos
  rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul] at hc
  exact ⟨x,y,hn,hn',(hc.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..),
    hs ▸ hl,W.norm,hs.symm.trans hf⟩

/-- Exchange of the coordinates and sign changes generate a four-element orbit of slopes. -/
def Orbit (b : ℕ) (r s : ℤ) : Prop :=
  let M : ℤ := (b:ℤ)^3
  r ≡ s [ZMOD M] ∨ r ≡ -s [ZMOD M] ∨ s*r ≡ 1 [ZMOD M] ∨ s*r ≡ -1 [ZMOD M]

theorem excludes_orbit {b : ℕ} {r s : ℤ} (hs : Excludes b s) (hc : Orbit b r s) :
    Excludes b r := by
  intro x y hx h
  rcases hc with eq|eq|eq|eq
  · exact hs x y (hx.trans (eq.mul_right y)) h
  · have hh := (hx.trans (eq.mul_right y)).neg
    exact hs (-x) y (by simpa using hh) h.negFirst
  · have hh := (hx.mul_left s).trans (by simpa [mul_assoc] using eq.mul_right y)
    exact hs y x hh.symm h.swap
  · have hh := (hx.mul_left s).trans (by simpa [mul_assoc] using eq.mul_right y)
    exact hs (-y) x hh.symm h.swap.negFirst

theorem gaussian_from_exclusion (bs : List ℕ)
    (cover : ∀ b∈bs, ∀ x y : ℤ, Candidate b x y → False) (b : ℕ) (hb : b∈bs) (B W : GaussianInt)
    (hB : B.norm=(b:ℤ)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm < (capNorm:ℤ) → False := by
  dsimp only
  intro h0 h1 h2 h3 h4 h5
  obtain ⟨x,y,h⟩ := candidate_of_gaussian b B W hB h0 h1 h2 h3 h4 h5
  exact cover b hb x y h

end Gaussian191889

namespace Gaussian191889

theorem step_from_orbits (roots reps : ℕ → List ℤ)
    (classify : ∀ {b : ℕ}, b∈([1921,3649,4097,5617,5729,6817,7633,9553]:List ℕ) →
      ∀ x y : ℤ, x.natAbs.Coprime y.natAbs → (b:ℤ)^3 ∣ x^4+y^4 →
      ∃ r∈roots b, x ≡ r*y [ZMOD (b:ℤ)^3])
    (family : ∀ b∈([1921,3649,4097,5617,5729,6817,7633,9553]:List ℕ),
      ∀ r∈roots b, ∃ s∈reps b, Orbit b r s)
    (rep : ∀ {b : ℕ}, b∈([1921,3649,4097,5617,5729,6817,7633,9553]:List ℕ) →
      ∀ {s : ℤ}, s∈reps b → Excludes b s) : OMA.R_mo_191889_R1_H1_R1.H3 := by
  intro b hb B W hB _
  apply gaussian_from_exclusion _ _ b hb B W hB
  intro b hb x y h
  obtain ⟨z, hz⟩ := h.square
  obtain ⟨r,hr,hxy⟩ := classify hb x y h.cop ⟨z^2,hz⟩
  obtain ⟨s,hs,hor⟩ := family b hb r hr
  exact excludes_orbit (rep hb hs) hor x y hxy h

end Gaussian191889

namespace Gaussian191889

private theorem local_root {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (rs : Fin 4 → ℤ)
    (hlist : ∀ z : ZMod p, z^4+1=0 → ∃ i, z = (rs i : ZMod p))
    (hlift : ∀ i, (p:ℤ)^3 ∣ (rs i)^4+1)
    {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs) (hd : (p:ℤ)^3 ∣ x^4+y^4) :
    ∃ i, x ≡ rs i*y [ZMOD (p:ℤ)^3] := by
  have h1 : (p:ℤ) ∣ x^4+y^4 := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hd
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h1
  push_cast at hf
  obtain ⟨u,v,hbez⟩ := Int.isCoprime_iff_nat_coprime.mpr hc
  have hb := congrArg (fun h : ℤ => (h : ZMod p)) hbez
  push_cast at hb
  have hy : (y : ZMod p) ≠ 0 := by
    intro h
    have hx : (x : ZMod p) = 0 := by simpa [h] using hf
    simp [hx,h] at hb
  have hx : (x : ZMod p) ≠ 0 := by
    intro h
    have h' : (y : ZMod p) = 0 := by simpa [h] using hf
    exact hy h'
  have hratio : ((x : ZMod p) / y)^4 + 1 = 0 := by
    field_simp
    simpa using hf
  obtain ⟨i,hi⟩ := hlist _ hratio
  have hxy : (x : ZMod p) = (rs i : ZMod p)*(y : ZMod p) := (div_eq_iff hy).mp hi
  let a := rs i * y
  have hxa : (a : ZMod p) = (x : ZMod p) := by simpa only [a, Int.cast_mul] using hxy.symm
  have hn : ¬ (p : ℤ) ∣ (x+a)*(x^2+a^2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxa]
    have hm : (2:ZMod p)*(x:ZMod p)≠0 := mul_ne_zero h2 hx
    have hm' : (2:ZMod p)*(x:ZMod p)^2≠0 := mul_ne_zero h2 (pow_ne_zero _ hx)
    simpa only [two_mul] using mul_ne_zero hm hm'
  have hcop : IsCoprime ((p:ℤ)^3) ((x+a)*(x^2+a^2)) :=
    ((Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)).coprime_iff_not_dvd.mpr hn).pow_left
  have hdiff : (p:ℤ)^3 ∣ (x-a)*((x+a)*(x^2+a^2)) := by
    have he : (x-a)*((x+a)*(x^2+a^2)) = (x^4+y^4) - ((rs i)^4+1)*y^4 := by
      dsimp only [a]
      ring
    rw [he]
    exact dvd_sub hd (dvd_mul_of_dvd_left (hlift i) (y^4))
  exact ⟨i, (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_right hdiff)).symm⟩

private theorem combine_roots {b p q : ℕ} (hb : b=p*q)
    (hc : ((p:ℤ)^3).natAbs.Coprime ((q:ℤ)^3).natAbs)
    {x y : ℤ} {s t r : ℤ} (hs : x ≡ s*y [ZMOD (p:ℤ)^3])
    (ht : x ≡ t*y [ZMOD (q:ℤ)^3]) (hrs : s ≡ r [ZMOD (p:ℤ)^3])
    (hrt : t ≡ r [ZMOD (q:ℤ)^3]) : x ≡ r*y [ZMOD (b:ℤ)^3] := by
  rw [hb, Nat.cast_mul, mul_pow, ← Int.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨hs.trans (hrs.mul_right y), ht.trans (hrt.mul_right y)⟩

-- Computed root data. Each finite certificate below is checked by the kernel.
private def localValues : ℕ → Fin 4 → ℤ
  | 17 => ![1022, 399, 4514, 3891]
  | 41 => ![46292, 42859, 26062, 22629]
  | 89 => ![664219, 270241, 434728, 40750]
  | 113 => ![823562, 866302, 576595, 619335]
  | 137 => ![578698, 913831, 1657522, 1992655]
  | 233 => ![11028601, 3261165, 9388172, 1620736]
  | 241 => ![3493062, 470221, 13527300, 10504459]
  | 337 => ![35979553, 8377931, 29894822, 2293200]
  | 401 => ![37850836, 62858452, 1622749, 26630365]
  | 449 => ![85094572, 64726166, 25792683, 5424277]
  | _ => fun _ => 0

private def firstFactor : ℕ → ℕ
  | 1921 => 17
  | 3649 => 41
  | 4097 => 17
  | 5617 => 41
  | 5729 => 17
  | 6817 => 17
  | 7633 => 17
  | 9553 => 41
  | _ => 1

private def joined : ℕ → Fin 4 → Fin 4 → ℤ
  | 1921 => ![![2847659343, 3097323264, 3933913817, 4183577738], ![3447904495, 3697568416, 4534158969, 4783822890], ![2305130071, 2554793992, 3391384545, 3641048466], ![2905375223, 3155039144, 3991629697, 4241293618]]
  | 3649 => ![![44937503186, 2287189677, 46057469436, 3407155927], ![24530060574, 30466915514, 25650026824, 31586881764], ![17000286685, 22937141625, 18120252935, 24057107875], ![45180012522, 2529699013, 46299978772, 3649665263]]
  | 4097 => ![![46069334673, 5641471184, 29534299089, 57876256273], ![51598355468, 11170491979, 35063319884, 63405277068], ![5364543605, 33706500789, 57599328694, 17171465205], ![10893564400, 39235521584, 63128349489, 22700486000]]
  | 5617 => ![![161846679224, 107306045874, 41971281188, 164650867951], ![21551088191, 144230674954, 78895910268, 24355276918], ![152864943195, 98324309845, 32989545159, 155669131922], ![12569352162, 135248938925, 69914174239, 15373540889]]
  | 5729 => ![![48259648333, 125734371536, 32485189366, 109959912569], ![132689341451, 22130029165, 116914882484, 6355570198], ![181678465291, 71119153005, 165904006324, 55344694038], ![78074122920, 155548846123, 62299663953, 139774387156]]
  | 6817 => ![![301358503109, 220717528274, 136185919261, 55544944426], ![74320194388, 310475360066, 225943751053, 145302776218], ![171493364295, 90852389460, 6320780447, 242475946125], ![261251196087, 180610221252, 96078612239, 15437637404]]
  | 7633 => ![![119117381007, 231702460757, 56690592157, 169275671907], ![143919545633, 256504625383, 81492756783, 194077836533], ![250641268604, 363226348354, 188214479754, 300799559504], ![275443433230, 388028512980, 213016644380, 325601724130]]
  | 9553 => ![![268316115708, 182267557998, 448504280844, 362455723134], ![46750328816, 832506726483, 226938493952, 140889936242], ![730915019135, 644866461425, 39298228894, 825054626561], ![509349232243, 423300674533, 689537397379, 603488839669]]
  | _ => fun _ _ => 0

def roots (b : ℕ) : List ℤ :=
  (List.finRange 4).flatMap fun i => (List.finRange 4).map (joined b i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem all_local (p : ℕ) (hp : p ∈ [17, 41, 89, 113, 137, 233, 241, 337, 401, 449])
    {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs) (hd : (p:ℤ)^3 ∣ x^4+y^4) :
    ∃ i, x ≡ localValues p i*y [ZMOD (p:ℤ)^3] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact @local_root _ ⟨by decide⟩ (by decide) (localValues _) (by decide) (by decide) x y hc hd

private theorem table_data (b : ℕ) (hb : b ∈ [1921, 3649, 4097, 5617, 5729, 6817, 7633, 9553]) :
    let p := firstFactor b
    let q := b/p
    b=p*q ∧ p∈[17, 41, 89, 113, 137, 233, 241, 337, 401, 449] ∧ q∈[17, 41, 89, 113, 137, 233, 241, 337, 401, 449] ∧
    ((p:ℤ)^3).natAbs.Coprime ((q:ℤ)^3).natAbs ∧
    (p:ℤ)^3∣(b:ℤ)^3 ∧ (q:ℤ)^3∣(b:ℤ)^3 ∧
    ∀ i j : Fin 4, (localValues p i ≡ joined b i j [ZMOD (p:ℤ)^3]) ∧
      (localValues q j ≡ joined b i j [ZMOD (q:ℤ)^3]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem classify {b : ℕ} (hb : b ∈ [1921, 3649, 4097, 5617, 5729, 6817, 7633, 9553]) (x y : ℤ)
    (hc : x.natAbs.Coprime y.natAbs) (hd : (b:ℤ)^3 ∣ x^4+y^4) :
    ∃ r ∈ roots b, x ≡ r*y [ZMOD (b:ℤ)^3] := by
  obtain ⟨hfac,hp,hq,hcop,hpb,hqb,crt⟩ := table_data b hb
  obtain ⟨i, hi⟩ := all_local _ hp hc (hpb.trans hd)
  obtain ⟨j, hj⟩ := all_local _ hq hc (hqb.trans hd)
  refine ⟨joined b i j, ?_, combine_roots hfac hcop hi hj (crt i j).1 (crt i j).2⟩
  simp only [roots, List.mem_flatMap, List.mem_map]
  exact ⟨i, List.mem_finRange _, j, List.mem_finRange _, rfl⟩

end Gaussian191889

namespace Gaussian191889
def finitePrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
theorem finitePrimes_pos : ∀ p∈finitePrimes, 1<p := by decide
end Gaussian191889

namespace Gaussian191889

/-- The q by q Boolean matrix of possible coefficient residues is packed row-major. -/
abbrev Raw := ℕ × ℕ

def rawCorrect (g : Grid) (m : Raw) : Bool :=
  let q := m.1
  let sq := squareBits q
  (List.range q).all fun v => (List.range q).all fun i =>
    !(localBit g q sq i v) || m.2.testBit (q*v+i)

private theorem rawCorrect_spec {g : Grid} {m : Raw} {i v : ℕ} (hp : 1 < m.1)
    (ok : rawCorrect g m=true) (h : Candidate g.b (g.xi i v) (g.yi i v)) :
    m.2.testBit (m.1*(v%m.1)+i%m.1)=true := by
  simp only [rawCorrect,List.all_eq_true] at ok
  have hv := ok (v%m.1) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (i%m.1) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  obtain ⟨z,hz⟩ := h.square
  have hl := localBit_spec g hp h.cop (z:=(g.b:ℤ)^2*z) (by rw [hz];ring)
  simpa [hl] using hv

def baseRow (m : Raw) (v : ℕ) : ℕ :=
  (m.2 >>> (m.1*(v%m.1))) &&& ((1 <<< m.1)-1)

private theorem baseRow_spec {m : Raw} {i v} (hp : 0 < m.1)
    (h : m.2.testBit (m.1*(v%m.1)+i%m.1)=true) :
    (baseRow m v).testBit (i%m.1)=true := by
  simpa [baseRow,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt _ hp] using h

private theorem baseRow_lt (m : Raw) (v : ℕ) : baseRow m v<2^m.1 := by
  unfold baseRow
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

structure Stripe where
  word : Raw
  factor : ℕ

def makeStripe (g : Grid) (m : Raw) : Stripe :=
  ⟨m,tile m.1 1 (((2*g.U+1)/m.1).log2+1)⟩

def applyStripes (v acc : ℕ) : List Stripe → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else
      applyStripes v (acc &&& (baseRow t.word v*t.factor)) ts

private theorem stripe_sound {g : Grid} {m : Raw} {i v : ℕ}
    (hp : 1 < m.1) (ok : rawCorrect g m=true) (hi : i < 2*g.U+1)
    (h : Candidate g.b (g.xi i v) (g.yi i v)) :
    (baseRow m v*(makeStripe g m).factor).testBit i=true := by
  unfold makeStripe
  rw [←tile_as_mul _ _ (by omega : 0 < m.1) (baseRow_lt m v)]
  apply tile_spec
  · have hlog : (2*g.U+1)/m.1 < 2^(((2*g.U+1)/m.1).log2+1) := Nat.lt_log2_self
    have hZ := (Nat.div_lt_iff_lt_mul (by omega : 0 < m.1)).mp hlog
    exact hi.trans_le (by simpa only [mul_comm m.1] using hZ.le)
  · exact baseRow_spec (by omega) (rawCorrect_spec hp ok h)

private theorem stripes_sound (g : Grid) (ms : List Raw) {i v : ℕ}
    (hm : ∀ m∈ms, 1 < m.1 ∧ rawCorrect g m=true)
    (hi : i < 2*g.U+1) (h : Candidate g.b (g.xi i v) (g.yi i v))
    (acc : ℕ) (ha : acc.testBit i=true) :
    (applyStripes v acc (ms.map (makeStripe g))).testBit i=true := by
  induction ms generalizing acc with
  | nil => exact ha
  | cons m ms ih =>
    have hn : acc≠0 := by rintro rfl; simp at ha
    simp only [List.map_cons,applyStripes,if_neg hn]
    apply ih (fun q hq=>hm q (by simp [hq])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    have ho := hm m (by simp)
    exact ⟨ha,stripe_sound ho.1 ho.2 hi h⟩

def rawAudit (g : Grid) (ms : List Raw) (ex : Hints) (s n : ℕ) : Bool :=
  let ts := ms.map (makeStripe g)
  let full := (1 <<< (2*g.U+1))-1
  let hints := ex.toArray
  (List.range n).all fun j =>
    let v := s+j
    let es := hintLookup hints v 24 0 hints.size
    let bits := applyStripes v full ts
    es.all (fun i => !(feasible g i v)) && bits == (bits &&& exceptionBits v (es.map fun i => (v,i)))

theorem rawAudit_sound {g : Grid} (hb : 0<g.b) {ms : List Raw}
    (hm : ∀ m∈ms, 1 < m.1 ∧ rawCorrect g m=true)
    {ex : Hints} {lo len i v : ℕ} (hi : i < 2*g.U+1) (hv0 : lo≤v) (hv : v<lo+len)
    (cert : rawAudit g ms ex lo len=true) : ¬ Candidate g.b (g.xi i v) (g.yi i v) := by
  intro h
  simp only [rawAudit,List.all_eq_true] at cert
  have row := cert (v-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(v-lo)=v by omega] at row
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',beq_iff_eq,Nat.shiftLeft_eq,Nat.one_mul] at row
  have base := stripes_sound g ms hm hi h (2^(2*g.U+1)-1) (by simp [hi])
  have hh := congrArg (fun m => m.testBit i) row.2
  simp only [Nat.testBit_land,base,Bool.true_and] at hh
  obtain ⟨i',hm,he⟩ := List.mem_map.mp (exception_mem _ hh.symm)
  have eq : i'=i := congrArg Prod.snd he
  have bad := row.1 i (eq ▸ hm)
  simp [feasible_of_candidate hb h] at bad

end Gaussian191889



namespace Gaussian191889

def packRows (q : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | v+1 => (packRows q f v) ||| ((lowMask (fun i=>f i v) q) <<< (q*v))

theorem packRows_spec (q : ℕ) (f : ℕ → ℕ → Bool) {i v n : ℕ}
    (hi : i<q) (hv : v<n) (hf : f i v=true) :
    (packRows q f n).testBit (q*v+i)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [packRows,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : v=n
    · subst v
      right
      simpa [Nat.testBit_shiftLeft] using lowMask_spec (fun j=>f j n) hi hf
    · exact Or.inl (ih (by omega))

def computed (g : Grid) (q : ℕ) : Raw :=
  let sq := squareBits q
  (q,packRows q (localBit g q sq) q)

theorem computed_correct (g : Grid) (q : ℕ) : rawCorrect g (computed g q)=true := by
  simp only [rawCorrect,computed,List.all_eq_true,List.mem_range]
  intro v hv i hi
  by_cases h : localBit g q (squareBits q) i v=true
  · simp [h,packRows_spec q (localBit g q (squareBits q)) hi hv h]
  · simp [h]

theorem computed_sound {g : Grid} (hb : 0<g.b) {ps : List ℕ} (hp : ∀ p∈ps, 1<p)
    {ex : Hints} {lo len i v : ℕ} (hi : i<2*g.U+1) (hv0 : lo≤v) (hv : v<lo+len)
    (cert : rawAudit g (ps.map (computed g)) ex lo len=true) : ¬ Candidate g.b (g.xi i v) (g.yi i v) := by
  apply rawAudit_sound hb (ms:=ps.map (computed g)) _ hi hv0 hv cert
  intro m hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact ⟨hp q hq,computed_correct g q⟩

end Gaussian191889


namespace Gaussian191889
private def cell0 : Grid := ⟨1921,5628,-1307,275447,1195619,275092,1296⟩
private def hints0 : Hints := [(2,[336699]),(3,[125690]),(8,[397713]),(9,[129411,285260,387806]),(12,[86319]),(13,[43670]),(16,[473963]),(18,[332025]),(22,[267779]),(23,[35763]),(24,[261111,394211]),(31,[284309]),(33,[164523,265935,392618]),(39,[15546,133005,405860,440601]),(44,[72015]),(46,[350729]),(48,[436673]),(51,[198684]),(57,[382866,469991,498179]),(66,[290933,474843]),(69,[65300,275081,398876,405441,420260]),(73,[294623,415925]),(78,[56823,254003]),(81,[85314]),(83,[456360]),(92,[225441,315729]),(93,[180218,246813,402810,443603,488120]),(96,[191943,533769]),(99,[225261]),(101,[226308,525174]),(108,[193725,245033]),(113,[506253]),(117,[371139]),(121,[167033,302813,376439]),(123,[431810,544325]),(128,[65943]),(137,[2556]),(138,[8055,15963]),(139,[60971]),(143,[56448]),(144,[330791,517475]),(149,[277710,447726]),(153,[447948]),(163,[84770]),(167,[209364]),(171,[129168,279963,371774]),(176,[8919]),(179,[127506,171675]),(181,[70478]),(187,[391016,496289]),(191,[227814]),(194,[178971,240651]),(198,[388493]),(199,[319970]),(207,[15161,306314,530039]),(208,[355823]),(209,[111246,241446,494556,516090]),(211,[202709]),(213,[63705,97038,486770]),(216,[132353]),(219,[539996]),(221,[80619]),(226,[278879,528509]),(227,[65496]),(228,[31325,62033,335915]),(229,[516080]),(241,[207563]),(243,[399495]),(246,[380643,521553]),(247,[371639]),(249,[102695]),(253,[17000,196820]),(254,[157425]),(264,[431261,491255]),(271,[340223]),(272,[173121]),(279,[87786,467520,502545]),(281,[132609]),(283,[414125]),(286,[31049]),(291,[426713]),(292,[352169]),(297,[154781]),(298,[369305]),(299,[58305]),(303,[155018,279965]),(304,[478421]),(309,[349010]),(313,[440873]),(314,[487335]),(317,[9354]),(321,[521933]),(341,[208578]),(342,[340419,460149]),(346,[50579]),(353,[205755,536205]),(356,[343779]),(359,[70776,344640]),(361,[533624]),(363,[78033,235218,437865,448898]),(369,[392055]),(374,[150771]),(381,[104279,208998]),(383,[441090]),(384,[259065]),(386,[148383]),(389,[536166]),(391,[53078,335924]),(396,[207129]),(397,[524999]),(403,[438935]),(408,[37415]),(414,[86085]),(416,[402009]),(417,[133694]),(418,[383543,459665,550115]),(421,[303803]),(426,[243963]),(428,[440523]),(429,[216446,241241,522686]),(431,[240498]),(436,[413093]),(439,[395555]),(447,[100641,356019]),(449,[278436]),(451,[236129,239279,509444]),(453,[22055,25773,79743]),(454,[299291,305435]),(456,[130439,212489,494159]),(457,[519371]),(459,[91040]),(467,[250101]),(471,[31958]),(479,[341556,365481]),(482,[498051]),(491,[97824]),(492,[123461]),(494,[280005]),(496,[489203]),(507,[510089]),(513,[401625]),(521,[296658]),(523,[137063]),(524,[398355]),(527,[431781]),(528,[98055]),(529,[309440,414161]),(533,[329025]),(552,[367691]),(554,[8235]),(557,[155616]),(558,[277335,411375]),(561,[92453,119423,183623,382689,404039]),(562,[58079,467819]),(568,[65663]),(569,[35391,233925,254880]),(572,[506439]),(579,[205385]),(589,[109871,163880]),(591,[13524,346959,525293]),(593,[208998]),(594,[214941]),(597,[71934]),(598,[326753]),(601,[80474]),(613,[476363]),(618,[80195]),(619,[18716,340310,522401]),(624,[293961]),(627,[25136,140456,439094,452711]),(628,[50945,97985]),(633,[3225,293955]),(639,[62600,195681,317471,420450,450186]),(641,[158073,314994]),(642,[125289,252479]),(647,[433566]),(648,[141183,341985]),(652,[70559,329321]),(656,[166533]),(657,[239651,312969,427529]),(659,[300495]),(662,[46179,158691]),(663,[8825,247680]),(669,[163736,522045]),(673,[226670]),(674,[198201]),(676,[140573]),(677,[139134]),(681,[341438,493689]),(682,[215579]),(683,[160908]),(684,[310365,371675]),(691,[164618]),(692,[221271]),(697,[491189]),(699,[341741]),(702,[529811]),(704,[332961,418815]),(713,[425055]),(718,[129473]),(719,[211371]),(722,[94359]),(723,[334953]),(724,[521225]),(727,[419771]),(729,[82956]),(733,[526073]),(738,[381345,391263]),(741,[105324,246728,268164,362993]),(744,[4325]),(753,[201150]),(757,[212369]),(759,[39765,290016,403536,413301,447866]),(768,[486405]),(769,[191321,507551]),(771,[98139,397223]),(772,[82109,397019]),(778,[369113]),(781,[39563,338609,367388]),(792,[101049,379109]),(801,[327779]),(803,[24390,145833,176475,294180,381510,394320]),(807,[137136,281214]),(811,[140918,495503]),(816,[56943,372923]),(821,[158553]),(824,[331791]),(827,[339651,544764]),(828,[247845]),(831,[2943,150663,206993,451589]),(836,[122043]),(837,[82629,125949,241386,291086,402764,515339]),(843,[73218,316890]),(852,[430061]),(858,[166935]),(863,[122388,260430]),(864,[212471]),(866,[229833,315279]),(873,[38565]),(874,[30311,447185,449255,527951]),(883,[51500]),(891,[73178,111279,151524,159924,329793]),(892,[273299]),(894,[349925,534455]),(897,[205209,228659,321401,385169,398126,425009,514121,535604]),(912,[381521,391089]),(913,[409163,504110]),(918,[77753,326525]),(919,[380771]),(921,[168638]),(922,[339149,371741]),(923,[466323]),(927,[195206]),(932,[149421]),(933,[43553,123570,179930]),(936,[163523]),(939,[228600,371510,504255]),(941,[531654]),(942,[491721]),(943,[39230,301415,337868,379763,410315]),(958,[230315]),(961,[461834]),(964,[172115]),(967,[434396,490769]),(968,[238923]),(969,[206010,245616,270071]),(977,[26481]),(978,[515805]),(979,[483986,523511]),(981,[128363,293283]),(982,[126569]),(984,[20825]),(993,[360908,523373]),(1019,[131916]),(1023,[427430]),(1031,[212799]),(1033,[395360]),(1038,[255405,470763]),(1041,[338424]),(1042,[99731]),(1049,[419346]),(1053,[357873,494988,527763]),(1056,[275783,278133,435959]),(1059,[40106,172760,225536]),(1077,[253451]),(1079,[464010]),(1083,[190235,317945]),(1086,[283529]),(1089,[533601]),(1101,[79208]),(1108,[205523]),(1109,[2526,541380]),(1112,[517899]),(1114,[273431]),(1119,[27416,302261,506085]),(1122,[544389]),(1126,[266669]),(1132,[95891]),(1133,[401463,485958]),(1137,[233636]),(1138,[98873,401933]),(1144,[70685]),(1149,[135701,462816]),(1151,[18459]),(1152,[70749]),(1158,[420315,454613]),(1163,[527388]),(1164,[149211]),(1167,[72404]),(1171,[335813]),(1173,[167895,233388,274905,296360,498665]),(1174,[504545]),(1177,[75506,84566]),(1178,[528615]),(1179,[548456]),(1182,[430469]),(1191,[209724,540089]),(1196,[323469]),(1199,[533676]),(1201,[47873,351839,418829]),(1207,[87119,314846,486254]),(1209,[20130,323151]),(1213,[403430,448805]),(1214,[188745]),(1223,[333993]),(1226,[52713,441633]),(1228,[179585]),(1231,[146273,360089,471524]),(1233,[204665]),(1236,[242103,521459]),(1237,[144776]),(1241,[139554]),(1242,[469139]),(1243,[181523]),(1249,[224525]),(1251,[56468,280164,311799]),(1254,[2255,98165,181245]),(1257,[472646,532229]),(1259,[443151]),(1261,[233729,507368]),(1271,[245523]),(1277,[153216]),(1278,[459353]),(1282,[15989]),(1287,[88124,341721,405546]),(1289,[192270]),(1291,[54929]),(1293,[64473])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check0 : PLift (rawAudit cell0 (finitePrimes.map (computed cell0)) hints0 0 1297=true) := ⟨by decide +kernel⟩

theorem exclude0 : Excludes 1921 2305130071 := by
  apply excludes_of_grid cell0 2305130071 (by unfold Grid.Valid cell0; decide +kernel)
  intro i v hi hv
  change v ≤ 1296 at hv
  exact computed_sound (g:=cell0) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check0.down
end Gaussian191889

namespace Gaussian191889
private def cell1 : Grid := ⟨1921,1526,-7675,888015,179186,199568,1720⟩
private def hints1 : Hints := [(1,[217753]),(10,[42305]),(11,[318198]),(17,[100878,379913]),(20,[202439,286017]),(22,[300143]),(31,[12058,191153]),(37,[100073,360578,388523]),(40,[369257,373555]),(41,[121293]),(44,[124743]),(50,[158549,210381,354515]),(55,[71960,78187,139087,225124,272642,289967,327226]),(64,[317873]),(79,[122528]),(82,[73333]),(83,[294738]),(85,[215870,376261]),(86,[335723]),(89,[158243]),(97,[156433]),(100,[47315,55637,106561]),(109,[157733]),(116,[117473]),(121,[194153,324038]),(124,[287413]),(125,[99861,294272]),(127,[42388]),(131,[184808]),(145,[82810,324121,384475]),(151,[360833]),(155,[127929,148392]),(157,[30503]),(158,[98093]),(160,[128257,223657,322759]),(164,[90483]),(176,[275093]),(178,[39643]),(185,[77897,113651,139490,322944,352710]),(187,[88298]),(193,[46328,108508,275458]),(194,[12953]),(200,[225987]),(205,[45535,304775,381307]),(212,[85563]),(215,[185556]),(220,[344887]),(223,[198848]),(229,[89693]),(232,[338863]),(241,[284143,343408,389558]),(242,[65633,121293]),(244,[348163]),(250,[133435,288317,330815,357637,380431]),(257,[371693]),(265,[228676,239414]),(269,[183023,368703]),(272,[163653]),(275,[151224,263490,303717,385365]),(283,[92758,366118]),(290,[35937,46085,47097,60099,69567]),(296,[236733,391203]),(305,[42905,74426,210552,230946,336090]),(310,[165377,345079]),(319,[27358,109358,239233]),(326,[281073]),(328,[156323]),(340,[248375]),(347,[77753]),(355,[161815,277042]),(358,[207983]),(359,[93303]),(362,[296753]),(365,[298542]),(367,[256768]),(370,[33911]),(374,[52473]),(386,[331713]),(401,[32973,140058]),(404,[50073]),(407,[220293,226163,303323,344348,381623]),(410,[23211,148941,311025]),(412,[283]),(419,[197733]),(425,[36410,127059,155004,199626,297440]),(430,[172691,238295,391355]),(433,[60808]),(443,[394593]),(457,[304543]),(461,[135383]),(473,[56123,136023,326148,397968]),(479,[82518]),(484,[3433]),(485,[58557,138516,174644,191586]),(493,[167033,279068,366398]),(499,[294413]),(500,[67911,347001]),(503,[301983]),(505,[278480,344621]),(515,[395651]),(527,[56513]),(530,[48975,397245]),(535,[115102]),(542,[268823]),(545,[141599,155456]),(550,[301781]),(557,[341303]),(562,[216713]),(565,[157697,356755]),(569,[175308]),(571,[118183]),(577,[8423]),(580,[104621,198551,313967]),(605,[306462]),(610,[375085]),(619,[167383]),(620,[62549]),(625,[56044,69401,184864]),(652,[295043]),(655,[122921,183091,318875]),(656,[384363]),(661,[153808]),(673,[93503]),(680,[137451,197669,370625]),(688,[104783]),(691,[97778,184208,251513]),(695,[352824]),(701,[20433]),(710,[225065]),(718,[2893,221173]),(719,[99738]),(725,[46292,51297,226307]),(730,[90275,343891,360187]),(731,[45128]),(733,[210653]),(734,[110243,321173]),(740,[246857]),(743,[128883,152288]),(745,[133216,218339]),(761,[123693]),(766,[230453]),(775,[12469,107080,146659,203539,228236]),(776,[367493]),(781,[104738,314698]),(785,[56739,83012]),(788,[197583]),(790,[343741]),(796,[316003]),(802,[41203,44393,259883]),(803,[225918,396768]),(808,[71903]),(809,[163853,395348]),(818,[208893,328703]),(820,[57127,151519]),(830,[197667]),(835,[354760]),(839,[48048]),(841,[135538]),(850,[383389]),(859,[173978]),(860,[93051,175511]),(865,[175946,229672,298615]),(869,[119948,217763]),(877,[367858]),(878,[90983]),(880,[105959]),(890,[35199]),(895,[65327,153440]),(899,[27248,67458,310008]),(905,[266570,270837]),(908,[385743]),(914,[163253]),(916,[69653,248293]),(925,[41164,83531,249130,357011]),(929,[209853,329268]),(935,[182487,187406,340421,346989]),(953,[12323]),(955,[233671,347444]),(956,[121193,233283]),(958,[116063]),(961,[272308]),(965,[148155]),(983,[23018,103928]),(985,[53642,262334]),(986,[64043]),(991,[83903]),(1000,[361609]),(1009,[176858]),(1010,[255797]),(1013,[177278]),(1025,[52425,270734,278555]),(1030,[149699]),(1051,[299768]),(1055,[138021]),(1060,[223091,307451,327611]),(1061,[153488,212328]),(1067,[230073,359748]),(1069,[257608]),(1073,[79823,119798,181023,291153]),(1075,[95201,191704,284069]),(1076,[216483,287583]),(1090,[330395]),(1097,[394808]),(1100,[116711,163811]),(1111,[59158]),(1115,[5322,208965]),(1130,[76325]),(1135,[240001,305689]),(1145,[126779,174435,279729]),(1147,[99623]),(1151,[258633]),(1160,[173489,272357,276887,308687]),(1165,[118579,159587]),(1177,[160678,398023]),(1189,[67253,150818]),(1195,[33091,343085]),(1199,[20583]),(1205,[26340,214680]),(1207,[38518,226468]),(1210,[78281,146159,302411]),(1226,[45723]),(1229,[52838,395963]),(1237,[260158]),(1240,[189041,384527]),(1241,[101418]),(1243,[328463]),(1247,[42983]),(1255,[251231]),(1256,[2423]),(1259,[334823]),(1264,[17333]),(1270,[258859]),(1271,[189128]),(1276,[4733,7393,290683,349903]),(1279,[247648]),(1285,[88985]),(1297,[398818]),(1303,[116903]),(1310,[371091]),(1312,[287963]),(1315,[345782]),(1319,[308433]),(1325,[86039,96705,117915,135800]),(1342,[40483]),(1343,[122913,201068,318458]),(1345,[29756,52927]),(1355,[97649,223199,254300]),(1360,[268247]),(1361,[216068,237453]),(1364,[53493]),(1370,[239631,285687]),(1373,[161703]),(1375,[298892,323485]),(1381,[66248]),(1385,[59657]),(1396,[393353]),(1397,[371043]),(1405,[332921,333559]),(1412,[74613]),(1415,[15810,308391]),(1418,[21993]),(1420,[230009]),(1427,[30338,48548]),(1436,[115353]),(1439,[194538]),(1441,[368438]),(1445,[25334,330182]),(1450,[110725]),(1465,[309652]),(1480,[8177,305969,335155]),(1487,[134873]),(1490,[37835]),(1502,[67533]),(1507,[387563]),(1517,[150363]),(1525,[7480,192811,198176]),(1529,[332403]),(1535,[103197,143216,166049,361644]),(1537,[238678,261613,314728]),(1543,[387503]),(1552,[387373]),(1555,[135845]),(1559,[258638]),(1565,[204660,219972]),(1570,[52915,167251,292601]),(1571,[101448]),(1579,[69593,270223,353753]),(1585,[242239,306545]),(1591,[2563,14848,248983,347438,355103]),(1594,[201953]),(1595,[11466,129402,186956,192444,193869,197957,217227,225222,249092,288420,288662,299660,329927]),(1601,[112448,270923]),(1616,[45143]),(1627,[391883]),(1628,[142883,223203,375213]),(1639,[147658]),(1640,[76779]),(1654,[244883]),(1655,[30291,212207]),(1660,[231697]),(1661,[310698]),(1682,[25973]),(1685,[165812]),(1699,[5033]),(1700,[248891]),(1705,[29654,281420,308344,326621,395315]),(1717,[383063]),(1720,[171809,176479])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check1 : PLift (rawAudit cell1 (finitePrimes.map (computed cell1)) hints1 0 1721=true) := ⟨by decide +kernel⟩

theorem exclude1 : Excludes 1921 2554793992 := by
  apply excludes_of_grid cell1 2554793992 (by unfold Grid.Valid cell1; decide +kernel)
  intro i v hi hv
  change v ≤ 1720 at hv
  exact computed_sound (g:=cell1) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check1.down
end Gaussian191889

namespace Gaussian191889
private def cell2 : Grid := ⟨1921,20027,36626,154451,-71505,42254,10594⟩
private def hints2 : Hints := [(1,[64909]),(22,[30973]),(31,[32809]),(46,[83851]),(86,[49001]),(121,[47026]),(124,[52339]),(128,[55539]),(134,[67577]),(149,[45329]),(172,[29929]),(179,[58574]),(181,[59869]),(187,[11099,18628]),(202,[40543]),(212,[64173]),(218,[4775]),(221,[15404]),(262,[22573]),(269,[25337]),(274,[36049]),(293,[13805]),(296,[44079]),(299,[38889]),(302,[17799]),(313,[26005]),(337,[35188]),(383,[50849]),(389,[5352]),(398,[5615]),(431,[32366]),(451,[24854]),(463,[72959]),(473,[59364]),(481,[22306]),(488,[11259]),(508,[46739]),(517,[7873]),(559,[37759,46747]),(583,[50624]),(593,[83555]),(629,[27467]),(641,[26564]),(656,[84381]),(673,[71714]),(676,[79519]),(682,[51083,59143]),(689,[41172]),(764,[61277]),(794,[79919]),(814,[34937,45749,48797]),(821,[66759]),(851,[35481]),(857,[75339]),(871,[77669]),(887,[79838]),(913,[14825]),(932,[75099]),(958,[43259]),(991,[18214]),(997,[49193]),(998,[76565]),(1016,[37031]),(1027,[42533]),(1028,[13515]),(1042,[47993]),(1066,[30989]),(1091,[79409]),(1094,[9999]),(1108,[26429,67085]),(1138,[43729]),(1144,[30079]),(1147,[12689]),(1174,[11627]),(1196,[61319]),(1198,[59039]),(1219,[78317]),(1229,[8952]),(1243,[30415,33920]),(1261,[7654]),(1271,[5234,22049,82884]),(1324,[4439]),(1331,[21491]),(1333,[9700]),(1381,[22439]),(1384,[41377]),(1388,[27399]),(1397,[43749]),(1409,[42059]),(1466,[82389]),(1471,[41336]),(1474,[17807]),(1481,[42341]),(1504,[61627]),(1549,[59599]),(1553,[67364]),(1571,[71376]),(1576,[16589]),(1588,[4549]),(1601,[291]),(1604,[73629]),(1612,[42323,56693]),(1619,[56522]),(1643,[12050]),(1696,[4651]),(1703,[1799]),(1721,[22811]),(1727,[76623]),(1733,[40709]),(1739,[6474]),(1793,[15720]),(1804,[1799,32539]),(1814,[3839]),(1817,[66989]),(1832,[17199]),(1853,[66210,70199]),(1859,[81984]),(1871,[33051]),(1907,[57503]),(1951,[29849]),(1961,[40176]),(1963,[55334]),(1969,[36194,78467]),(1978,[69775]),(1979,[7227]),(1991,[26886]),(1997,[40874]),(2021,[69549]),(2027,[20699]),(2041,[9146]),(2047,[13888,49628,55144]),(2083,[37484]),(2092,[19843]),(2099,[81182]),(2119,[53999,65327]),(2137,[58964]),(2143,[44360]),(2144,[28809]),(2158,[3629]),(2167,[69074]),(2179,[32099]),(2182,[3689]),(2231,[12944]),(2288,[21005]),(2297,[10104]),(2321,[48089]),(2329,[51212]),(2332,[51259]),(2347,[799]),(2377,[61298]),(2392,[63463]),(2396,[50981]),(2431,[13646]),(2449,[5752]),(2479,[76324]),(2491,[79211]),(2507,[73023]),(2531,[7046]),(2533,[18110]),(2557,[80678]),(2579,[8657]),(2614,[60059]),(2651,[67679]),(2663,[43995]),(2684,[37217]),(2693,[51510]),(2747,[8778]),(2761,[32171,44126]),(2777,[77829]),(2783,[24854]),(2819,[31769]),(2833,[1190,66794]),(2834,[10869]),(2846,[12459,37961]),(2848,[63335]),(2852,[40019]),(2879,[51159]),(2881,[46024]),(2882,[57779]),(2897,[5339]),(2899,[37402]),(2903,[11099]),(2927,[55788]),(2957,[61388]),(2959,[4357]),(3013,[58415]),(3023,[20429]),(3049,[2552,37387]),(3113,[67529]),(3133,[9259]),(3137,[32763]),(3146,[54879,74541]),(3149,[39329,71889]),(3182,[8469]),(3187,[22709]),(3188,[15705]),(3193,[38629]),(3217,[14788]),(3221,[68514]),(3223,[63644]),(3226,[54181]),(3229,[54229]),(3256,[45799]),(3278,[60795]),(3289,[68234]),(3292,[70199]),(3299,[34814]),(3317,[66233]),(3377,[978]),(3379,[81784]),(3392,[70593]),(3397,[7459,14158]),(3427,[18809]),(3434,[13167]),(3448,[18415]),(3476,[84119]),(3503,[44085]),(3523,[35584]),(3532,[523]),(3539,[79757]),(3551,[45899]),(3589,[38119]),(3593,[9020,17490]),(3604,[83347]),(3611,[14451]),(3634,[78217]),(3638,[72719]),(3641,[48224]),(3649,[50534]),(3652,[79873]),(3664,[60947]),(3701,[72839]),(3707,[17598,64568]),(3737,[55854]),(3749,[55809]),(3751,[73081]),(3764,[19859]),(3769,[9407,75394]),(3782,[60749]),(3784,[13787]),(3793,[75869]),(3802,[57653]),(3814,[56309]),(3821,[36209]),(3832,[83143]),(3854,[78999]),(3856,[8839]),(3907,[724]),(3908,[68685]),(3923,[26949]),(3988,[7739]),(3991,[50629]),(4034,[28827]),(4058,[8379]),(4082,[33053]),(4099,[68254]),(4108,[72619]),(4121,[25026]),(4166,[37631]),(4217,[55964]),(4229,[57102]),(4243,[65140]),(4261,[27794]),(4273,[250]),(4279,[20674]),(4301,[54264]),(4388,[66725]),(4397,[51729,82388]),(4399,[28454,41852]),(4429,[25144,33694]),(4456,[39221]),(4469,[8364,74927]),(4471,[16936]),(4474,[55229]),(4499,[21984]),(4547,[56888]),(4552,[61723]),(4577,[75654]),(4588,[11249,26549,46765]),(4597,[81578]),(4601,[27534]),(4609,[42817]),(4618,[70309]),(4619,[29697,76824]),(4622,[79353]),(4624,[31409]),(4633,[39880]),(4642,[81563]),(4679,[48404]),(4699,[36799]),(4702,[82709]),(4738,[46759]),(4766,[55089]),(4777,[36904]),(4847,[959]),(4889,[35207]),(4898,[29765]),(4939,[12067,48454]),(4957,[36434]),(4972,[683]),(5023,[23560]),(5029,[76844]),(5032,[73279]),(5048,[59895]),(5059,[41794]),(5083,[25499]),(5141,[51749]),(5167,[524]),(5179,[36632]),(5239,[30364]),(5242,[72833]),(5297,[68859]),(5317,[22909,69878]),(5333,[63570]),(5363,[39360]),(5381,[59349]),(5384,[5757]),(5416,[63851]),(5417,[60149]),(5444,[8247]),(5464,[30959]),(5483,[27815]),(5489,[1797]),(5503,[65014]),(5528,[76899]),(5554,[24037,43799]),(5563,[4735]),(5566,[36779]),(5569,[28082]),(5581,[78799]),(5603,[3260]),(5612,[47463]),(5633,[62885]),(5638,[73919]),(5644,[9037]),(5648,[50249]),(5668,[16565,20959]),(5671,[61066]),(5704,[55159]),(5707,[45388]),(5731,[6329]),(5734,[63617]),(5777,[1989]),(5801,[6881]),(5819,[15674,43977]),(5821,[64106,71126]),(5828,[79989]),(5857,[7708]),(5863,[8425,36860]),(5911,[3161,61859]),(5917,[27268,59419]),(5939,[66429]),(5951,[61599]),(5953,[53470]),(5962,[31039]),(5983,[76010]),(5989,[56812]),(5996,[17981]),(6011,[49361]),(6071,[6234]),(6089,[35507,54437]),(6109,[14252]),(6116,[23261]),(6131,[67481]),(6142,[13943]),(6149,[62754]),(6157,[47038]),(6161,[57396]),(6184,[20657]),(6193,[83720]),(6197,[76938]),(6199,[6782]),(6227,[74408,79778]),(6236,[84281]),(6281,[47279,47946]),(6287,[27194]),(6292,[52813]),(6298,[19285]),(6323,[77595]),(6353,[43719]),(6368,[42605]),(6383,[55334,65040]),(6407,[70749]),(6413,[11154,65280]),(6418,[56405]),(6458,[53879]),(6478,[299,46345]),(6493,[16475]),(6499,[47879]),(6509,[20814]),(6541,[53956,70181]),(6551,[54269]),(6557,[49319]),(6571,[11434]),(6572,[31893,49463]),(6578,[18729,65685]),(6586,[52589]),(6599,[81152]),(6607,[4633]),(6616,[2119]),(6619,[42839]),(6623,[25395]),(6653,[40355,49095]),(6673,[27839]),(6683,[72660]),(6697,[48419]),(6703,[31849,81724]),(6739,[28819,62119]),(6751,[13319]),(6781,[38984]),(6799,[63449,79979]),(6817,[27194]),(6851,[44744,50586]),(6877,[65449]),(6892,[67583]),(6898,[17645]),(6899,[61599]),(6901,[70561]),(6911,[56546]),(6914,[18089]),(6932,[38493]),(6952,[1069]),(6974,[37377]),(6994,[14929,23789]),(7001,[27189]),(7057,[31613,72719]),(7066,[76951]),(7069,[49292]),(7078,[75445]),(7093,[73784]),(7124,[42239]),(7141,[5984]),(7153,[4555,44644,80695]),(7184,[3909]),(7208,[64019]),(7243,[8485]),(7253,[73739]),(7262,[1523]),(7289,[43284]),(7327,[32308]),(7333,[11219]),(7379,[15357,18899]),(7381,[9329]),(7393,[38974]),(7426,[23651]),(7439,[27314]),(7463,[24750]),(7508,[36629]),(7514,[10017]),(7577,[66309]),(7591,[56546]),(7601,[68991]),(7618,[80965]),(7634,[63987]),(7639,[14312]),(7666,[52769]),(7673,[47855]),(7682,[43763]),(7691,[47309]),(7697,[26453]),(7711,[67919]),(7736,[11961]),(7741,[61081]),(7748,[16959]),(7751,[10559,72479,80969]),(7768,[78505]),(7769,[14792]),(7787,[72324]),(7843,[28865,56165]),(7862,[9803]),(7891,[19111]),(7892,[11513]),(7913,[32940]),(7936,[24361]),(7949,[4079]),(7954,[37657]),(7967,[1403]),(7969,[78827]),(7991,[53549]),(7997,[48299,80219]),(8002,[28519]),(8026,[20789,32639]),(8041,[62336,73864]),(8077,[56759]),(8114,[44549]),(8122,[12863]),(8129,[55017]),(8143,[28225]),(8177,[39054]),(8233,[24769]),(8251,[69359,75274]),(8257,[30734]),(8272,[3979,38293]),(8279,[67112]),(8317,[73184]),(8377,[63094]),(8423,[61055]),(8426,[7701]),(8446,[26639]),(8464,[60749]),(8471,[56376]),(8473,[69290]),(8509,[82549]),(8527,[16934]),(8536,[56669,65051]),(8539,[30049]),(8549,[51902]),(8566,[20951]),(8567,[43254]),(8593,[69859]),(8611,[76529]),(8627,[18983,45623]),(8639,[25107]),(8684,[50267]),(8692,[6209]),(8696,[43529]),(8717,[18308]),(8719,[9394]),(8782,[65279]),(8801,[51684]),(8803,[67585]),(8822,[16089]),(8867,[37464,56024]),(8872,[57833]),(8923,[64645]),(8929,[81704]),(8948,[33719]),(8971,[8281]),(8977,[21998]),(9062,[52449]),(9064,[24037]),(9083,[38799,73764]),(9091,[77249]),(9094,[81737]),(9118,[31625]),(9119,[58929]),(9169,[10834]),(9223,[24934]),(9256,[54839]),(9257,[82044]),(9286,[50869]),(9319,[19139]),(9337,[40823]),(9341,[56049]),(9347,[25778]),(9383,[3539]),(9398,[13515]),(9407,[51969]),(9439,[35924]),(9467,[51258]),(9472,[30983]),(9493,[69604,84085]),(9503,[44079]),(9509,[78882]),(9559,[3527]),(9643,[10889]),(9673,[51224]),(9689,[29592]),(9694,[69847]),(9697,[5194]),(9701,[62609]),(9731,[38919]),(9733,[8390]),(9734,[15587]),(9787,[76688]),(9809,[42234]),(9859,[44342]),(9883,[21439]),(9887,[46758]),(9911,[50366]),(9913,[12479]),(9917,[77973]),(9941,[32994,36804]),(9953,[78009]),(9964,[46669]),(9967,[2113]),(9983,[82395]),(9988,[77405]),(10049,[31437]),(10067,[58134]),(10069,[61619]),(10072,[77549]),(10097,[34773]),(10117,[61453]),(10123,[40360]),(10132,[17983]),(10138,[39235]),(10151,[48254,79119]),(10163,[74129]),(10211,[81096]),(10216,[76769]),(10219,[24239,55084]),(10243,[54349]),(10246,[75919]),(10247,[22739]),(10261,[72574]),(10271,[63851]),(10292,[22043]),(10316,[8571]),(10348,[84245]),(10424,[14969]),(10441,[45016]),(10463,[22884]),(10504,[83369]),(10519,[14627]),(10553,[50859]),(10594,[257])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check2 : PLift (rawAudit cell2 (finitePrimes.map (computed cell2)) hints2 0 10595=true) := ⟨by decide +kernel⟩

theorem exclude2 : Excludes 1921 2905375223 := by
  apply excludes_of_grid cell2 2905375223 (by unfold Grid.Valid cell2; decide +kernel)
  intro i v hi hv
  change v ≤ 10594 at hv
  exact computed_sound (g:=cell2) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check2.down
end Gaussian191889

namespace Gaussian191889
private def cell3 : Grid := ⟨1921,32372,-58805,93409,49303,26687,17050⟩
private def hints3 : Hints := [(52,[34758]),(55,[28428]),(70,[34798]),(121,[40185]),(146,[10410]),(203,[8406,24316]),(211,[35010]),(235,[47050]),(238,[48766]),(289,[38629]),(290,[40666]),(298,[15106]),(305,[24504]),(325,[16834]),(350,[12460]),(383,[38326]),(415,[43029]),(425,[35325,40204,41896]),(479,[41719]),(520,[17538]),(526,[22830]),(539,[34509]),(577,[48873]),(580,[37936]),(635,[28246]),(638,[19276,28096]),(701,[2055]),(725,[40359]),(755,[45229]),(770,[28398]),(812,[49378]),(830,[13734]),(835,[8293]),(875,[41851]),(895,[37866]),(905,[50001]),(917,[46678]),(928,[46336]),(965,[32301]),(970,[18840]),(977,[35788]),(983,[12301]),(995,[16929]),(1000,[10698]),(1015,[33118,46779]),(1067,[8143]),(1087,[838]),(1103,[43411]),(1123,[4021]),(1130,[40914]),(1135,[11665]),(1160,[45870]),(1220,[44854]),(1246,[32190]),(1256,[2530]),(1315,[178]),(1342,[30078]),(1355,[20493]),(1363,[35881]),(1375,[3748]),(1391,[8875]),(1441,[23935]),(1508,[44446]),(1525,[15058]),(1570,[32226]),(1589,[12144]),(1606,[28870]),(1690,[21954,33438]),(1708,[47836]),(1715,[13690]),(1727,[39913]),(1745,[6916,44175]),(1753,[47056]),(1754,[48094]),(1766,[47040]),(1810,[45406]),(1820,[13314]),(1831,[30195,48745]),(1855,[31656]),(1861,[21120]),(1885,[1743]),(1987,[36513]),(2039,[25039]),(2062,[12568]),(2095,[33493]),(2105,[50940]),(2135,[47511]),(2171,[9810]),(2200,[21796]),(2225,[26958]),(2243,[44886]),(2266,[18850]),(2275,[49389]),(2321,[38055]),(2354,[26484]),(2371,[41250]),(2374,[9754]),(2380,[828]),(2381,[25590]),(2443,[26626]),(2462,[39558]),(2465,[26905]),(2515,[38125]),(2578,[26416]),(2585,[2350,37609,45358]),(2593,[47361]),(2600,[50934]),(2629,[15249]),(2657,[25498,44128]),(2669,[36529]),(2725,[34569]),(2741,[2565]),(2753,[15846]),(2761,[19470]),(2767,[1993]),(2780,[46450]),(2785,[15765]),(2791,[22240]),(2800,[17010,31684]),(2810,[47826]),(2845,[14304]),(2860,[22830]),(2890,[51024]),(2900,[47530]),(2905,[45231]),(2930,[4624]),(2974,[31684]),(3065,[48751]),(3074,[9154]),(3167,[6478]),(3190,[5076]),(3191,[22590]),(3199,[22159]),(3223,[47361]),(3233,[15241]),(3235,[15916]),(3265,[35535]),(3269,[11244]),(3320,[47404]),(3322,[7738]),(3326,[40660]),(3331,[2040]),(3355,[24274]),(3380,[16990]),(3430,[52164]),(3463,[42286]),(3497,[26488]),(3509,[28339]),(3535,[19084]),(3577,[45553]),(3595,[42283]),(3650,[4020]),(3682,[42688]),(3709,[6504]),(3740,[50398]),(3745,[9625]),(3761,[47575]),(3770,[24304,41730]),(3787,[12753]),(3797,[24268]),(3845,[8536]),(3917,[35833]),(3965,[23670,29535]),(4015,[16068,22509]),(4037,[34138]),(4055,[19110,49173]),(4067,[36868]),(4088,[12406]),(4103,[9321]),(4147,[25528]),(4165,[15870]),(4175,[47938]),(4202,[52638]),(4205,[49834]),(4207,[41298]),(4220,[24754]),(4235,[14286]),(4241,[53110]),(4265,[23149]),(4270,[13708]),(4277,[25503]),(4327,[6163]),(4330,[18186]),(4369,[34969]),(4400,[3696]),(4475,[18196]),(4567,[46038]),(4667,[21048]),(4676,[42940]),(4697,[1533,34423]),(4700,[37078]),(4708,[3336]),(4732,[31768]),(4735,[9229,37299]),(4783,[7306]),(4850,[30396]),(4885,[9459]),(4957,[43333]),(4981,[32260]),(4985,[1320]),(5005,[286,3024,24649]),(5110,[47826]),(5140,[10524]),(5165,[52573]),(5195,[47296]),(5215,[10764]),(5228,[34126]),(5240,[45444]),(5245,[24783]),(5255,[11644]),(5269,[48229]),(5278,[11626]),(5305,[28443]),(5308,[9126]),(5309,[24874]),(5335,[22200]),(5435,[51904]),(5455,[25795]),(5485,[19666]),(5545,[35719]),(5551,[46485]),(5557,[28248]),(5572,[23148,29988]),(5597,[20878]),(5600,[35386]),(5615,[14733]),(5627,[8283]),(5645,[45859]),(5674,[19624]),(5687,[15613]),(5705,[24379]),(5800,[43620,46666]),(5821,[47415]),(5902,[53218]),(5915,[33423,43008]),(5935,[27918]),(5962,[52158]),(5965,[24834]),(5995,[39643]),(6002,[40588]),(6010,[9706]),(6016,[50980]),(6032,[39868]),(6043,[37156]),(6050,[48090]),(6101,[33075]),(6115,[26373]),(6161,[15795]),(6197,[16168]),(6230,[40578]),(6263,[14776]),(6272,[30538]),(6335,[17434]),(6353,[35416]),(6367,[50418]),(6374,[4134]),(6379,[50419]),(6380,[52740]),(6455,[37551]),(6457,[9928]),(6494,[20194]),(6505,[35689]),(6506,[49990]),(6514,[47124]),(6515,[2470,38583]),(6521,[20800]),(6554,[9784]),(6637,[3063]),(6643,[46866]),(6649,[41014]),(6653,[47421]),(6659,[27384]),(6685,[49629]),(6706,[13320]),(6721,[31720]),(6755,[47280]),(6763,[3321]),(6770,[31090]),(6784,[9754,16714]),(6805,[13969]),(6815,[30741,33981]),(6833,[15691]),(6835,[10261]),(6872,[1098]),(6875,[44854]),(6907,[19473]),(6932,[5668]),(6940,[18916]),(6955,[33523]),(6959,[5569]),(6982,[52698]),(7042,[52228]),(7075,[2365]),(7105,[47710]),(7135,[52771]),(7195,[34429]),(7205,[42346]),(7265,[5973]),(7351,[885]),(7358,[40926]),(7367,[43578]),(7376,[27240]),(7403,[32301]),(7451,[37200]),(7481,[33960]),(7483,[24141]),(7531,[5685]),(7592,[40348]),(7598,[52776]),(7633,[26571]),(7645,[34219]),(7651,[17365]),(7655,[31059]),(7673,[52776]),(7685,[11250,44131]),(7687,[26883]),(7690,[29970]),(7720,[19470]),(7730,[460]),(7735,[17910]),(7756,[43680]),(7780,[34834]),(7823,[11781]),(7849,[38449]),(7855,[19183]),(7877,[13573]),(7888,[33666]),(7895,[17895]),(7975,[22354,25980]),(7984,[2464]),(7997,[16243]),(8015,[10366]),(8045,[22960]),(8048,[24396]),(8062,[15378]),(8099,[19599]),(8129,[20734]),(8143,[5736]),(8144,[20194]),(8194,[924]),(8206,[4560]),(8207,[25923]),(8225,[52750]),(8237,[24678]),(8261,[46035]),(8264,[32554]),(8335,[39376]),(8348,[20716]),(8365,[36828]),(8426,[31660]),(8477,[44833]),(8513,[15531]),(8516,[15810]),(8519,[25804]),(8522,[26658]),(8527,[49423]),(8540,[24144]),(8566,[53280]),(8615,[32194]),(8630,[52846]),(8639,[33829]),(8741,[30540]),(8758,[46926]),(8767,[25528]),(8795,[53154]),(8840,[53040]),(8845,[29974]),(8905,[18058]),(8980,[52398]),(9019,[42709]),(9023,[29551]),(9026,[2550]),(9041,[29670]),(9059,[28444]),(9100,[34258]),(9115,[17680,38085]),(9125,[18973]),(9151,[29575]),(9175,[50350]),(9185,[26283]),(9205,[1419]),(9227,[29328]),(9355,[6996]),(9400,[4006]),(9436,[1080]),(9445,[24874]),(9475,[20640,30264]),(9485,[1819]),(9520,[44578]),(9550,[3850]),(9565,[4356]),(9593,[8326]),(9605,[2733]),(9607,[21178]),(9611,[31135]),(9631,[26860]),(9646,[23550]),(9650,[22690]),(9665,[47176]),(9700,[10746]),(9770,[49134]),(9781,[26155]),(9803,[7821]),(9830,[37194]),(9845,[23505,48999]),(9905,[24193]),(9907,[15883]),(9919,[19444]),(9947,[49473]),(9950,[17338]),(9965,[41506]),(10010,[39286]),(10021,[33400]),(10054,[50974]),(10136,[49810]),(10142,[15898]),(10157,[40263]),(10160,[45114]),(10183,[27021]),(10205,[24328]),(10208,[14206]),(10256,[36250]),(10340,[33388]),(10351,[14050]),(10402,[12268]),(10415,[15696]),(10459,[43669]),(10475,[52159]),(10477,[20583]),(10517,[10083]),(10525,[4911]),(10585,[27156]),(10589,[14304]),(10598,[24046]),(10615,[36553]),(10655,[49845]),(10675,[35028]),(10736,[4950]),(10739,[43599]),(10745,[31743]),(10759,[24654]),(10760,[28410]),(10775,[15349]),(10795,[53190]),(10817,[7308]),(10826,[28630]),(10846,[50640]),(10877,[24538]),(10885,[20176]),(10895,[3366]),(10913,[43416]),(10927,[46458]),(10933,[38991]),(10945,[24441]),(10949,[32889]),(10972,[39028]),(10999,[50809]),(11000,[2158]),(11045,[7519]),(11120,[46144]),(11144,[36054]),(11165,[12501,29449]),(11186,[28060,31030]),(11194,[6324]),(11195,[37495]),(11291,[45520]),(11335,[32646]),(11341,[27450]),(11417,[39493]),(11429,[23934]),(11440,[22830]),(11497,[46378]),(11525,[52653]),(11537,[14808]),(11570,[750]),(11600,[16056]),(11627,[2878,6798]),(11641,[12720]),(11662,[16128]),(11671,[45015]),(11731,[42255]),(11765,[37330]),(11773,[2866]),(11774,[36574]),(11830,[34810]),(11843,[30621]),(11854,[8154]),(11860,[16758]),(11885,[16473]),(11948,[10356]),(11969,[13504]),(11980,[25566]),(11986,[45790]),(12031,[22140]),(12035,[1620]),(12151,[32965]),(12163,[511]),(12205,[5821]),(12215,[15675]),(12229,[14419]),(12355,[2571]),(12377,[43188]),(12383,[36591]),(12385,[19234]),(12415,[30601,41853]),(12430,[47008]),(12457,[44908]),(12463,[41866]),(12472,[48028]),(12490,[26376]),(12589,[16249]),(12653,[9321]),(12655,[42961]),(12695,[14329]),(12701,[47925]),(12760,[34938]),(12775,[5140]),(12800,[51538]),(12805,[8505,37593]),(12847,[35173]),(12895,[22468]),(12908,[44176]),(12934,[34534]),(12965,[8649]),(12985,[23406]),(12992,[43248]),(13001,[1440]),(13036,[1960]),(13069,[469,30994,50364]),(13111,[20430]),(13160,[4668,44058]),(13180,[38074]),(13181,[23700]),(13189,[11029]),(13195,[28114,35779]),(13220,[40554]),(13231,[18625]),(13265,[44799]),(13337,[3603]),(13360,[18700]),(13412,[18288]),(13418,[35386]),(13445,[18598,48373]),(13475,[8359]),(13483,[6781]),(13555,[32223]),(13565,[24753]),(13573,[50416]),(13613,[17926]),(13643,[21366]),(13675,[2733]),(13700,[10588]),(13768,[31216]),(13780,[1446]),(13793,[50346]),(13805,[51321]),(13810,[46594]),(13861,[16125]),(13874,[42454]),(13900,[36408]),(13930,[38548]),(13937,[40098]),(13945,[42753]),(14015,[47673]),(14035,[538]),(14039,[15859]),(14077,[16188]),(14089,[16414]),(14128,[23446]),(14213,[14016]),(14281,[14460]),(14296,[1060]),(14297,[16068,24733]),(14333,[3616]),(14335,[18166,30318]),(14380,[36790]),(14399,[17794,23584,30489]),(14411,[21325]),(14425,[23638]),(14450,[52468]),(14461,[35155]),(14471,[42315]),(14560,[30858]),(14587,[20793]),(14600,[13590,27394]),(14641,[5730]),(14645,[780,7753]),(14650,[49744]),(14698,[41266]),(14705,[38125]),(14707,[16008]),(14735,[48990,53253]),(14752,[46378]),(14780,[28324]),(14815,[16453]),(14819,[23919]),(14825,[35458]),(14885,[32755]),(14930,[16704]),(14945,[28434,42666]),(15013,[20481]),(15037,[44383]),(15155,[45523]),(15217,[28093]),(15232,[46768]),(15235,[51291]),(15245,[49708]),(15305,[17229]),(15311,[20445]),(15325,[35299]),(15335,[43203]),(15365,[24766,30219]),(15367,[21003]),(15379,[14329]),(15383,[46116]),(15386,[29850,39100]),(15406,[24790]),(15520,[33660]),(15530,[50110]),(15565,[2173]),(15634,[15144]),(15680,[1344]),(15701,[12825,50565]),(15719,[34384]),(15722,[33468]),(15733,[14206]),(15752,[49668]),(15830,[31506]),(15850,[27466,30250]),(15920,[5736]),(15950,[22414,48024]),(15959,[19239]),(15980,[11328]),(16022,[7638]),(16060,[47766]),(16067,[47673]),(16070,[6376]),(16108,[5856]),(16133,[21421]),(16145,[30981]),(16163,[22131]),(16180,[14394]),(16205,[580]),(16216,[31630]),(16240,[6658,19656]),(16250,[40056]),(16270,[48160]),(16285,[6943]),(16310,[36460]),(16360,[11016]),(16373,[14551]),(16385,[41866]),(16394,[3624]),(16409,[18994]),(16447,[14613]),(16499,[32824]),(16501,[11695]),(16505,[16711,21003]),(16552,[40848]),(16559,[46084]),(16567,[12718]),(16588,[23176]),(16600,[40186]),(16615,[6349]),(16673,[13296]),(16676,[35350]),(16717,[963,19423]),(16723,[38341]),(16762,[17118]),(16775,[26553]),(16793,[261]),(16820,[21856]),(16865,[48471]),(16907,[19353]),(16919,[38539]),(16945,[37626]),(16955,[4218,47338]),(16973,[51381]),(16975,[5604]),(16990,[4996]),(16994,[8634])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check3 : PLift (rawAudit cell3 (finitePrimes.map (computed cell3)) hints3 0 17051=true) := ⟨by decide +kernel⟩

theorem exclude3 : Excludes 1921 3155039144 := by
  apply excludes_of_grid cell3 3155039144 (by unfold Grid.Valid cell3; decide +kernel)
  intro i v hi hv
  change v ≤ 17050 at hv
  exact computed_sound (g:=cell3) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check3.down
end Gaussian191889

namespace Gaussian191889
private def cell4 : Grid := ⟨3649,-33959,24897,-683367,-929750,44012,1605⟩
private def hints4 : Hints := [(21,[84907]),(24,[47307]),(33,[12562]),(42,[55281]),(99,[1855]),(146,[78077]),(227,[81797]),(272,[73451]),(319,[29720]),(329,[73712]),(342,[70027]),(399,[34237]),(406,[87107]),(409,[65732]),(423,[78]),(427,[52682]),(456,[85917]),(479,[2585]),(522,[77991]),(538,[45857]),(544,[53087]),(561,[71559]),(567,[59511]),(574,[71765]),(593,[47072]),(627,[38931,50247]),(638,[16463]),(651,[12849]),(657,[2262]),(671,[1394]),(672,[40347]),(684,[17245]),(698,[75863]),(808,[7943]),(812,[18767]),(873,[31747]),(891,[49399]),(927,[54847]),(957,[47002]),(969,[71097]),(974,[56117]),(986,[9449]),(987,[14821]),(991,[39947]),(1026,[77757]),(1077,[72316]),(1089,[86685]),(1091,[59639]),(1119,[23695]),(1122,[59637]),(1223,[34022]),(1227,[45546]),(1241,[14492]),(1253,[57917]),(1262,[47231]),(1267,[52526]),(1269,[57120]),(1364,[45395]),(1368,[67713]),(1393,[48962]),(1411,[43184]),(1414,[54605]),(1444,[16307]),(1479,[58125]),(1524,[26527]),(1533,[16933,54843]),(1589,[7880]),(1594,[65435]),(1602,[2157])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check4 : PLift (rawAudit cell4 (finitePrimes.map (computed cell4)) hints4 0 1606=true) := ⟨by decide +kernel⟩

theorem exclude4 : Excludes 3649 2287189677 := by
  apply excludes_of_grid cell4 2287189677 (by unfold Grid.Valid cell4; decide +kernel)
  intro i v hi hv
  change v ≤ 1605 at hv
  exact computed_sound (g:=cell4) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check4.down
end Gaussian191889

namespace Gaussian191889
private def cell5 : Grid := ⟨3649,84959,-23509,185225,520636,19258,2959⟩
private def hints5 : Hints := [(13,[1098]),(29,[32763]),(148,[13535]),(173,[17978]),(196,[1593]),(227,[34986]),(271,[15822]),(403,[3035]),(493,[13305]),(557,[35921]),(691,[22397]),(721,[98]),(749,[28664]),(784,[17589]),(839,[25934]),(881,[14933]),(959,[31173]),(1031,[25338]),(1054,[17343]),(1148,[2063]),(1222,[4941]),(1316,[26457]),(1337,[34176]),(1366,[9117]),(1414,[10479]),(1421,[14958]),(1433,[10908]),(1526,[2753]),(1813,[31103]),(2029,[13838]),(2054,[34263]),(2212,[20081]),(2509,[12068]),(2534,[2123]),(2581,[29948]),(2587,[37046]),(2647,[861]),(2683,[36728]),(2813,[383]),(2863,[21363]),(2929,[35388])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check5 : PLift (rawAudit cell5 (finitePrimes.map (computed cell5)) hints5 0 2960=true) := ⟨by decide +kernel⟩

theorem exclude5 : Excludes 3649 2529699013 := by
  apply excludes_of_grid cell5 2529699013 (by unfold Grid.Valid cell5; decide +kernel)
  intro i v hi hv
  change v ≤ 2959 at hv
  exact computed_sound (g:=cell5) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check5.down
end Gaussian191889

namespace Gaussian191889
private def cell6 : Grid := ⟨3649,-60591,142532,278828,145983,11590,5541⟩
private def hints6 : Hints := [(13,[15574]),(76,[17443]),(153,[19929]),(169,[3112]),(267,[7932]),(401,[18301]),(523,[13168]),(542,[5641]),(689,[12049]),(902,[21331]),(991,[2668]),(1037,[16237]),(1093,[22039]),(1167,[11676]),(1254,[5237]),(1311,[4818]),(1342,[10417]),(1427,[5392]),(1433,[18313]),(1482,[16527]),(1622,[6427]),(1791,[2781]),(1908,[21489]),(1938,[8409]),(2067,[18147]),(2097,[14787]),(2151,[14253]),(2179,[8212]),(2218,[5119]),(2292,[81]),(2327,[14401]),(2451,[18518]),(2517,[377]),(2619,[19874]),(2622,[11721]),(2729,[8764]),(2756,[13483]),(2841,[5501]),(2979,[16047]),(3039,[19659]),(3063,[3158]),(3217,[9136]),(3263,[12103]),(3417,[1907]),(3447,[16302]),(3594,[1577]),(3602,[12211]),(3859,[12919]),(3971,[6406]),(3979,[16039]),(4048,[13483]),(4071,[19541]),(4237,[7186]),(4267,[4981]),(4293,[22389]),(4294,[2569]),(4323,[22434]),(4717,[6061]),(4761,[18291]),(4797,[246]),(5028,[15129]),(5141,[17863]),(5163,[11609]),(5171,[7693,17278]),(5213,[2689]),(5217,[5141,13451,14367]),(5262,[21981]),(5279,[13777]),(5331,[66,16866]),(5358,[9069]),(5413,[5449]),(5447,[19831]),(5459,[16072])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check6 : PLift (rawAudit cell6 (finitePrimes.map (computed cell6)) hints6 0 5542=true) := ⟨by decide +kernel⟩

theorem exclude6 : Excludes 3649 3407155927 := by
  apply excludes_of_grid cell6 3407155927 (by unfold Grid.Valid cell6; decide +kernel)
  intro i v hi hv
  change v ≤ 5541 at hv
  exact computed_sound (g:=cell6) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check6.down
end Gaussian191889

namespace Gaussian191889
private def cell7 : Grid := ⟨3649,56971,82020,394033,-285559,18541,3792⟩
private def hints7 : Hints := [(120,[15522]),(195,[1050]),(242,[34850]),(323,[7112]),(354,[30774]),(415,[12495]),(513,[17507]),(596,[7178]),(639,[31629]),(670,[32880]),(745,[4362]),(780,[33492]),(794,[2774]),(807,[5880]),(867,[6870]),(1005,[4230,7772]),(1117,[32580]),(1250,[29492]),(1275,[17454]),(1485,[29498]),(1807,[20580]),(1850,[30164]),(1881,[443]),(1920,[28752]),(2006,[18068]),(2082,[13140]),(2188,[17562]),(2220,[3518]),(2255,[19844]),(2269,[29739]),(2311,[2943]),(2391,[29313]),(2510,[23564]),(2705,[11453]),(2811,[27173]),(2815,[5898]),(2837,[3125]),(2881,[2283]),(3025,[7377]),(3113,[36407]),(3145,[15654]),(3204,[19524]),(3244,[21744]),(3258,[21422]),(3321,[31548]),(3390,[18032]),(3417,[30540]),(3455,[15059]),(3575,[31025]),(3579,[23984]),(3595,[24480]),(3620,[32570]),(3650,[35132]),(3685,[4449]),(3688,[9162]),(3735,[21489]),(3791,[16358])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check7 : PLift (rawAudit cell7 (finitePrimes.map (computed cell7)) hints7 0 3793=true) := ⟨by decide +kernel⟩

theorem exclude7 : Excludes 3649 3649665263 := by
  apply excludes_of_grid cell7 3649665263 (by unfold Grid.Valid cell7; decide +kernel)
  intro i v hi hv
  change v ≤ 3792 at hv
  exact computed_sound (g:=cell7) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check7.down
end Gaussian191889

namespace Gaussian191889
private def cell8 : Grid := ⟨4097,-154585,-13268,37209,448061,9354,3235⟩
private def hints8 : Hints := [(84,[949]),(103,[8873]),(108,[1259]),(134,[10555]),(139,[2789]),(166,[6413]),(173,[7837]),(196,[11765]),(204,[295]),(277,[8195]),(327,[14641]),(476,[4843]),(591,[13810]),(617,[14710]),(744,[4651]),(1036,[9005]),(1071,[5194]),(1147,[4016]),(1176,[11395]),(1181,[3112]),(1303,[5069]),(1464,[10961]),(1471,[13007]),(1519,[8510]),(1601,[6997]),(1627,[16646]),(1643,[18589]),(1671,[15373]),(1697,[17092]),(1751,[1177,10585]),(1791,[2990]),(1803,[12242]),(1829,[6619]),(1831,[17210]),(1839,[6650]),(1883,[15982]),(1964,[16489]),(1992,[1307]),(1994,[9073]),(2016,[3983]),(2077,[11375]),(2102,[5155]),(2121,[18284]),(2192,[2269]),(2199,[14374]),(2292,[14825]),(2331,[9014]),(2349,[3980]),(2361,[8795]),(2388,[17741]),(2389,[11351]),(2391,[6038]),(2493,[1252]),(2511,[4309]),(2597,[18397]),(2611,[10535]),(2619,[3569]),(2661,[13100]),(2663,[12004]),(2682,[7727]),(2683,[1922]),(2699,[13276]),(2712,[9947]),(2724,[13943]),(2817,[14419]),(2839,[11876]),(2843,[1966]),(2943,[4534]),(2987,[16465]),(2997,[7937]),(3018,[7601]),(3048,[16709]),(3087,[6482]),(3106,[1457]),(3132,[17297]),(3143,[12799]),(3177,[10529]),(3216,[16673]),(3227,[10384])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check8 : PLift (rawAudit cell8 (finitePrimes.map (computed cell8)) hints8 0 3236=true) := ⟨by decide +kernel⟩

theorem exclude8 : Excludes 4097 5364543605 := by
  apply excludes_of_grid cell8 5364543605 (by unfold Grid.Valid cell8; decide +kernel)
  intro i v hi hv
  change v ≤ 3235 at hv
  exact computed_sound (g:=cell8) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check8.down
end Gaussian191889

namespace Gaussian191889
private def cell9 : Grid := ⟨4097,-20477,98264,-677379,-107821,15135,2288⟩
private def hints9 : Hints := [(7,[20407]),(12,[482]),(13,[28183]),(16,[13786]),(43,[26440]),(78,[13190]),(213,[4810]),(273,[5621,30173]),(279,[11033]),(320,[596]),(359,[28325]),(369,[15044,21323]),(389,[27938]),(411,[21755]),(447,[8770]),(461,[23351]),(527,[29]),(531,[14197]),(567,[6649]),(571,[29485]),(576,[16742]),(585,[27442]),(591,[21511]),(651,[9740]),(717,[302]),(727,[22792]),(731,[3581]),(733,[6430]),(774,[5990]),(780,[12842]),(819,[11060]),(843,[28315]),(885,[2734]),(903,[19925]),(994,[10624]),(1002,[2332]),(1013,[12923]),(1016,[10340]),(1021,[6490]),(1085,[3812]),(1092,[29144]),(1119,[15253]),(1141,[5281,16936]),(1164,[25964]),(1167,[17732]),(1170,[4132]),(1209,[10100]),(1239,[7720]),(1260,[24338]),(1267,[18547]),(1271,[24635]),(1274,[15008]),(1279,[5065]),(1313,[12965]),(1365,[14018,21754]),(1429,[29485]),(1432,[22510]),(1473,[26713]),(1483,[26263]),(1484,[16760]),(1491,[23425]),(1512,[17804]),(1542,[4280,12790]),(1549,[13798]),(1590,[27896]),(1638,[4270,11150,25286]),(1643,[21596]),(1686,[15716]),(1703,[2696]),(1781,[30125]),(1820,[2294]),(1845,[1849]),(1937,[12965]),(1953,[5320]),(2004,[22300]),(2008,[24130]),(2051,[13016]),(2069,[12734]),(2073,[7451]),(2085,[15218]),(2095,[17956]),(2206,[23962]),(2236,[28000]),(2276,[1472])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check9 : PLift (rawAudit cell9 (finitePrimes.map (computed cell9)) hints9 0 2289=true) := ⟨by decide +kernel⟩

theorem exclude9 : Excludes 4097 5641471184 := by
  apply excludes_of_grid cell9 5641471184 (by unfold Grid.Valid cell9; decide +kernel)
  intro i v hi hv
  change v ≤ 2288 at hv
  exact computed_sound (g:=cell9) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check9.down
end Gaussian191889

namespace Gaussian191889
private def cell10 : Grid := ⟨4097,238471,68640,126306,-252023,7292,5920⟩
private def hints10 : Hints := [(58,[7845]),(119,[36]),(154,[4777]),(254,[14539]),(287,[14374]),(407,[6381]),(563,[13102]),(607,[663]),(629,[11157]),(659,[1615]),(671,[424]),(934,[11485]),(1061,[79]),(1082,[8653]),(1087,[976]),(1133,[12577]),(1232,[13359]),(1309,[2247]),(1331,[5073]),(1343,[3352]),(1433,[2565]),(1511,[2707]),(1526,[3325]),(1567,[11169]),(1571,[954]),(1609,[12487]),(1682,[4921]),(1708,[11707]),(1711,[4902]),(1727,[7143]),(1799,[8037]),(1852,[6519]),(1889,[14139]),(2021,[1855]),(2023,[10462]),(2027,[7471]),(2107,[8994]),(2143,[5668]),(2239,[8446]),(2243,[30]),(2252,[9499]),(2257,[12048]),(2291,[7782]),(2401,[8695]),(2447,[7401]),(2453,[3991]),(2563,[8208]),(2597,[4701]),(2702,[12811]),(2779,[5376]),(2929,[9165]),(2968,[1521]),(2989,[6981]),(3076,[10005]),(3181,[4629]),(3194,[13401]),(3394,[8481]),(3403,[11430]),(3448,[4957]),(3508,[4863]),(3541,[1600]),(3773,[6196]),(3784,[7317]),(3826,[2077]),(3829,[14476]),(3878,[931]),(3883,[4095]),(3997,[12294]),(4049,[2619]),(4286,[13807]),(4376,[4395]),(4411,[8203]),(4466,[8725]),(4477,[3474]),(4564,[12541]),(4597,[621]),(4697,[2988]),(4726,[7635]),(4756,[2445]),(4793,[9478]),(4819,[624]),(4822,[8049]),(4871,[2379]),(4949,[5317]),(5023,[7576]),(5033,[2988]),(5113,[7992]),(5131,[14560]),(5188,[7867]),(5191,[11958]),(5243,[9631]),(5258,[3267]),(5279,[4507]),(5329,[10129]),(5399,[2574]),(5542,[12829]),(5687,[4104]),(5779,[5475]),(5803,[361])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check10 : PLift (rawAudit cell10 (finitePrimes.map (computed cell10)) hints10 0 5921=true) := ⟨by decide +kernel⟩

theorem exclude10 : Excludes 4097 10893564400 := by
  apply excludes_of_grid cell10 10893564400 (by unfold Grid.Valid cell10; decide +kernel)
  intro i v hi hv
  change v ≤ 5920 at hv
  exact computed_sound (g:=cell10) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check10.down
end Gaussian191889

namespace Gaussian191889
private def cell11 : Grid := ⟨4097,98057,158336,-291290,230969,10067,4942⟩
private def hints11 : Hints := [(24,[2484]),(58,[16754]),(190,[11030]),(243,[14298]),(270,[1936]),(281,[13790]),(297,[10161]),(321,[14506]),(335,[16184]),(379,[7679]),(384,[11454]),(393,[8496]),(446,[6590]),(475,[4361]),(498,[18238]),(513,[7864]),(522,[18268]),(526,[5444]),(606,[4350]),(657,[4888]),(660,[814]),(703,[2786]),(744,[5578]),(831,[17920]),(921,[8991]),(969,[364]),(971,[18206]),(1009,[19103]),(1032,[1120]),(1059,[16665]),(1140,[16144]),(1151,[3911]),(1153,[6353]),(1161,[18459]),(1163,[7199,14954]),(1168,[5168]),(1245,[17341]),(1413,[4249]),(1467,[18433]),(1481,[15236]),(1485,[1171]),(1499,[8918]),(1511,[17999]),(1543,[10163]),(1591,[12266]),(1614,[10260]),(1665,[16800]),(1745,[10064]),(1760,[12578]),(1779,[723]),(1825,[15620]),(1836,[19476]),(1850,[15860]),(1915,[6059]),(1945,[16520]),(1992,[10440]),(2003,[10274]),(2175,[8763]),(2199,[10344]),(2206,[11606]),(2211,[4921]),(2285,[17519,20003]),(2315,[11333]),(2337,[298]),(2343,[2758]),(2349,[8578]),(2356,[17330]),(2365,[9596]),(2367,[385]),(2432,[56]),(2460,[4500]),(2475,[17266]),(2479,[3155]),(2489,[7289]),(2736,[17586]),(2749,[2258,17534]),(2761,[5906]),(2775,[8434]),(2790,[978,12150]),(2802,[3846]),(2826,[14146]),(2895,[12031]),(2976,[17556]),(2997,[14163]),(3006,[16134]),(3085,[18200]),(3100,[1616]),(3112,[446]),(3116,[14696]),(3135,[11139]),(3195,[5446]),(3219,[8889]),(3223,[15524]),(3281,[19205]),(3366,[17446]),(3485,[5399,6881]),(3534,[9030]),(3596,[6380]),(3663,[14569]),(3805,[6680]),(3827,[16250]),(3834,[12408]),(3837,[9921]),(3912,[18778]),(3959,[15689]),(4023,[1504]),(4080,[20034]),(4125,[15045]),(4155,[14635]),(4171,[3140]),(4182,[10840]),(4379,[6590,19988]),(4380,[10114]),(4401,[6051]),(4560,[18186]),(4565,[11984,17045]),(4595,[10469]),(4647,[20050]),(4651,[13220]),(4756,[8750]),(4757,[5486]),(4811,[5399]),(4845,[8199]),(4864,[19424]),(4881,[12906])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check11 : PLift (rawAudit cell11 (finitePrimes.map (computed cell11)) hints11 0 4943=true) := ⟨by decide +kernel⟩

theorem exclude11 : Excludes 4097 11170491979 := by
  apply excludes_of_grid cell11 11170491979 (by unfold Grid.Valid cell11; decide +kernel)
  intro i v hi hv
  change v ≤ 4942 at hv
  exact computed_sound (g:=cell11) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check11.down
end Gaussian191889

namespace Gaussian191889
private def cell12 : Grid := ⟨5617,-171899,108946,-434354,-755671,8901,2100⟩
private def hints12 : Hints := [(113,[577]),(149,[7453]),(398,[17692]),(503,[13837]),(514,[2428]),(535,[9605]),(562,[15710]),(607,[6611]),(613,[5656]),(671,[11639]),(704,[1024]),(719,[1538]),(755,[10354]),(838,[17026]),(839,[14843]),(913,[1345]),(967,[9341]),(997,[13342]),(1031,[6718]),(1039,[6013]),(1051,[4331,13069]),(1094,[16558]),(1124,[4468]),(1154,[16966]),(1199,[9763]),(1205,[13592]),(1321,[14654]),(1328,[6446]),(1340,[5090]),(1385,[12530]),(1427,[17192]),(1459,[6236]),(1471,[4336]),(1511,[10631]),(1553,[6811]),(1571,[7246]),(1573,[2287]),(1580,[8392]),(1583,[9740]),(1597,[4165]),(1639,[3193]),(1709,[15043]),(1727,[12287]),(1742,[8380]),(1747,[4325]),(1751,[16856]),(1790,[8794]),(1795,[15605]),(1808,[4402]),(1823,[17242]),(1847,[2600]),(1877,[14302]),(1916,[10586]),(1945,[17017]),(2029,[14336])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check12 : PLift (rawAudit cell12 (finitePrimes.map (computed cell12)) hints12 0 2101=true) := ⟨by decide +kernel⟩

theorem exclude12 : Excludes 5617 12569352162 := by
  apply excludes_of_grid cell12 12569352162 (by unfold Grid.Valid cell12; decide +kernel)
  intro i v hi hv
  change v ≤ 2100 at hv
  exact computed_sound (g:=cell12) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check12.down
end Gaussian191889

namespace Gaussian191889
private def cell13 : Grid := ⟨5617,312227,240051,-242227,381368,4664,4131⟩
private def hints13 : Hints := [(401,[1827,2982]),(603,[784]),(675,[4437]),(816,[7803]),(914,[3249]),(1059,[3169]),(1174,[55]),(1245,[6096]),(1447,[307]),(1581,[3552]),(1671,[4869]),(1775,[2706]),(1791,[8049]),(1800,[5041]),(1836,[5419]),(1905,[1881]),(1917,[1462]),(1923,[2974]),(2077,[4855]),(2081,[3732]),(2085,[2442]),(2140,[463]),(2155,[9211]),(2221,[9304]),(2335,[2371]),(2635,[2377]),(2694,[2761]),(2708,[8529]),(2721,[2248]),(2778,[361]),(2837,[1452]),(2892,[2127]),(2927,[8889]),(3060,[4591]),(3156,[9007]),(3165,[1926]),(3203,[3084]),(3357,[4204]),(3426,[2727]),(3453,[801]),(3581,[8832]),(3687,[1410]),(3923,[3366]),(4131,[7812])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check13 : PLift (rawAudit cell13 (finitePrimes.map (computed cell13)) hints13 0 4132=true) := ⟨by decide +kernel⟩

theorem exclude13 : Excludes 5617 15373540889 := by
  apply excludes_of_grid cell13 15373540889 (by unfold Grid.Valid cell13; decide +kernel)
  intro i v hi hv
  change v ≤ 4131 at hv
  exact computed_sound (g:=cell13) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check13.down
end Gaussian191889

namespace Gaussian191889
private def cell14 : Grid := ⟨5617,-253877,348362,227280,386189,4588,4504⟩
private def hints14 : Hints := [(305,[326]),(356,[7415]),(415,[6699]),(433,[6780]),(461,[3182]),(605,[5305]),(743,[1321]),(899,[4136]),(1037,[7961]),(1129,[6604]),(1153,[4254]),(1396,[639]),(1514,[4949]),(1595,[316]),(1651,[1605]),(1724,[3421]),(2057,[8605]),(2159,[2257]),(2381,[310]),(2486,[6449]),(2515,[3549]),(2567,[8347]),(2573,[8194]),(2750,[6757]),(2788,[801,2521]),(2806,[6777]),(2929,[5106]),(3037,[3756]),(3125,[1105]),(3245,[4277]),(3565,[9019]),(3652,[2581]),(3803,[7294]),(3809,[1447]),(4087,[6780]),(4331,[5797]),(4369,[3379])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check14 : PLift (rawAudit cell14 (finitePrimes.map (computed cell14)) hints14 0 4505=true) := ⟨by decide +kernel⟩

theorem exclude14 : Excludes 5617 21551088191 := by
  apply excludes_of_grid cell14 21551088191 (by unfold Grid.Valid cell14; decide +kernel)
  intro i v hi hv
  change v ≤ 4504 at hv
  exact computed_sound (g:=cell14) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check14.down
end Gaussian191889

namespace Gaussian191889
private def cell15 : Grid := ⟨5617,270585,-57404,235247,605045,6285,2453⟩
private def hints15 : Hints := [(29,[2783]),(69,[4838]),(87,[10586]),(163,[11782]),(171,[4963]),(258,[6958]),(411,[3592]),(458,[7658]),(471,[11827]),(501,[10264,11177]),(522,[7264]),(579,[7682]),(607,[6556]),(639,[8171]),(731,[3491]),(768,[9508]),(789,[9391]),(949,[1438]),(1053,[12418]),(1073,[9929]),(1097,[1031]),(1161,[761]),(1236,[668]),(1257,[7726]),(1387,[9052]),(1501,[9982]),(1524,[5078]),(1723,[6007]),(1768,[6886]),(1863,[4298]),(1977,[11312]),(2159,[4928]),(2311,[9286])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check15 : PLift (rawAudit cell15 (finitePrimes.map (computed cell15)) hints15 0 2454=true) := ⟨by decide +kernel⟩

theorem exclude15 : Excludes 5617 24355276918 := by
  apply excludes_of_grid cell15 24355276918 (by unfold Grid.Valid cell15; decide +kernel)
  intro i v hi hv
  change v ≤ 2453 at hv
  exact computed_sound (g:=cell15) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check15.down
end Gaussian191889

namespace Gaussian191889
private def cell16 : Grid := ⟨5729,-197601,387484,315746,332425,4569,4124⟩
private def hints16 : Hints := [(103,[742]),(382,[6406]),(1001,[7854]),(1106,[6534]),(1117,[2094]),(1124,[6368]),(2339,[2258]),(2417,[8991]),(2629,[1123]),(2657,[1331]),(3017,[7134]),(3349,[7149]),(3581,[6620])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check16 : PLift (rawAudit cell16 (finitePrimes.map (computed cell16)) hints16 0 4125=true) := ⟨by decide +kernel⟩

theorem exclude16 : Excludes 5729 6355570198 := by
  apply excludes_of_grid cell16 6355570198 (by unfold Grid.Valid cell16; decide +kernel)
  intro i v hi hv
  change v ≤ 4124 at hv
  exact computed_sound (g:=cell16) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check16.down
end Gaussian191889

namespace Gaussian191889
private def cell17 : Grid := ⟨5729,-218785,-242923,-361448,458121,5777,3255⟩
private def hints17 : Hints := [(636,[4924]),(1035,[5946]),(1380,[2080]),(1390,[10090]),(1455,[8538]),(1467,[9231]),(2385,[9886]),(2999,[5970]),(3013,[748]),(3065,[9159]),(3177,[7521])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check17 : PLift (rawAudit cell17 (finitePrimes.map (computed cell17)) hints17 0 3256=true) := ⟨by decide +kernel⟩

theorem exclude17 : Excludes 5729 22130029165 := by
  apply excludes_of_grid cell17 22130029165 (by unfold Grid.Valid cell17; decide +kernel)
  intro i v hi hv
  change v ≤ 3255 at hv
  exact computed_sound (g:=cell17) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check17.down
end Gaussian191889

namespace Gaussian191889
private def cell18 : Grid := ⟨5729,-270858,163325,219337,561958,5508,3061⟩
private def hints18 : Hints := [(25,[10019]),(445,[236]),(452,[2001]),(802,[7761]),(955,[8894]),(1013,[9430]),(1361,[7377]),(1457,[846]),(2174,[4569]),(2210,[657]),(2245,[7092]),(2810,[2107])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check18 : PLift (rawAudit cell18 (finitePrimes.map (computed cell18)) hints18 0 3062=true) := ⟨by decide +kernel⟩

theorem exclude18 : Excludes 5729 55344694038 := by
  apply excludes_of_grid cell18 55344694038 (by unfold Grid.Valid cell18; decide +kernel)
  intro i v hi hv
  change v ≤ 3061 at hv
  exact computed_sound (g:=cell18) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check18.down
end Gaussian191889

namespace Gaussian191889
private def cell19 : Grid := ⟨5729,285143,-57405,-108383,-637618,5259,2414⟩
private def hints19 : Hints := [(139,[438]),(241,[5355]),(310,[9558]),(451,[8030]),(652,[9126]),(655,[5352]),(1025,[1383]),(1075,[10055]),(1265,[3270]),(1705,[4655]),(1892,[3636]),(1945,[5261])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check19 : PLift (rawAudit cell19 (finitePrimes.map (computed cell19)) hints19 0 2415=true) := ⟨by decide +kernel⟩

theorem exclude19 : Excludes 5729 71119153005 := by
  apply excludes_of_grid cell19 71119153005 (by unfold Grid.Valid cell19; decide +kernel)
  intro i v hi hv
  change v ≤ 2414 at hv
  exact computed_sound (g:=cell19) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check19.down
end Gaussian191889

namespace Gaussian191889
private def cell20 : Grid := ⟨6817,104924,-534327,-598311,27616,2619,2674⟩
private def hints20 : Hints := [(999,[3824]),(1470,[2692]),(1626,[4616]),(1686,[2546]),(1755,[1112])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check20 : PLift (rawAudit cell20 (finitePrimes.map (computed cell20)) hints20 0 2675=true) := ⟨by decide +kernel⟩

theorem exclude20 : Excludes 6817 6320780447 := by
  apply excludes_of_grid cell20 6320780447 (by unfold Grid.Valid cell20; decide +kernel)
  intro i v hi hv
  change v ≤ 2674 at hv
  exact computed_sound (g:=cell20) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check20.down
end Gaussian191889

namespace Gaussian191889
private def cell21 : Grid := ⟨6817,-241355,-229979,-747947,599880,5640,1972⟩
private def hints21 : Hints := [(41,[303]),(196,[5361]),(511,[2559]),(586,[4821]),(619,[2702]),(664,[8583]),(779,[9771]),(781,[9404]),(859,[4527]),(964,[7097]),(1048,[5969]),(1531,[587]),(1532,[2143]),(1613,[3976]),(1834,[8351])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check21 : PLift (rawAudit cell21 (finitePrimes.map (computed cell21)) hints21 0 1973=true) := ⟨by decide +kernel⟩

theorem exclude21 : Excludes 6817 55544944426 := by
  apply excludes_of_grid cell21 55544944426 (by unfold Grid.Valid cell21; decide +kernel)
  intro i v hi hv
  change v ≤ 1972 at hv
  exact computed_sound (g:=cell21) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check21.down
end Gaussian191889

namespace Gaussian191889
private def cell22 : Grid := ⟨6817,42716,55209,-3604749,2757317,26622,409⟩
private def hints22 : Hints := [(24,[32999]),(135,[45461]),(172,[5703]),(201,[40433]),(256,[45207]),(279,[16877]),(303,[7862]),(381,[30592]),(390,[45781])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check22 : PLift (rawAudit cell22 (finitePrimes.map (computed cell22)) hints22 0 410=true) := ⟨by decide +kernel⟩

theorem exclude22 : Excludes 6817 74320194388 := by
  apply excludes_of_grid cell22 74320194388 (by unfold Grid.Valid cell22; decide +kernel)
  intro i v hi hv
  change v ≤ 409 at hv
  exact computed_sound (g:=cell22) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check22.down
end Gaussian191889

namespace Gaussian191889
private def cell23 : Grid := ⟨6817,-107447,-466220,615011,-279819,3744,2400⟩
private def hints23 : Hints := [(149,[5700]),(263,[1755]),(497,[3188]),(973,[1246]),(1229,[1077]),(1811,[4794]),(2092,[741])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check23 : PLift (rawAudit cell23 (finitePrimes.map (computed cell23)) hints23 0 2401=true) := ⟨by decide +kernel⟩

theorem exclude23 : Excludes 6817 136185919261 := by
  apply excludes_of_grid cell23 136185919261 (by unfold Grid.Valid cell23; decide +kernel)
  intro i v hi hv
  change v ≤ 2400 at hv
  exact computed_sound (g:=cell23) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check23.down
end Gaussian191889

namespace Gaussian191889
private def cell24 : Grid := ⟨7633,178325,224389,-1227833,948868,6488,1200⟩
private def hints24 : Hints := [(16,[379]),(446,[2889]),(463,[8536]),(464,[8329]),(467,[733]),(634,[5479]),(643,[10428]),(1046,[10819]),(1066,[5593]),(1192,[5053])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check24 : PLift (rawAudit cell24 (finitePrimes.map (computed cell24)) hints24 0 1201=true) := ⟨by decide +kernel⟩

theorem exclude24 : Excludes 7633 56690592157 := by
  apply excludes_of_grid cell24 56690592157 (by unfold Grid.Valid cell24; decide +kernel)
  intro i v hi hv
  change v ≤ 1200 at hv
  exact computed_sound (g:=cell24) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check24.down
end Gaussian191889

namespace Gaussian191889
private def cell25 : Grid := ⟨7633,-479722,-341209,-331919,690953,3049,2447⟩
private def hints25 : Hints := [(34,[314]),(289,[1134]),(449,[4265]),(757,[5112]),(811,[3125]),(1201,[3090]),(1285,[2945]),(1444,[3884]),(1997,[4136]),(2351,[2288]),(2386,[20])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check25 : PLift (rawAudit cell25 (finitePrimes.map (computed cell25)) hints25 0 2448=true) := ⟨by decide +kernel⟩

theorem exclude25 : Excludes 7633 81492756783 := by
  apply excludes_of_grid cell25 81492756783 (by unfold Grid.Valid cell25; decide +kernel)
  intro i v hi hv
  change v ≤ 2447 at hv
  exact computed_sound (g:=cell25) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check25.down
end Gaussian191889

namespace Gaussian191889
private def cell26 : Grid := ⟨7633,-61651,-79250,3513840,-2696587,18512,420⟩
private def hints26 : Hints := [(2,[18505]),(34,[18393]),(73,[33398]),(94,[26009]),(113,[19618]),(161,[1835]),(166,[17931]),(178,[17889]),(194,[17833]),(202,[17805]),(206,[17791]),(214,[17763]),(218,[17749]),(224,[34963]),(226,[17721]),(254,[17623]),(257,[30619]),(262,[17595]),(263,[18568]),(274,[17553]),(278,[17539]),(298,[17469]),(302,[17455]),(304,[23259]),(314,[17413]),(322,[23729]),(326,[17371]),(334,[17343]),(346,[17301]),(358,[17259]),(362,[17245]),(373,[8880]),(382,[17175]),(386,[17161,29425]),(392,[30989]),(394,[17133]),(398,[17119])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check26 : PLift (rawAudit cell26 (finitePrimes.map (computed cell26)) hints26 0 421=true) := ⟨by decide +kernel⟩

theorem exclude26 : Excludes 7633 119117381007 := by
  apply excludes_of_grid cell26 119117381007 (by unfold Grid.Valid cell26; decide +kernel)
  intro i v hi hv
  change v ≤ 420 at hv
  exact computed_sound (g:=cell26) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check26.down
end Gaussian191889

namespace Gaussian191889
private def cell27 : Grid := ⟨7633,-53502,-272861,-1551677,398620,5813,972⟩
private def hints27 : Hints := [(39,[8440]),(375,[3724]),(513,[7569]),(576,[8446]),(600,[8292]),(780,[6870]),(928,[694])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check27 : PLift (rawAudit cell27 (finitePrimes.map (computed cell27)) hints27 0 973=true) := ⟨by decide +kernel⟩

theorem exclude27 : Excludes 7633 143919545633 := by
  apply excludes_of_grid cell27 143919545633 (by unfold Grid.Valid cell27; decide +kernel)
  intro i v hi hv
  change v ≤ 972 at hv
  exact computed_sound (g:=cell27) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check27.down
end Gaussian191889

namespace Gaussian191889
private def cell28 : Grid := ⟨9553,553220,-615349,-867873,-610535,2248,1776⟩
private def hints28 : Hints := [(149,[2542]),(218,[57]),(317,[106]),(1088,[3735]),(1553,[1909]),(1649,[2985])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check28 : PLift (rawAudit cell28 (finitePrimes.map (computed cell28)) hints28 0 1777=true) := ⟨by decide +kernel⟩

theorem exclude28 : Excludes 9553 39298228894 := by
  apply excludes_of_grid cell28 39298228894 (by unfold Grid.Valid cell28; decide +kernel)
  intro i v hi hv
  change v ≤ 1776 at hv
  exact computed_sound (g:=cell28) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check28.down
end Gaussian191889

namespace Gaussian191889
private def cell29 : Grid := ⟨9553,196301,345568,2003723,-913813,4436,823⟩
private def hints29 : Hints := [(74,[7473]),(172,[5811]),(197,[6774]),(229,[3523]),(368,[753]),(565,[5845]),(772,[7629])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check29 : PLift (rawAudit cell29 (finitePrimes.map (computed cell29)) hints29 0 824=true) := ⟨by decide +kernel⟩

theorem exclude29 : Excludes 9553 46750328816 := by
  apply excludes_of_grid cell29 46750328816 (by unfold Grid.Valid cell29; decide +kernel)
  intro i v hi hv
  change v ≤ 823 at hv
  exact computed_sound (g:=cell29) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check29.down
end Gaussian191889

namespace Gaussian191889
private def cell30 : Grid := ⟨9553,526199,55078,311031,-1624241,2942,883⟩
private def hints30 : Hints := [(299,[2954]),(377,[3260]),(610,[1579]),(611,[4467]),(725,[1151]),(793,[2731])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check30 : PLift (rawAudit cell30 (finitePrimes.map (computed cell30)) hints30 0 884=true) := ⟨by decide +kernel⟩

theorem exclude30 : Excludes 9553 140889936242 := by
  apply excludes_of_grid cell30 140889936242 (by unfold Grid.Valid cell30; decide +kernel)
  intro i v hi hv
  change v ≤ 883 at hv
  exact computed_sound (g:=cell30) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check30.down
end Gaussian191889

namespace Gaussian191889
private def cell31 : Grid := ⟨9553,-715331,370218,300831,1063049,2073,1650⟩
private def hints31 : Hints := [(28,[3852]),(832,[714]),(1499,[3408]),(1589,[3903])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def check31 : PLift (rawAudit cell31 (finitePrimes.map (computed cell31)) hints31 0 1651=true) := ⟨by decide +kernel⟩

theorem exclude31 : Excludes 9553 226938493952 := by
  apply excludes_of_grid cell31 226938493952 (by unfold Grid.Valid cell31; decide +kernel)
  intro i v hi hv
  change v ≤ 1650 at hv
  exact computed_sound (g:=cell31) (by decide) finitePrimes_pos hi (Nat.zero_le _) (by omega) check31.down
end Gaussian191889

namespace Gaussian191889
def representatives : ℕ → List ℤ
  | 1921 => [2305130071,2554793992,2905375223,3155039144]
  | 3649 => [2287189677,2529699013,3407155927,3649665263]
  | 4097 => [5364543605,5641471184,10893564400,11170491979]
  | 5617 => [12569352162,15373540889,21551088191,24355276918]
  | 5729 => [6355570198,22130029165,55344694038,71119153005]
  | 6817 => [6320780447,55544944426,74320194388,136185919261]
  | 7633 => [56690592157,81492756783,119117381007,143919545633]
  | 9553 => [39298228894,46750328816,140889936242,226938493952]
  | _ => []

def moduli : List ℕ := [1921,3649,4097,5617,5729,6817,7633,9553]

theorem representatives_exclude {b : ℕ} (hb : b∈moduli) {s : ℤ} (hs : s∈representatives b) : Excludes b s := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at hs
  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude0
    · exact exclude1
    · exact exclude2
    · exact exclude3

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude4
    · exact exclude5
    · exact exclude6
    · exact exclude7

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude8
    · exact exclude9
    · exact exclude10
    · exact exclude11

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude12
    · exact exclude13
    · exact exclude14
    · exact exclude15

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude16
    · exact exclude17
    · exact exclude18
    · exact exclude19

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude20
    · exact exclude21
    · exact exclude22
    · exact exclude23

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude24
    · exact exclude25
    · exact exclude26
    · exact exclude27

  · rcases hs with rfl|rfl|rfl|rfl
    · exact exclude28
    · exact exclude29
    · exact exclude30
    · exact exclude31

end Gaussian191889


namespace Gaussian191889

private instance orbit_dec (b : ℕ) (r s : ℤ) : Decidable (Orbit b r s) := by
  unfold Orbit
  infer_instance

theorem roots_in_orbits (b : ℕ) (hb : b∈moduli) :
    ∀ r∈roots b, ∃ s∈representatives b, Orbit b r s := by
  simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Gaussian191889

theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1.H3 := by
  exact Gaussian191889.step_from_orbits Gaussian191889.roots Gaussian191889.representatives
    Gaussian191889.classify Gaussian191889.roots_in_orbits Gaussian191889.representatives_exclude

