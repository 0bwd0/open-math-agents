import OMAReductions.R_oeis_a131617_R1

/-!
# Decimal digit 5 in the first billion powers of 3

The packed BCD arithmetic, soundness proof, and interval composition are taken from
@TerryFYL's digit-nine checker in upstream PR #142552 (commit
2c36011962805f5f36180daf52ca2eb88af2acac), via @woud420's digit-eight
adaptation in PR #164307. The three low bits distinguish decimal digit 5 among digits 0 through 9.
The packed sweep checks digits five and six simultaneously. Its projection lemma gives the required detector.
The lemma `hits_cons` proves this detector, and each certificate recomputes
the actual power residues in the kernel. A hexadecimal precision digit v selects
60 + 12v decimal places for the corresponding lane.
-/

namespace PowerDigits56

def flags (u h b z : ℕ) : ℕ := (((z ^^^ h ^^^ b) >>> 4) &&& u)
def raw (u a b c : ℕ) : ℕ :=
  let h := a + 6*u
  let z := h+b+c
  z-6*(u-flags u h b z)

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega

private theorem xor_carry (H b c : ℕ) (hc : c ≤ 1) :
    ((H+b+c) ^^^ H ^^^ b)%2=c := by
  change ((H+b+c) ^^^ H ^^^ b)%2^1=c
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  norm_num
  have hH : H%2=0 ∨ H%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  have cz : c=0 ∨ c=1 := by omega
  have es : (H+b+c)%2=(H%2+b%2+c)%2 := by omega
  rw [es]
  rcases hH with hH|hH <;> rcases hb with hb|hb <;> rcases cz with rfl|rfl <;>
    simp [hH,hb]

/-- Peeling the low nibble recovers exactly one decimal addition and its carry. -/
theorem raw_cons (u a b x y c : ℕ) (hx : x < 10) (hy : y < 10) (hc : c ≤ 1) :
    raw (16*u+1) (16*a+x) (16*b+y) c =
      16*raw u a b ((x+y+c)/10)+(x+y+c)%10 := by
  let H := a+6*u
  let carry := (x+y+c)/10
  let Z := H+b+carry
  let low := (x+y+c+6)%16
  have cs : carry ≤ 1 := by dsimp [carry]; omega
  have eqc : (x+y+c+6)/16=carry := by dsimp [carry]; omega
  have llo : low<16 := Nat.mod_lt _ (by decide)
  have hH : 16*a+x+6*(16*u+1)=16*H+(x+6) := by dsimp [H];ring
  have hZ : 16*H+(x+6)+(16*b+y)+c=16*Z+low := by
    dsimp [Z,low]; omega
  have shi (w d : ℕ) (hd : d < 16) : (16*w+d) >>> 4=w := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have f : flags (16*u+1) (16*H+(x+6)) (16*b+y) (16*Z+low) =
      16*flags u H b Z + carry := by
    unfold flags
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,shi _ _ llo,
      shi _ _ (by omega),shi _ _ (by omega),split_and]
    rw [xor_carry H b carry cs]
  have fl : flags u H b Z ≤ u := Nat.and_le_right
  have d : (16*u+1)-(16*flags u H b Z+carry) = 16*(u-flags u H b Z)+(1-carry) := by omega
  have big : 6*(u-flags u H b Z) ≤ Z := by dsimp [Z,H]; omega
  have small : low=6*(1-carry)+(x+y+c)%10 := by dsimp [low,carry];omega
  dsimp only [raw]
  rw [hH,hZ,f,d]
  change 16*Z+low-6*(16*(u-flags u H b Z)+(1-carry)) =
    16*(Z-6*(u-flags u H b Z))+(x+y+c)%10
  omega

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

theorem ones_add (d j : ℕ) : ones (d+j) = 16^d * ones j + ones d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [Nat.succ_add,ones,ih,ones,pow_succ]
    ring

theorem raw_chunk (d u A B a b c : ℕ) (ha : a < 10^d) (hb : b < 10^d) (hc : c ≤ 1) :
    raw (16^d*u+ones d) (16^d*A+encode d a) (16^d*B+encode d b) c =
    16^d*raw u A B ((a+b+c)/10^d)+encode d (a+b+c) := by
  induction d generalizing a b c with
  | zero =>
    have za : a=0 := by simpa using ha
    have zb : b=0 := by simpa using hb
    simp [za,zb,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    have hb' : b/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hb)
    let k := (a%10+b%10+c)/10
    have hk : k ≤ 1 := by dsimp [k];omega
    have carry : a/10+b/10+k = (a+b+c)/10 := by dsimp [k];omega
    have unit : (a%10+b%10+c)%10 = (a+b+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,aux,raw_cons _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc]
    change 16*raw (16^d*u+ones d) (16^d*A+encode d (a/10)) (16^d*B+encode d (b/10)) k + _ = _
    rw [ih _ _ _ ha' hb' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

end PowerDigits56

namespace PowerDigits56
def lane (d : ℕ) := 16^(d+1)
def keep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d * keep d n + (16^d-1)
def pack (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => lane d*pack d xs+encode d x
def sizeU (d n : ℕ) := ones ((d+1)*n)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode] <;> omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega

def addPack (d n a b : ℕ) : ℕ := raw (sizeU d n) a b 0 &&& keep d n

theorem add_cons (d n A B a b : ℕ) (ha : a<10^d) (hb : b<10^d) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have cap : 0<10^d := by positivity
  have a1 : a<10^(d+1) := by rw [pow_succ];omega
  have b1 : b<10^(d+1) := by rw [pow_succ];omega
  have small : (a+b+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have rep : sizeU d (n+1) = lane d*sizeU d n+ones (d+1) := by
    unfold sizeU lane; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  have enc := encode_lt (d+1) (a+b)
  have low : 16^d-1<lane d := by dsimp [lane];rw [pow_succ];omega
  simp only [addPack,rep,keep,lane]
  rw [←encode_small d a ha,←encode_small d b hb,
    raw_chunk (d+1) _ A B a b 0 a1 b1 (by decide),small,Nat.add_zero]
  change (lane d*raw (sizeU d n) A B 0 + encode (d+1) (a+b)) &&&
    (lane d*keep d n+(16^d-1)) = lane d*(raw (sizeU d n) A B 0 &&& keep d n) + encode d (a+b)
  rw [sh, and_split _ _ _ _ _ (by simpa only [←sh,lane] using enc) (by rwa [←sh])]
  congr 1
  have bin : 16^d=2^(4*d) := by rw [pow_mul];rfl
  rw [bin,Nat.and_two_pow_sub_one_eq_mod,←bin,encode_low]


theorem add_cons_any (d n A B a b : ℕ) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have pos : 0<10^d := by positivity
  have h := add_cons d n A B (a%(10^d)) (b%(10^d)) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  rw [encode_mod,encode_mod] at h
  rw [←encode_mod d (a%(10^d)+b%(10^d)),←Nat.add_mod,encode_mod] at h
  exact h

theorem add_rows (d : ℕ) (xs ys : List ℕ) (h : xs.length = ys.length) :
    addPack d xs.length (pack d xs) (pack d ys) = pack d (xs.zipWith (·+·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack,addPack,keep]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      simp only [List.length_cons,pack,List.zipWith_cons_cons]
      rw [add_cons_any, ih ys hh]

theorem triple_rows (d : ℕ) (xs : List ℕ) :
    addPack d xs.length (pack d xs) (addPack d xs.length (pack d xs) (pack d xs)) =
      pack d (xs.map (3*·)) := by
  rw [add_rows d xs xs rfl,add_rows d xs _ (by simp)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons,List.map_cons,ih];congr 1 <;> omega
end PowerDigits56

namespace PowerDigits56

def hits (u x : ℕ) := ((x &&& ((x>>>1) ^^^ u)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=5 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=5 then 1 else 0 := by
  let x := 16 * A + b
  let v := 16*u + 1
  have hx : x >>> 4 = A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv : v >>> 4 = u := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v]; omega
  have mid (n : ℕ) : (x >>> n) >>> 4 = A >>> n := by
    rw [←hx, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm]
  have h0 : x % 2 = b % 2 := by dsimp [x]; omega
  have h1 : (x >>> 1) % 2 = b / 2 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have h2 : (x >>> 2) % 2 = b / 4 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv0 : v % 2 = 1 := by dsimp [v]; omega
  have lo : ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) % 2 = if b = 5 then 1 else 0 := by
    change ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) % 2^1 = _
    simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow]
    change ((x%2 &&& (((x>>>1)%2) ^^^ v%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2, hv0]
    interval_cases b <;> decide
  change ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) &&& (16*u+1) = _
  rw [split_and, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib, mid, mid, hx, hv, lo]
  rfl

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=5 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=5
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

def guards (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d*guards d n+16^d
def tagged (d n x : ℕ) := (hits (sizeU d n) x + keep d n) &&& guards d n

theorem tagged_cons (d n A a : ℕ) (ha:a<10^d) :
    tagged d (n+1) (lane d*A+encode d a) =
      lane d*tagged d n A + ((marks d a+(16^d-1)) &&& 16^d) := by
  have rep : sizeU d (n+1) = 16^(d+1)*sizeU d n+ones (d+1) := by
    unfold sizeU; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  simp only [tagged,keep,guards,rep,lane]
  rw [←encode_small d a ha,hits_chunk,mark_small d a ha]
  have e (h m k z : ℕ) : 16^(d+1)*h+m+(16^(d+1)*k+z)=16^(d+1)*(h+k)+(m+z) := by ring
  rw [e]
  change (lane d*(_+_)+(marks d a+(16^d-1))) &&& (lane d*guards d n+16^d) = _
  rw [sh,and_split]
  · rw [←sh];rfl
  · have h := mark_lt d a
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have hp : 0 < 16^d := by positivity
    omega

theorem tagged_sound (d : ℕ) (xs : List ℕ)
    (valid : tagged d xs.length (pack d xs) = guards d xs.length) :
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=5 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := tagged_cons d xs.length (pack d xs) (a%(10^d)) (Nat.mod_lt _ (by positivity))
    rw [encode_mod] at h
    simp only [List.length_cons,pack,h,guards] at valid
    let t := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    have ht : t ≤ 16^d := Nat.and_le_right
    have linePos : 0 < lane d := by dsimp [lane];positivity
    have p : 16^d < lane d := by
      dsimp [lane];rw [pow_succ]
      have hp : 0<16^d := by positivity
      omega
    have tail : tagged d xs.length (pack d xs) = guards d xs.length := by
      have z := congrArg (fun x => x/lane d) valid
      change (lane d*_+t)/lane d=(_+_)/lane d at z
      rw [Nat.mul_add_div linePos,Nat.div_eq_of_lt (lt_of_le_of_lt ht p),
        Nat.mul_add_div linePos,Nat.div_eq_of_lt p] at z
      simpa using z
    rw [tail] at valid
    have tl : t=16^d := Nat.add_left_cancel valid
    have hn : marks d (a%10^d) ≠ 0 := by
      intro hz
      change (marks d (a%10^d)+(16^d-1)) &&& 16^d=16^d at tl
      rw [hz,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
        Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self] at tl
      exact (pow_ne_zero _ (by decide : 2≠0)) tl.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · obtain ⟨j,hj,w⟩ := mark_witness d (x%10^d) hn
      refine ⟨j,hj,?_⟩
      have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
      rw [ds,Nat.mod_mul_right_div_self] at w
      have dv : 10 ∣ 10^(d-j) := by
        exact dvd_pow_self _ (by omega)
      rwa [Nat.mod_mod_of_dvd _ dv] at w
    · exact ih tail _ rest

end PowerDigits56

namespace PowerDigits56

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))

def seeds (groups width modulus jump : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => forceN ((r*jump)%modulus) fun q =>
    (seeds groups width modulus jump n q <<< width) + enc3 groups r

def plusFast (u mask a b : ℕ) : ℕ :=
  forceN (a+6*u) fun h =>
  forceN (h+b) fun z =>
  (z - 6*(u-(((z ^^^ h ^^^ b)>>>4) &&& u))) &&& mask

def sweep (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,x =>
    (((((x &&& ((x>>>1) ^^^ u) &&& (x>>>2)) &&& u) + mask) &&& guard) == guard) &&
      forceN (plusFast u mask x (plusFast u mask x x)) (sweep u mask guard t)

def blockTest (start widthCount stride groups : ℕ) : Bool :=
  let d := 3*groups
  let w := 4*(d+1)
  forceN (10^d) fun modulus =>
  forceN (2^w) fun b =>
  forceN (2^(w*widthCount)-1) fun hi =>
  forceN (hi/(b-1)) fun rep =>
  forceN (hi/15) fun u =>
  forceN (16^d) fun top =>
  forceN (rep*top) fun guard =>
  forceN (rep*(top-1)) fun mask =>
  forceN (modular modulus 32 3 stride) fun jump =>
  forceN (modular modulus 32 3 start) fun r =>
  forceN (seeds groups w modulus jump widthCount r) fun x =>
    sweep u mask guard stride x

end PowerDigits56

namespace PowerDigits56

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]
theorem keep_geom (d n : ℕ) : keep d n=geom (lane d) n*(16^d-1) := by
  induction n with
  | zero => simp [keep,geom]
  | succ n ih => rw [keep,geom,ih];ring
theorem guards_geom (d n : ℕ) : guards d n=geom (lane d) n*(16^d) := by
  induction n with
  | zero => simp [guards,geom]
  | succ n ih => rw [guards,geom,ih];ring

def rows (base stride n : ℕ) : List ℕ :=
  (List.range n).map (fun j => 3^(base+j*stride))

theorem rows_cons (base stride n : ℕ) :
    rows base stride (n+1) = 3^base :: rows (base+stride) stride n := by
  unfold rows
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [zero_mul,add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  change 3^(base+(j+1)*stride)=3^(base+stride+j*stride)
  congr 1;ring

theorem seeds_spec (g base stride n : ℕ) :
    seeds g (4*(3*g+1)) (10^(3*g)) (3^stride%10^(3*g)) n (3^base%10^(3*g)) =
      pack (3*g) (rows base stride n) := by
  induction n generalizing base with
  | zero => simp [seeds,rows,pack]
  | succ n ih =>
    rw [rows_cons,pack,seeds,forceN_eq,enc3_spec,encode_mod,←Nat.mul_mod,←pow_add,ih]
    rw [Nat.shiftLeft_eq]
    have e : 2^(4*(3*g+1))=lane (3*g) := by rw [pow_mul];rfl
    rw [e,Nat.mul_comm]
end PowerDigits56

namespace PowerDigits56

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=5 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,plusFast_eq,triple_rows] at pass
    intro l hl a ha
    cases l with
    | zero =>
      simpa using tagged_sound d xs pass.1 a ha
    | succ l =>
      let ys := xs.map (3*·)
      have hlen : ys.length=xs.length := by simp [ys]
      have go : sweep (sizeU d ys.length) (keep d ys.length) (guards d ys.length) t (pack d ys)=true := by
        rw [hlen]
        exact pass.2
      have mem : 3*a ∈ ys := List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih ys go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

theorem blockTest_sound (start W T groups : ℕ) (hstart : start<2^32) (hT : T<2^32)
    (pass : blockTest start W T groups=true) {k : ℕ} (lo : start≤k) (hi : k<start+W*T) :
    ∃ j < 3*groups, (3^k)/10^j%10=5 := by
  let d := 3*groups
  let w := 4*(d+1)
  have eb : 2^w=lane d := by dsimp [w,lane];rw [pow_mul];rfl
  have el : 1<lane d := by dsimp [lane];exact Nat.one_lt_pow (by omega) (by decide)
  have ebig : 2^(w*W)=lane d^W := by rw [pow_mul,eb]
  have eU : (2^(w*W)-1)/15=sizeU d W := by
    have e : w*W=4*((d+1)*W) := by dsimp [w];ring
    rw [e,pow_mul]
    change (16^((d+1)*W)-1)/(16-1)=ones ((d+1)*W)
    rw [geom_closed _ _ (by decide),ones_geom]
  have rep : (2^(w*W)-1)/(2^w-1)=geom (lane d) W := by
    rw [ebig,eb];exact geom_closed _ _ el
  simp only [blockTest, forceN_eq] at pass
  change sweep ((2^(w*W)-1)/15)
    (((2^(w*W)-1)/(2^w-1))*(16^d-1)) (((2^(w*W)-1)/(2^w-1))*16^d)
    T (seeds groups w (10^d) (modular (10^d) 32 3 T) W (modular (10^d) 32 3 start))=true at pass
  rw [eU,rep,←keep_geom,←guards_geom,modular_spec _ _ _ _ hT,modular_spec _ _ _ _ hstart] at pass
  change sweep (sizeU (3*groups) W) (keep (3*groups) W) (guards (3*groups) W) T
    (seeds groups (4*(3*groups+1)) (10^(3*groups)) (3^T%10^(3*groups)) W (3^start%10^(3*groups)))=true at pass
  rw [seeds_spec] at pass
  have suffix : (rows start T W).length=W := by simp [rows]
  rw [← suffix] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have upper : k-start<W*T := by omega
  have jBound : (k-start)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 upper
  have rBound : (k-start)%T<T := Nat.mod_lt _ tpos
  have mem : 3^(start+(k-start)/T*T) ∈ rows start T W := by
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr jBound,rfl⟩
  have ex := sweep_sound (3*groups) T (rows start T W) (by simpa [rows] using pass) _ rBound _ mem
  have e : (k-start)%T+(start+(k-start)/T*T)=k := by
    have z := Nat.mod_add_div (k-start) T
    rw [Nat.mul_comm T] at z
    omega
  simpa only [←pow_add,e] using ex

end PowerDigits56

namespace PowerDigits56

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=5 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

end PowerDigits56

namespace PowerDigits56

theorem add_piece (d u m A B a b : ℕ) :
   (raw (lane d*u+ones (d+1)) (lane d*A+encode d a) (lane d*B+encode d b) 0 &&&
     (lane d*m+(16^d-1))) = lane d*(raw u A B 0 &&& m)+encode d (a+b) := by
  let M := 10^d
  have mp : 0<M := by dsimp [M];positivity
  have a1 : a%M<10^d := Nat.mod_lt _ mp
  have b1 : b%M<10^d := Nat.mod_lt _ mp
  have big : 0<10^d := by positivity
  have ab0 : (a%M+b%M+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have ea : a%M<10^(d+1) := by rw [pow_succ];omega
  have eb : b%M<10^(d+1) := by rw [pow_succ];omega
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  have ha : encode d a=encode (d+1) (a%M) := by rw [encode_small _ _ a1];exact (encode_mod d a).symm
  have hb : encode d b=encode (d+1) (b%M) := by rw [encode_small _ _ b1];exact (encode_mod d b).symm
  rw [ha,hb]
  simp only [lane]
  change (raw (16^(d+1)*u+ones (d+1)) _ _ 0 &&& _) = _
  rw [raw_chunk (d+1) u A B _ _ 0 ea eb (by decide),ab0,Nat.add_zero]
  change (lane d*raw u A B 0+encode (d+1) (a%M+b%M)) &&& (lane d*m+(16^d-1)) = lane d*(raw u A B 0 &&& m)+encode d (a+b)
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,←encode_mod d (a%M+b%M)]
    change encode d ((a%10^d+b%10^d)%10^d)=_
    rw [←Nat.add_mod,encode_mod]
  · simpa only [←sh,lane] using encode_lt (d+1) (a%M+b%M)
  · calc
      16^d-1 < 16^d := Nat.sub_lt (by positivity) (by decide)
      _ ≤ 2^(4*(d+1)) := by rw [←sh,lane,pow_succ];omega

theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))

theorem vadd (t : Lanes) (j k : ℕ) :
    plusFast (vunits t) (vmask t) (vpack (vscale j t)) (vpack (vscale k t)) =
    vpack (vscale (j+k) t) := by
  simp only [plusFast,forceN_eq]
  change raw (vunits t) (vpack (vscale j t)) (vpack (vscale k t)) 0 &&& vmask t = _
  induction t with
  | nil => simp [vpack,vunits,vmask,vscale]
  | cons h t ih =>
    obtain ⟨d,a⟩:=h
    simp only [vunits,vmask,vscale,List.map_cons,vpack] at *
    rw [add_piece,ih,add_mul]

theorem vscale_one (t : Lanes) : vscale 1 t=t := by simp [vscale]

theorem vtriple (t : Lanes) :
    plusFast (vunits t) (vmask t) (vpack t) (plusFast (vunits t) (vmask t) (vpack t) (vpack t)) =
      vpack (vscale 3 t) := by
  have dbl := vadd t 1 1
  rw [vscale_one] at dbl
  rw [dbl]
  have tr := vadd t 1 2
  rw [vscale_one] at tr
  exact tr

end PowerDigits56

namespace PowerDigits56

def vg (codes : ℕ) := 20+4*(codes%16)
def vd (codes : ℕ) := 3*vg codes

def vword (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d =>
    (vword f n (c/16) <<< (4*(d+1))) + f d

def vseed (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (vseed jump n (c/16) q <<< (4*(vd c+1))) + enc3 (vg c) r

def vtest (start W T codes : ℕ) : Bool :=
  forceN (vword (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (vword (fun d => 16^d-1) W codes) fun mask =>
  forceN (vword (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 T) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (vseed jump W codes r) fun x =>
    sweep u mask guard T x
end PowerDigits56

namespace PowerDigits56

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=5 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]

theorem vsweep_sound (t : ℕ) (xs : Lanes)
    (pass : sweep (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=5 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,vtriple] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 3
      have go : sweep (vunits (vscale 3 xs)) (vmask (vscale 3 xs)) (vguards (vscale 3 xs)) t (vpack (vscale 3 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,3*p.2)∈vscale 3 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih (vscale 3 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def vrows (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::vrows T n (c/16) (a+T)

theorem vword_spec (a T n c : ℕ) :
    vword (fun d => (16^(d+1)-1)/15) n c = vunits (vrows T n c a) ∧
    vword (fun d => 16^d-1) n c = vmask (vrows T n c a) ∧
    vword (fun d => 16^d) n c = vguards (vrows T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [vword,forceN_eq,Nat.shiftLeft_eq,vrows,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,e]
    simp only [Nat.mul_comm,and_self]

theorem vseed_spec (a T n c : ℕ) :
    vseed (3^T%10^240) n c (3^a%10^240) = vpack (vrows T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [vseed,forceN_eq,←Nat.mul_mod,←pow_add,ih,vrows,vpack,enc3_spec,Nat.shiftLeft_eq]
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc : encode (vd c) (3^a%10^240)=encode (vd c) (3^a) := by
      rw [←encode_mod (vd c) (3^a%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    rw [bits,Nat.mul_comm]
    exact congrArg (_+·) enc

theorem vrows_mem (a T n c i : ℕ) (h : i<n) :
    ∃ d, (d,3^(a+i*T)) ∈ vrows T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨vd c,by simp [vrows]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+T) (c/16) i (by omega)
      exact ⟨d,List.mem_cons_of_mem _ (by simpa only [Nat.succ_mul,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm T] using mem)⟩

theorem vtest_sound (a W T c : ℕ) (ha : a<2^32) (ht : T<2^32)
    (pass : vtest a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*T) :
    ∃ j, (3^k)/10^j%10=5 := by
  simp only [vtest,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,vseed_spec] at pass
  have sh := vword_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have bound : (k-a)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  obtain ⟨d,mem⟩:=vrows_mem a T W c _ bound
  obtain ⟨j,_,dig⟩:=vsweep_sound T _ pass ((k-a)%T) (Nat.mod_lt _ tpos) _ mem
  have e : (k-a)%T+(a+(k-a)/T*T)=k := by
    have z:=Nat.mod_add_div (k-a) T
    rw [Nat.mul_comm T] at z
    omega
  exact ⟨j,by simpa only [←pow_add,e] using dig⟩

end PowerDigits56

namespace PowerDigits56

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    (((((x &&& ((x>>>1) ^^^ u) &&& (x>>>2)) &&& u)+mask) &&& guard) == guard) &&
      forceN (forceN (15*x) fun z => (z-6*f9 u x z) &&& mask) (sweep9 u mask guard n)

def sweep56 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    ((((((x &&& ((x>>>1) ^^^ u) &&& (x>>>2)) &&& u)+mask) &&& guard) == guard) && ((((((x ^^^ u) &&& (x>>>1) &&& (x>>>2)) &&& u)+mask) &&& guard) == guard)) &&
      forceN (forceN (15*x) fun z => (z-6*f9 u x z) &&& mask) (sweep56 u mask guard n)

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^240) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 (2*T)) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

def vtest56 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 (2*T)) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep56 u mask guard T x

theorem sweep56_pass (u mask guard n x : ℕ) (h : sweep56 u mask guard n x = true) :
    sweep9 u mask guard n x = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [sweep56, forceN_eq, Bool.and_eq_true] at h
    simp only [sweep9, forceN_eq, Bool.and_eq_true]
    exact ⟨h.1.1, ih _ h.2⟩

theorem vtest56_pass (a W T c : ℕ) (h : vtest56 a W T c = true) :
    vtest9 a W T c = true := by
  simp only [vtest56, forceN_eq] at h
  simp only [vtest9, forceN_eq]
  exact sweep56_pass _ _ _ _ _ h


end PowerDigits56

namespace PowerDigits56

theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt .. 
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

end PowerDigits56

namespace PowerDigits56

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=5 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9,forceN_eq,Bool.and_eq_true,beq_iff_eq] at pass
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^240) n c (3^a%10^240)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^240)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^240))%10^240=3^(a+1)%10^240 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=5 := by
  simp only [vtest9,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=5 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end PowerDigits56

namespace PowerDigits56
private lemma nd (j : ℕ) : ∀ x : ℕ, 5 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 5 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this



def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 5 ∈ Nat.digits 10 (3^k)

theorem covers_five (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest9_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi


/- Each hexadecimal digit selects a decimal precision for one lane. Every witness
is verified by checking the actual power residues at all 8,192 offsets in both parity classes. -/

private def prec0_0 : ℕ := 0x5446443463455344434434334354744444533354344445443454534354435444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0_0 : vtest56 40000 64 8192 prec0_0=true := by decide +kernel
private theorem cert0_0 : Covers 40000 1088576 :=
  covers_five 40000 64 8192 prec0_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass0_0)

private def prec0_1 : ℕ := 0x3465443354543476454548644574355463443445344353555333453363444545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0_1 : vtest56 1088576 64 8192 prec0_1=true := by decide +kernel
private theorem cert0_1 : Covers 1088576 2137152 :=
  covers_five 1088576 64 8192 prec0_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass0_1)

private def prec0_2 : ℕ := 0x3665456635354543553556634356634644456654543554483354464433543535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0_2 : vtest56 2137152 64 8192 prec0_2=true := by decide +kernel
private theorem cert0_2 : Covers 2137152 3185728 :=
  covers_five 2137152 64 8192 prec0_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass0_2)

private def prec0_3 : ℕ := 0x4434357546436556554434543445463743573634353634633453365345545646
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0_3 : vtest56 3185728 64 8192 prec0_3=true := by decide +kernel
private theorem cert0_3 : Covers 3185728 4234304 :=
  covers_five 3185728 64 8192 prec0_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass0_3)

private theorem cert0 : Covers 40000 4234304 := (covers_join cert0_0 (covers_join cert0_1 (covers_join cert0_2 cert0_3)))

private def prec1_0 : ℕ := 0x4436344557334564456545456447454354445438453444444445344443547663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1_0 : vtest56 4234304 64 8192 prec1_0=true := by decide +kernel
private theorem cert1_0 : Covers 4234304 5282880 :=
  covers_five 4234304 64 8192 prec1_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass1_0)

private def prec1_1 : ℕ := 0x7557444443644353443934445354454543343545344455535353433454944463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1_1 : vtest56 5282880 64 8192 prec1_1=true := by decide +kernel
private theorem cert1_1 : Covers 5282880 6331456 :=
  covers_five 5282880 64 8192 prec1_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass1_1)

private def prec1_2 : ℕ := 0x3533634554557543545444544354434365648565533473443645343354446445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1_2 : vtest56 6331456 64 8192 prec1_2=true := by decide +kernel
private theorem cert1_2 : Covers 6331456 7380032 :=
  covers_five 6331456 64 8192 prec1_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass1_2)

private def prec1_3 : ℕ := 0x3533434455357345453335545654364446443455433435345535534443343543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1_3 : vtest56 7380032 64 8192 prec1_3=true := by decide +kernel
private theorem cert1_3 : Covers 7380032 8428608 :=
  covers_five 7380032 64 8192 prec1_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass1_3)

private theorem cert1 : Covers 4234304 8428608 := (covers_join cert1_0 (covers_join cert1_1 (covers_join cert1_2 cert1_3)))

private def prec2_0 : ℕ := 0x4454346544435454534385536545444543543734455655444444644556653455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2_0 : vtest56 8428608 64 8192 prec2_0=true := by decide +kernel
private theorem cert2_0 : Covers 8428608 9477184 :=
  covers_five 8428608 64 8192 prec2_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass2_0)

private def prec2_1 : ℕ := 0x453346454533433535344445454455354345543444644a644534355355435545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2_1 : vtest56 9477184 64 8192 prec2_1=true := by decide +kernel
private theorem cert2_1 : Covers 9477184 10525760 :=
  covers_five 9477184 64 8192 prec2_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass2_1)

private def prec2_2 : ℕ := 0x3454444646674543456355335445645456366555636643334435455434444446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2_2 : vtest56 10525760 64 8192 prec2_2=true := by decide +kernel
private theorem cert2_2 : Covers 10525760 11574336 :=
  covers_five 10525760 64 8192 prec2_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass2_2)

private def prec2_3 : ℕ := 0x4567454444344533443444638444454333435553335534344333634444444535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2_3 : vtest56 11574336 64 8192 prec2_3=true := by decide +kernel
private theorem cert2_3 : Covers 11574336 12622912 :=
  covers_five 11574336 64 8192 prec2_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass2_3)

private theorem cert2 : Covers 8428608 12622912 := (covers_join cert2_0 (covers_join cert2_1 (covers_join cert2_2 cert2_3)))

private def prec3_0 : ℕ := 0x3545454635555544734454544434344536645a44336555444343634445348743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3_0 : vtest56 12622912 64 8192 prec3_0=true := by decide +kernel
private theorem cert3_0 : Covers 12622912 13671488 :=
  covers_five 12622912 64 8192 prec3_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass3_0)

private def prec3_1 : ℕ := 0x3457475444443433336434535344364464644565444543655344435445445443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3_1 : vtest56 13671488 64 8192 prec3_1=true := by decide +kernel
private theorem cert3_1 : Covers 13671488 14720064 :=
  covers_five 13671488 64 8192 prec3_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass3_1)

private def prec3_2 : ℕ := 0x3386344353533476445444435354345375444443545554453463434445444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3_2 : vtest56 14720064 64 8192 prec3_2=true := by decide +kernel
private theorem cert3_2 : Covers 14720064 15768640 :=
  covers_five 14720064 64 8192 prec3_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass3_2)

private def prec3_3 : ℕ := 0x4643475533444644445743454563353544454444454465435343636465677564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3_3 : vtest56 15768640 64 8192 prec3_3=true := by decide +kernel
private theorem cert3_3 : Covers 15768640 16817216 :=
  covers_five 15768640 64 8192 prec3_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass3_3)

private theorem cert3 : Covers 12622912 16817216 := (covers_join cert3_0 (covers_join cert3_1 (covers_join cert3_2 cert3_3)))

private def prec4_0 : ℕ := 0x4563344444435554474354467543464535455433553449354444543366334534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4_0 : vtest56 16817216 64 8192 prec4_0=true := by decide +kernel
private theorem cert4_0 : Covers 16817216 17865792 :=
  covers_five 16817216 64 8192 prec4_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass4_0)

private def prec4_1 : ℕ := 0x3433364553345545444455453455554643355465544567444455553444633573
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4_1 : vtest56 17865792 64 8192 prec4_1=true := by decide +kernel
private theorem cert4_1 : Covers 17865792 18914368 :=
  covers_five 17865792 64 8192 prec4_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass4_1)

private def prec4_2 : ℕ := 0x6555565434344365444444444454535344455444344454334434443633544444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4_2 : vtest56 18914368 64 8192 prec4_2=true := by decide +kernel
private theorem cert4_2 : Covers 18914368 19962944 :=
  covers_five 18914368 64 8192 prec4_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass4_2)

private def prec4_3 : ℕ := 0x4544444564444544343535445334454445334534436455466334453334545453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4_3 : vtest56 19962944 64 8192 prec4_3=true := by decide +kernel
private theorem cert4_3 : Covers 19962944 21011520 :=
  covers_five 19962944 64 8192 prec4_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass4_3)

private theorem cert4 : Covers 16817216 21011520 := (covers_join cert4_0 (covers_join cert4_1 (covers_join cert4_2 cert4_3)))

private def prec5_0 : ℕ := 0x4354847555635454444434643444335445335544445463334346455444534343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5_0 : vtest56 21011520 64 8192 prec5_0=true := by decide +kernel
private theorem cert5_0 : Covers 21011520 22060096 :=
  covers_five 21011520 64 8192 prec5_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass5_0)

private def prec5_1 : ℕ := 0x3464354354645354334374444434443545435346445444444333455444466546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5_1 : vtest56 22060096 64 8192 prec5_1=true := by decide +kernel
private theorem cert5_1 : Covers 22060096 23108672 :=
  covers_five 22060096 64 8192 prec5_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass5_1)

private def prec5_2 : ℕ := 0x4335344556344445434544353383765456535443454634533445658436334353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5_2 : vtest56 23108672 64 8192 prec5_2=true := by decide +kernel
private theorem cert5_2 : Covers 23108672 24157248 :=
  covers_five 23108672 64 8192 prec5_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass5_2)

private def prec5_3 : ℕ := 0x4443434654443434653435384445354444353545334465453443574645453445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5_3 : vtest56 24157248 64 8192 prec5_3=true := by decide +kernel
private theorem cert5_3 : Covers 24157248 25205824 :=
  covers_five 24157248 64 8192 prec5_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass5_3)

private theorem cert5 : Covers 21011520 25205824 := (covers_join cert5_0 (covers_join cert5_1 (covers_join cert5_2 cert5_3)))

private def prec6_0 : ℕ := 0x5353445445544465534334545364454434556653444456334645544443556447
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6_0 : vtest56 25205824 64 8192 prec6_0=true := by decide +kernel
private theorem cert6_0 : Covers 25205824 26254400 :=
  covers_five 25205824 64 8192 prec6_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass6_0)

private def prec6_1 : ℕ := 0x4444434644333443355443554546753654474444357544376434335434444333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6_1 : vtest56 26254400 64 8192 prec6_1=true := by decide +kernel
private theorem cert6_1 : Covers 26254400 27302976 :=
  covers_five 26254400 64 8192 prec6_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass6_1)

private def prec6_2 : ℕ := 0x6546333555544335334445335436454454544764444853343445444633346553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6_2 : vtest56 27302976 64 8192 prec6_2=true := by decide +kernel
private theorem cert6_2 : Covers 27302976 28351552 :=
  covers_five 27302976 64 8192 prec6_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass6_2)

private def prec6_3 : ℕ := 0x3533334434443465634336344464445545547443545634333454673543343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6_3 : vtest56 28351552 64 8192 prec6_3=true := by decide +kernel
private theorem cert6_3 : Covers 28351552 29400128 :=
  covers_five 28351552 64 8192 prec6_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass6_3)

private theorem cert6 : Covers 25205824 29400128 := (covers_join cert6_0 (covers_join cert6_1 (covers_join cert6_2 cert6_3)))

private def prec7_0 : ℕ := 0x4444344444443435465446544643454454443355434434537564344333543764
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7_0 : vtest56 29400128 64 8192 prec7_0=true := by decide +kernel
private theorem cert7_0 : Covers 29400128 30448704 :=
  covers_five 29400128 64 8192 prec7_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass7_0)

private def prec7_1 : ℕ := 0x4463536554465433354437345354544544644484454445434635434534334534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7_1 : vtest56 30448704 64 8192 prec7_1=true := by decide +kernel
private theorem cert7_1 : Covers 30448704 31497280 :=
  covers_five 30448704 64 8192 prec7_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass7_1)

private def prec7_2 : ℕ := 0x4445555354454346543454343436434454335435445443444445444453464343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7_2 : vtest56 31497280 64 8192 prec7_2=true := by decide +kernel
private theorem cert7_2 : Covers 31497280 32545856 :=
  covers_five 31497280 64 8192 prec7_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass7_2)

private def prec7_3 : ℕ := 0x3644556346435444456334356444433643454364344443434544444434335345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7_3 : vtest56 32545856 64 8192 prec7_3=true := by decide +kernel
private theorem cert7_3 : Covers 32545856 33594432 :=
  covers_five 32545856 64 8192 prec7_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass7_3)

private theorem cert7 : Covers 29400128 33594432 := (covers_join cert7_0 (covers_join cert7_1 (covers_join cert7_2 cert7_3)))

private def prec8_0 : ℕ := 0x4448443354544774443543644653643645444545453466344444443353433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8_0 : vtest56 33594432 64 8192 prec8_0=true := by decide +kernel
private theorem cert8_0 : Covers 33594432 34643008 :=
  covers_five 33594432 64 8192 prec8_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass8_0)

private def prec8_1 : ℕ := 0x3333434564543334434443435554466445444543454334446453534444444435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8_1 : vtest56 34643008 64 8192 prec8_1=true := by decide +kernel
private theorem cert8_1 : Covers 34643008 35691584 :=
  covers_five 34643008 64 8192 prec8_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass8_1)

private def prec8_2 : ℕ := 0x3844354455343334443475554435734545474564356334344453444445543444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8_2 : vtest56 35691584 64 8192 prec8_2=true := by decide +kernel
private theorem cert8_2 : Covers 35691584 36740160 :=
  covers_five 35691584 64 8192 prec8_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass8_2)

private def prec8_3 : ℕ := 0x3364545543443456345455644464444454533534364446344343344446335456
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8_3 : vtest56 36740160 64 8192 prec8_3=true := by decide +kernel
private theorem cert8_3 : Covers 36740160 37788736 :=
  covers_five 36740160 64 8192 prec8_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass8_3)

private theorem cert8 : Covers 33594432 37788736 := (covers_join cert8_0 (covers_join cert8_1 (covers_join cert8_2 cert8_3)))

private def prec9_0 : ℕ := 0x5344454356346443443354453346354655546545544433754454443754653443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9_0 : vtest56 37788736 64 8192 prec9_0=true := by decide +kernel
private theorem cert9_0 : Covers 37788736 38837312 :=
  covers_five 37788736 64 8192 prec9_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass9_0)

private def prec9_1 : ℕ := 0x4565354445354536744543435433454343454456454363664445443534443444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9_1 : vtest56 38837312 64 8192 prec9_1=true := by decide +kernel
private theorem cert9_1 : Covers 38837312 39885888 :=
  covers_five 38837312 64 8192 prec9_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass9_1)

private def prec9_2 : ℕ := 0x4553454345534445635433544555435344434644534439644333544345533445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9_2 : vtest56 39885888 64 8192 prec9_2=true := by decide +kernel
private theorem cert9_2 : Covers 39885888 40934464 :=
  covers_five 39885888 64 8192 prec9_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass9_2)

private def prec9_3 : ℕ := 0x6543559344333344436444554574563444453335744743654444453644345444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9_3 : vtest56 40934464 64 8192 prec9_3=true := by decide +kernel
private theorem cert9_3 : Covers 40934464 41983040 :=
  covers_five 40934464 64 8192 prec9_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass9_3)

private theorem cert9 : Covers 37788736 41983040 := (covers_join cert9_0 (covers_join cert9_1 (covers_join cert9_2 cert9_3)))

private def prec10_0 : ℕ := 0x4735534435458553545634458465435443454544545343433654444443474645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10_0 : vtest56 41983040 64 8192 prec10_0=true := by decide +kernel
private theorem cert10_0 : Covers 41983040 43031616 :=
  covers_five 41983040 64 8192 prec10_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass10_0)

private def prec10_1 : ℕ := 0x3644447374444545534343453545355434345454553344434345455546443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10_1 : vtest56 43031616 64 8192 prec10_1=true := by decide +kernel
private theorem cert10_1 : Covers 43031616 44080192 :=
  covers_five 43031616 64 8192 prec10_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass10_1)

private def prec10_2 : ℕ := 0x4343435455433354565446663535535634545554344336544443544546464444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10_2 : vtest56 44080192 64 8192 prec10_2=true := by decide +kernel
private theorem cert10_2 : Covers 44080192 45128768 :=
  covers_five 44080192 64 8192 prec10_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass10_2)

private def prec10_3 : ℕ := 0x6444733543435444444535446435645344455655334734544333456446447345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10_3 : vtest56 45128768 64 8192 prec10_3=true := by decide +kernel
private theorem cert10_3 : Covers 45128768 46177344 :=
  covers_five 45128768 64 8192 prec10_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass10_3)

private theorem cert10 : Covers 41983040 46177344 := (covers_join cert10_0 (covers_join cert10_1 (covers_join cert10_2 cert10_3)))

private def prec11_0 : ℕ := 0x3445534654435334434464644445543545544449443434435445444445644344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11_0 : vtest56 46177344 64 8192 prec11_0=true := by decide +kernel
private theorem cert11_0 : Covers 46177344 47225920 :=
  covers_five 46177344 64 8192 prec11_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass11_0)

private def prec11_1 : ℕ := 0x5543543446654644544433534443545334337543453464643345354533643434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11_1 : vtest56 47225920 64 8192 prec11_1=true := by decide +kernel
private theorem cert11_1 : Covers 47225920 48274496 :=
  covers_five 47225920 64 8192 prec11_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass11_1)

private def prec11_2 : ℕ := 0x6534644337344353544964353545455345433435634443545345553454643374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11_2 : vtest56 48274496 64 8192 prec11_2=true := by decide +kernel
private theorem cert11_2 : Covers 48274496 49323072 :=
  covers_five 48274496 64 8192 prec11_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass11_2)

private def prec11_3 : ℕ := 0x4463344335346446464446444544463434354434744534343455534543443634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11_3 : vtest56 49323072 64 8192 prec11_3=true := by decide +kernel
private theorem cert11_3 : Covers 49323072 50371648 :=
  covers_five 49323072 64 8192 prec11_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass11_3)

private theorem cert11 : Covers 46177344 50371648 := (covers_join cert11_0 (covers_join cert11_1 (covers_join cert11_2 cert11_3)))

private def prec12_0 : ℕ := 0x3543445334445443533353545444753444445534354444344334333344633435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12_0 : vtest56 50371648 64 8192 prec12_0=true := by decide +kernel
private theorem cert12_0 : Covers 50371648 51420224 :=
  covers_five 50371648 64 8192 prec12_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass12_0)

private def prec12_1 : ℕ := 0x3543434644535644444434434455543535463444344464433344437335364444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12_1 : vtest56 51420224 64 8192 prec12_1=true := by decide +kernel
private theorem cert12_1 : Covers 51420224 52468800 :=
  covers_five 51420224 64 8192 prec12_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass12_1)

private def prec12_2 : ℕ := 0x3454543555545544343644357448345443455355434444553543443464343444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12_2 : vtest56 52468800 64 8192 prec12_2=true := by decide +kernel
private theorem cert12_2 : Covers 52468800 53517376 :=
  covers_five 52468800 64 8192 prec12_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass12_2)

private def prec12_3 : ℕ := 0x4446355463454534365354544634433535544843444434435374566654534544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12_3 : vtest56 53517376 64 8192 prec12_3=true := by decide +kernel
private theorem cert12_3 : Covers 53517376 54565952 :=
  covers_five 53517376 64 8192 prec12_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass12_3)

private theorem cert12 : Covers 50371648 54565952 := (covers_join cert12_0 (covers_join cert12_1 (covers_join cert12_2 cert12_3)))

private def prec13_0 : ℕ := 0x5354453353455343434534344547444566334674434576563435535333433545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13_0 : vtest56 54565952 64 8192 prec13_0=true := by decide +kernel
private theorem cert13_0 : Covers 54565952 55614528 :=
  covers_five 54565952 64 8192 prec13_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass13_0)

private def prec13_1 : ℕ := 0x4454444358343543445445343554465434544553544456357554533464346443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13_1 : vtest56 55614528 64 8192 prec13_1=true := by decide +kernel
private theorem cert13_1 : Covers 55614528 56663104 :=
  covers_five 55614528 64 8192 prec13_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass13_1)

private def prec13_2 : ℕ := 0x5473634433334346334635554545466464344546336544344443454565453444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13_2 : vtest56 56663104 64 8192 prec13_2=true := by decide +kernel
private theorem cert13_2 : Covers 56663104 57711680 :=
  covers_five 56663104 64 8192 prec13_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass13_2)

private def prec13_3 : ℕ := 0x3444553554745354464533754444545344446444455434444454655456345444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13_3 : vtest56 57711680 64 8192 prec13_3=true := by decide +kernel
private theorem cert13_3 : Covers 57711680 58760256 :=
  covers_five 57711680 64 8192 prec13_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass13_3)

private theorem cert13 : Covers 54565952 58760256 := (covers_join cert13_0 (covers_join cert13_1 (covers_join cert13_2 cert13_3)))

private def prec14_0 : ℕ := 0x4474356344544538543354544434436544434544644343433534464664443555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14_0 : vtest56 58760256 64 8192 prec14_0=true := by decide +kernel
private theorem cert14_0 : Covers 58760256 59808832 :=
  covers_five 58760256 64 8192 prec14_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass14_0)

private def prec14_1 : ℕ := 0x4535354345535644553777354345343443344346345465444333454353374444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14_1 : vtest56 59808832 64 8192 prec14_1=true := by decide +kernel
private theorem cert14_1 : Covers 59808832 60857408 :=
  covers_five 59808832 64 8192 prec14_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass14_1)

private def prec14_2 : ℕ := 0x5454565566545433443434434634644743343334545453344446544545454443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14_2 : vtest56 60857408 64 8192 prec14_2=true := by decide +kernel
private theorem cert14_2 : Covers 60857408 61905984 :=
  covers_five 60857408 64 8192 prec14_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass14_2)

private def prec14_3 : ℕ := 0x3548444544847443465544454445454343445445454364555344644543364464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14_3 : vtest56 61905984 64 8192 prec14_3=true := by decide +kernel
private theorem cert14_3 : Covers 61905984 62954560 :=
  covers_five 61905984 64 8192 prec14_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass14_3)

private theorem cert14 : Covers 58760256 62954560 := (covers_join cert14_0 (covers_join cert14_1 (covers_join cert14_2 cert14_3)))

private def prec15_0 : ℕ := 0x6534644453343354456344535444453646343663355436434333644534454534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15_0 : vtest56 62954560 64 8192 prec15_0=true := by decide +kernel
private theorem cert15_0 : Covers 62954560 64003136 :=
  covers_five 62954560 64 8192 prec15_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass15_0)

private def prec15_1 : ℕ := 0x4443343343654b46556544446443445434444533534785433564634544444573
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15_1 : vtest56 64003136 64 8192 prec15_1=true := by decide +kernel
private theorem cert15_1 : Covers 64003136 65051712 :=
  covers_five 64003136 64 8192 prec15_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass15_1)

private def prec15_2 : ℕ := 0x3334354555333543454436454455545644544443535556355434344445335545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15_2 : vtest56 65051712 64 8192 prec15_2=true := by decide +kernel
private theorem cert15_2 : Covers 65051712 66100288 :=
  covers_five 65051712 64 8192 prec15_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass15_2)

private def prec15_3 : ℕ := 0x5343548443445645445339444344344454435353335344464543444334435445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15_3 : vtest56 66100288 64 8192 prec15_3=true := by decide +kernel
private theorem cert15_3 : Covers 66100288 67148864 :=
  covers_five 66100288 64 8192 prec15_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass15_3)

private theorem cert15 : Covers 62954560 67148864 := (covers_join cert15_0 (covers_join cert15_1 (covers_join cert15_2 cert15_3)))

private def prec16_0 : ℕ := 0x3335434444364443344345534355435445744444454456365354558333434354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16_0 : vtest56 67148864 64 8192 prec16_0=true := by decide +kernel
private theorem cert16_0 : Covers 67148864 68197440 :=
  covers_five 67148864 64 8192 prec16_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass16_0)

private def prec16_1 : ℕ := 0x4633643734433534443343343444347544655543444554435546436445554644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16_1 : vtest56 68197440 64 8192 prec16_1=true := by decide +kernel
private theorem cert16_1 : Covers 68197440 69246016 :=
  covers_five 68197440 64 8192 prec16_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass16_1)

private def prec16_2 : ℕ := 0x4546564354544434444466545345454353453555584445345545343345354344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16_2 : vtest56 69246016 64 8192 prec16_2=true := by decide +kernel
private theorem cert16_2 : Covers 69246016 70294592 :=
  covers_five 69246016 64 8192 prec16_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass16_2)

private def prec16_3 : ℕ := 0x5455335574644334455444545443374334433545554354344686354444774554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16_3 : vtest56 70294592 64 8192 prec16_3=true := by decide +kernel
private theorem cert16_3 : Covers 70294592 71343168 :=
  covers_five 70294592 64 8192 prec16_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass16_3)

private theorem cert16 : Covers 67148864 71343168 := (covers_join cert16_0 (covers_join cert16_1 (covers_join cert16_2 cert16_3)))

private def prec17_0 : ℕ := 0x4534535764644345434344445554544633445434333535367434435453443334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17_0 : vtest56 71343168 64 8192 prec17_0=true := by decide +kernel
private theorem cert17_0 : Covers 71343168 72391744 :=
  covers_five 71343168 64 8192 prec17_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass17_0)

private def prec17_1 : ℕ := 0x3455443543445644333335654554444343455745564347435434534454344544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17_1 : vtest56 72391744 64 8192 prec17_1=true := by decide +kernel
private theorem cert17_1 : Covers 72391744 73440320 :=
  covers_five 72391744 64 8192 prec17_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass17_1)

private def prec17_2 : ℕ := 0x4733436356433343333556566494344445454444343357334645534653554445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17_2 : vtest56 73440320 64 8192 prec17_2=true := by decide +kernel
private theorem cert17_2 : Covers 73440320 74488896 :=
  covers_five 73440320 64 8192 prec17_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass17_2)

private def prec17_3 : ℕ := 0x3444336564568355364346545754545343554644356344564354395544365353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17_3 : vtest56 74488896 64 8192 prec17_3=true := by decide +kernel
private theorem cert17_3 : Covers 74488896 75537472 :=
  covers_five 74488896 64 8192 prec17_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass17_3)

private theorem cert17 : Covers 71343168 75537472 := (covers_join cert17_0 (covers_join cert17_1 (covers_join cert17_2 cert17_3)))

private def prec18_0 : ℕ := 0x5454645534364353453444355534444446344434385544344653564554444334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18_0 : vtest56 75537472 64 8192 prec18_0=true := by decide +kernel
private theorem cert18_0 : Covers 75537472 76586048 :=
  covers_five 75537472 64 8192 prec18_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass18_0)

private def prec18_1 : ℕ := 0x3433344354355738555343335457435554444435545374443434533444454637
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18_1 : vtest56 76586048 64 8192 prec18_1=true := by decide +kernel
private theorem cert18_1 : Covers 76586048 77634624 :=
  covers_five 76586048 64 8192 prec18_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass18_1)

private def prec18_2 : ℕ := 0x3545543354433356345343645455443344564543353645553454444343345566
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18_2 : vtest56 77634624 64 8192 prec18_2=true := by decide +kernel
private theorem cert18_2 : Covers 77634624 78683200 :=
  covers_five 77634624 64 8192 prec18_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass18_2)

private def prec18_3 : ℕ := 0x3344344337554454534436654354544543554335458533354465564435545444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18_3 : vtest56 78683200 64 8192 prec18_3=true := by decide +kernel
private theorem cert18_3 : Covers 78683200 79731776 :=
  covers_five 78683200 64 8192 prec18_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass18_3)

private theorem cert18 : Covers 75537472 79731776 := (covers_join cert18_0 (covers_join cert18_1 (covers_join cert18_2 cert18_3)))

private def prec19_0 : ℕ := 0x5445435445343734435545443443534375654364654474448454455433434364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19_0 : vtest56 79731776 64 8192 prec19_0=true := by decide +kernel
private theorem cert19_0 : Covers 79731776 80780352 :=
  covers_five 79731776 64 8192 prec19_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass19_0)

private def prec19_1 : ℕ := 0x5444456454644345373533454533343444444443364354543443443653437444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19_1 : vtest56 80780352 64 8192 prec19_1=true := by decide +kernel
private theorem cert19_1 : Covers 80780352 81828928 :=
  covers_five 80780352 64 8192 prec19_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass19_1)

private def prec19_2 : ℕ := 0x3454464544353443574455444447455446444544545444545334445346434534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19_2 : vtest56 81828928 64 8192 prec19_2=true := by decide +kernel
private theorem cert19_2 : Covers 81828928 82877504 :=
  covers_five 81828928 64 8192 prec19_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass19_2)

private def prec19_3 : ℕ := 0x5356344434444453453443543477363533545363453534557435444344453554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19_3 : vtest56 82877504 64 8192 prec19_3=true := by decide +kernel
private theorem cert19_3 : Covers 82877504 83926080 :=
  covers_five 82877504 64 8192 prec19_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass19_3)

private theorem cert19 : Covers 79731776 83926080 := (covers_join cert19_0 (covers_join cert19_1 (covers_join cert19_2 cert19_3)))

private def prec20_0 : ℕ := 0x6434545443454353346544335544644544557433743455544443444454454434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20_0 : vtest56 83926080 64 8192 prec20_0=true := by decide +kernel
private theorem cert20_0 : Covers 83926080 84974656 :=
  covers_five 83926080 64 8192 prec20_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass20_0)

private def prec20_1 : ℕ := 0x3644435445444874443444364446534335346443434444334643454455754343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20_1 : vtest56 84974656 64 8192 prec20_1=true := by decide +kernel
private theorem cert20_1 : Covers 84974656 86023232 :=
  covers_five 84974656 64 8192 prec20_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass20_1)

private def prec20_2 : ℕ := 0x4455343454344334544544434645433544734844363454636554544534643344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20_2 : vtest56 86023232 64 8192 prec20_2=true := by decide +kernel
private theorem cert20_2 : Covers 86023232 87071808 :=
  covers_five 86023232 64 8192 prec20_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass20_2)

private def prec20_3 : ℕ := 0x3434455453443543463445544455473454644445444354334433344443643443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20_3 : vtest56 87071808 64 8192 prec20_3=true := by decide +kernel
private theorem cert20_3 : Covers 87071808 88120384 :=
  covers_five 87071808 64 8192 prec20_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass20_3)

private theorem cert20 : Covers 83926080 88120384 := (covers_join cert20_0 (covers_join cert20_1 (covers_join cert20_2 cert20_3)))

private def prec21_0 : ℕ := 0x4644544346434643345445483353466544433334443443658555454634555344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21_0 : vtest56 88120384 64 8192 prec21_0=true := by decide +kernel
private theorem cert21_0 : Covers 88120384 89168960 :=
  covers_five 88120384 64 8192 prec21_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass21_0)

private def prec21_1 : ℕ := 0x3334334543753544544346544545333475333645456634643333553365435545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21_1 : vtest56 89168960 64 8192 prec21_1=true := by decide +kernel
private theorem cert21_1 : Covers 89168960 90217536 :=
  covers_five 89168960 64 8192 prec21_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass21_1)

private def prec21_2 : ℕ := 0x3553543493734453436455443445364344544544644444645463644554454434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21_2 : vtest56 90217536 64 8192 prec21_2=true := by decide +kernel
private theorem cert21_2 : Covers 90217536 91266112 :=
  covers_five 90217536 64 8192 prec21_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass21_2)

private def prec21_3 : ℕ := 0x4333455455474453445434343444333343654353563644444443444555533353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21_3 : vtest56 91266112 64 8192 prec21_3=true := by decide +kernel
private theorem cert21_3 : Covers 91266112 92314688 :=
  covers_five 91266112 64 8192 prec21_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass21_3)

private theorem cert21 : Covers 88120384 92314688 := (covers_join cert21_0 (covers_join cert21_1 (covers_join cert21_2 cert21_3)))

private def prec22_0 : ℕ := 0x4443364654354634454434445444564534433454673345455337443344443444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_0 : vtest56 92314688 64 8192 prec22_0=true := by decide +kernel
private theorem cert22_0 : Covers 92314688 93363264 :=
  covers_five 92314688 64 8192 prec22_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass22_0)

private def prec22_1 : ℕ := 0x4434643434348444343363434366434554444457584443445334454343548434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_1 : vtest56 93363264 64 8192 prec22_1=true := by decide +kernel
private theorem cert22_1 : Covers 93363264 94411840 :=
  covers_five 93363264 64 8192 prec22_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass22_1)

private def prec22_2 : ℕ := 0x5934644534554557434345545455554334464444557453443656564536456593
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_2 : vtest56 94411840 64 8192 prec22_2=true := by decide +kernel
private theorem cert22_2 : Covers 94411840 95460416 :=
  covers_five 94411840 64 8192 prec22_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass22_2)

private def prec22_3 : ℕ := 0x4433453454545354435444435344454334544454335545356468563443445334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_3 : vtest56 95460416 64 8192 prec22_3=true := by decide +kernel
private theorem cert22_3 : Covers 95460416 96508992 :=
  covers_five 95460416 64 8192 prec22_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass22_3)

private theorem cert22 : Covers 92314688 96508992 := (covers_join cert22_0 (covers_join cert22_1 (covers_join cert22_2 cert22_3)))

private def prec23_0 : ℕ := 0x4434444464376345483435353456333844543453445555446444453454584346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_0 : vtest56 96508992 64 8192 prec23_0=true := by decide +kernel
private theorem cert23_0 : Covers 96508992 97557568 :=
  covers_five 96508992 64 8192 prec23_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass23_0)

private def prec23_1 : ℕ := 0x3455564543463364644555744344445853356444344444435444544644344445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_1 : vtest56 97557568 64 8192 prec23_1=true := by decide +kernel
private theorem cert23_1 : Covers 97557568 98606144 :=
  covers_five 97557568 64 8192 prec23_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass23_1)

private def prec23_2 : ℕ := 0x4484434534545654467534444335543545354534495445556486544434543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_2 : vtest56 98606144 64 8192 prec23_2=true := by decide +kernel
private theorem cert23_2 : Covers 98606144 99654720 :=
  covers_five 98606144 64 8192 prec23_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass23_2)

private def prec23_3 : ℕ := 0x3548534465546454333435464535645646355374465445334355444355376355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_3 : vtest56 99654720 64 8192 prec23_3=true := by decide +kernel
private theorem cert23_3 : Covers 99654720 100703296 :=
  covers_five 99654720 64 8192 prec23_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass23_3)

private theorem cert23 : Covers 96508992 100703296 := (covers_join cert23_0 (covers_join cert23_1 (covers_join cert23_2 cert23_3)))

private def prec24_0 : ℕ := 0x6394663454475354444355545555335433534443554444444655456444447734
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_0 : vtest56 100703296 64 8192 prec24_0=true := by decide +kernel
private theorem cert24_0 : Covers 100703296 101751872 :=
  covers_five 100703296 64 8192 prec24_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass24_0)

private def prec24_1 : ℕ := 0x4433633456453434454434345654444344549443344433453544745473454434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_1 : vtest56 101751872 64 8192 prec24_1=true := by decide +kernel
private theorem cert24_1 : Covers 101751872 102800448 :=
  covers_five 101751872 64 8192 prec24_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass24_1)

private def prec24_2 : ℕ := 0x6834356445536354445455554353454554555535446355468364444453433664
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_2 : vtest56 102800448 64 8192 prec24_2=true := by decide +kernel
private theorem cert24_2 : Covers 102800448 103849024 :=
  covers_five 102800448 64 8192 prec24_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass24_2)

private def prec24_3 : ℕ := 0x7343453335444544445433443454344444734443633346333544354664444638
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_3 : vtest56 103849024 64 8192 prec24_3=true := by decide +kernel
private theorem cert24_3 : Covers 103849024 104897600 :=
  covers_five 103849024 64 8192 prec24_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass24_3)

private theorem cert24 : Covers 100703296 104897600 := (covers_join cert24_0 (covers_join cert24_1 (covers_join cert24_2 cert24_3)))

private def prec25_0 : ℕ := 0x4444563444357554444343545533554634353433444664453344444343443446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_0 : vtest56 104897600 64 8192 prec25_0=true := by decide +kernel
private theorem cert25_0 : Covers 104897600 105946176 :=
  covers_five 104897600 64 8192 prec25_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass25_0)

private def prec25_1 : ℕ := 0x4644734346344344644445334464445444534534555546344543654444444654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_1 : vtest56 105946176 64 8192 prec25_1=true := by decide +kernel
private theorem cert25_1 : Covers 105946176 106994752 :=
  covers_five 105946176 64 8192 prec25_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass25_1)

private def prec25_2 : ℕ := 0x3645444445455464443346444443545454534344554434543463443343453536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_2 : vtest56 106994752 64 8192 prec25_2=true := by decide +kernel
private theorem cert25_2 : Covers 106994752 108043328 :=
  covers_five 106994752 64 8192 prec25_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass25_2)

private def prec25_3 : ℕ := 0x6455353545443365364544645545334444343454454454465363364364345364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_3 : vtest56 108043328 64 8192 prec25_3=true := by decide +kernel
private theorem cert25_3 : Covers 108043328 109091904 :=
  covers_five 108043328 64 8192 prec25_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass25_3)

private theorem cert25 : Covers 104897600 109091904 := (covers_join cert25_0 (covers_join cert25_1 (covers_join cert25_2 cert25_3)))

private def prec26_0 : ℕ := 0x3354344643433563645334445544444533454355436444533453433346453345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_0 : vtest56 109091904 64 8192 prec26_0=true := by decide +kernel
private theorem cert26_0 : Covers 109091904 110140480 :=
  covers_five 109091904 64 8192 prec26_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass26_0)

private def prec26_1 : ℕ := 0x4344343343433445474455545434533545435544444534443644554545345655
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_1 : vtest56 110140480 64 8192 prec26_1=true := by decide +kernel
private theorem cert26_1 : Covers 110140480 111189056 :=
  covers_five 110140480 64 8192 prec26_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass26_1)

private def prec26_2 : ℕ := 0x5334435354795333434353534447444454645444443634534465544454554444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_2 : vtest56 111189056 64 8192 prec26_2=true := by decide +kernel
private theorem cert26_2 : Covers 111189056 112237632 :=
  covers_five 111189056 64 8192 prec26_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass26_2)

private def prec26_3 : ℕ := 0x4444445353554443344364553844355633334498443533564644948445634333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_3 : vtest56 112237632 64 8192 prec26_3=true := by decide +kernel
private theorem cert26_3 : Covers 112237632 113286208 :=
  covers_five 112237632 64 8192 prec26_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass26_3)

private theorem cert26 : Covers 109091904 113286208 := (covers_join cert26_0 (covers_join cert26_1 (covers_join cert26_2 cert26_3)))

private def prec27_0 : ℕ := 0x3443353433364545344434357464535344544643654564548545543445484543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_0 : vtest56 113286208 64 8192 prec27_0=true := by decide +kernel
private theorem cert27_0 : Covers 113286208 114334784 :=
  covers_five 113286208 64 8192 prec27_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass27_0)

private def prec27_1 : ℕ := 0x5444443444533445564545454346535443554354443433455454335565534454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_1 : vtest56 114334784 64 8192 prec27_1=true := by decide +kernel
private theorem cert27_1 : Covers 114334784 115383360 :=
  covers_five 114334784 64 8192 prec27_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass27_1)

private def prec27_2 : ℕ := 0x5434544443354446344437454445555356454443455555345435446654466446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_2 : vtest56 115383360 64 8192 prec27_2=true := by decide +kernel
private theorem cert27_2 : Covers 115383360 116431936 :=
  covers_five 115383360 64 8192 prec27_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass27_2)

private def prec27_3 : ℕ := 0x9334444554733463875454364463456445434547554554544536444343434566
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_3 : vtest56 116431936 64 8192 prec27_3=true := by decide +kernel
private theorem cert27_3 : Covers 116431936 117480512 :=
  covers_five 116431936 64 8192 prec27_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass27_3)

private theorem cert27 : Covers 113286208 117480512 := (covers_join cert27_0 (covers_join cert27_1 (covers_join cert27_2 cert27_3)))

private def prec28_0 : ℕ := 0x6454434455663554644535964437354644557453344444555374744543544354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_0 : vtest56 117480512 64 8192 prec28_0=true := by decide +kernel
private theorem cert28_0 : Covers 117480512 118529088 :=
  covers_five 117480512 64 8192 prec28_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass28_0)

private def prec28_1 : ℕ := 0x5446544475734545447455344365454435458343563444473344653533564565
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_1 : vtest56 118529088 64 8192 prec28_1=true := by decide +kernel
private theorem cert28_1 : Covers 118529088 119577664 :=
  covers_five 118529088 64 8192 prec28_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass28_1)

private def prec28_2 : ℕ := 0x4365444553336445455556434774543566433454445545343354563344644534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_2 : vtest56 119577664 64 8192 prec28_2=true := by decide +kernel
private theorem cert28_2 : Covers 119577664 120626240 :=
  covers_five 119577664 64 8192 prec28_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass28_2)

private def prec28_3 : ℕ := 0x4433444644556353343433454556354354444544335433353445355434354535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_3 : vtest56 120626240 64 8192 prec28_3=true := by decide +kernel
private theorem cert28_3 : Covers 120626240 121674816 :=
  covers_five 120626240 64 8192 prec28_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass28_3)

private theorem cert28 : Covers 117480512 121674816 := (covers_join cert28_0 (covers_join cert28_1 (covers_join cert28_2 cert28_3)))

private def prec29_0 : ℕ := 0x5347455334544444444554364354343546646354444553437754364454655444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_0 : vtest56 121674816 64 8192 prec29_0=true := by decide +kernel
private theorem cert29_0 : Covers 121674816 122723392 :=
  covers_five 121674816 64 8192 prec29_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass29_0)

private def prec29_1 : ℕ := 0x4433755345454444444534433444344454453545444433433444437744653383
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_1 : vtest56 122723392 64 8192 prec29_1=true := by decide +kernel
private theorem cert29_1 : Covers 122723392 123771968 :=
  covers_five 122723392 64 8192 prec29_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass29_1)

private def prec29_2 : ℕ := 0x4343463674343543454453444464443544454345544548444455443444555544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_2 : vtest56 123771968 64 8192 prec29_2=true := by decide +kernel
private theorem cert29_2 : Covers 123771968 124820544 :=
  covers_five 123771968 64 8192 prec29_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass29_2)

private def prec29_3 : ℕ := 0x6554445643453334455543465555544445436445564595464635433464554535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_3 : vtest56 124820544 64 8192 prec29_3=true := by decide +kernel
private theorem cert29_3 : Covers 124820544 125869120 :=
  covers_five 124820544 64 8192 prec29_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass29_3)

private theorem cert29 : Covers 121674816 125869120 := (covers_join cert29_0 (covers_join cert29_1 (covers_join cert29_2 cert29_3)))

private def prec30_0 : ℕ := 0x3334343464544644443563448443443534333435444534444544454555644645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_0 : vtest56 125869120 64 8192 prec30_0=true := by decide +kernel
private theorem cert30_0 : Covers 125869120 126917696 :=
  covers_five 125869120 64 8192 prec30_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass30_0)

private def prec30_1 : ℕ := 0x347644555535a554455444545444554556534436643634455634543343455753
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_1 : vtest56 126917696 64 8192 prec30_1=true := by decide +kernel
private theorem cert30_1 : Covers 126917696 127966272 :=
  covers_five 126917696 64 8192 prec30_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass30_1)

private def prec30_2 : ℕ := 0x4574443434345434554453435354555655455634343b33544345635345544434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_2 : vtest56 127966272 64 8192 prec30_2=true := by decide +kernel
private theorem cert30_2 : Covers 127966272 129014848 :=
  covers_five 127966272 64 8192 prec30_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass30_2)

private def prec30_3 : ℕ := 0x3555365434533445555454644444444553454535534346553466444444343354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_3 : vtest56 129014848 64 8192 prec30_3=true := by decide +kernel
private theorem cert30_3 : Covers 129014848 130063424 :=
  covers_five 129014848 64 8192 prec30_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass30_3)

private theorem cert30 : Covers 125869120 130063424 := (covers_join cert30_0 (covers_join cert30_1 (covers_join cert30_2 cert30_3)))

private def prec31_0 : ℕ := 0x4443643535743544535443445445455573544364453546545544543634343345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_0 : vtest56 130063424 64 8192 prec31_0=true := by decide +kernel
private theorem cert31_0 : Covers 130063424 131112000 :=
  covers_five 130063424 64 8192 prec31_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass31_0)

private def prec31_1 : ℕ := 0x4444443344454445445533343444444555457445456533445445546443555535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_1 : vtest56 131112000 64 8192 prec31_1=true := by decide +kernel
private theorem cert31_1 : Covers 131112000 132160576 :=
  covers_five 131112000 64 8192 prec31_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass31_1)

private def prec31_2 : ℕ := 0x3653534656344745343534437433546544334334634434743466355454574535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_2 : vtest56 132160576 64 8192 prec31_2=true := by decide +kernel
private theorem cert31_2 : Covers 132160576 133209152 :=
  covers_five 132160576 64 8192 prec31_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass31_2)

private def prec31_3 : ℕ := 0x4634435454454344447445344565444346344447445455635644474434554444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_3 : vtest56 133209152 64 8192 prec31_3=true := by decide +kernel
private theorem cert31_3 : Covers 133209152 134257728 :=
  covers_five 133209152 64 8192 prec31_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass31_3)

private theorem cert31 : Covers 130063424 134257728 := (covers_join cert31_0 (covers_join cert31_1 (covers_join cert31_2 cert31_3)))

private def prec32_0 : ℕ := 0x4476345455444444345546345355445454454433355344943544454555445454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_0 : vtest56 134257728 64 8192 prec32_0=true := by decide +kernel
private theorem cert32_0 : Covers 134257728 135306304 :=
  covers_five 134257728 64 8192 prec32_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass32_0)

private def prec32_1 : ℕ := 0x4444355644854454333365433343843334335454483345454385435334463744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_1 : vtest56 135306304 64 8192 prec32_1=true := by decide +kernel
private theorem cert32_1 : Covers 135306304 136354880 :=
  covers_five 135306304 64 8192 prec32_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass32_1)

private def prec32_2 : ℕ := 0x5534454545444357345364335544544535463534544333553345543554434335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_2 : vtest56 136354880 64 8192 prec32_2=true := by decide +kernel
private theorem cert32_2 : Covers 136354880 137403456 :=
  covers_five 136354880 64 8192 prec32_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass32_2)

private def prec32_3 : ℕ := 0xa445444574846444436333354545554434545445343546434455455533334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_3 : vtest56 137403456 64 8192 prec32_3=true := by decide +kernel
private theorem cert32_3 : Covers 137403456 138452032 :=
  covers_five 137403456 64 8192 prec32_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass32_3)

private theorem cert32 : Covers 134257728 138452032 := (covers_join cert32_0 (covers_join cert32_1 (covers_join cert32_2 cert32_3)))

private def prec33_0 : ℕ := 0x3744444734645543433444456534555354454656445545644554456343543845
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_0 : vtest56 138452032 64 8192 prec33_0=true := by decide +kernel
private theorem cert33_0 : Covers 138452032 139500608 :=
  covers_five 138452032 64 8192 prec33_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass33_0)

private def prec33_1 : ℕ := 0x453644b645343343363434375444344433345584654464333454448349458444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_1 : vtest56 139500608 64 8192 prec33_1=true := by decide +kernel
private theorem cert33_1 : Covers 139500608 140549184 :=
  covers_five 139500608 64 8192 prec33_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass33_1)

private def prec33_2 : ℕ := 0x5444344547344335644445453344344335444353646534353544344434543455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_2 : vtest56 140549184 64 8192 prec33_2=true := by decide +kernel
private theorem cert33_2 : Covers 140549184 141597760 :=
  covers_five 140549184 64 8192 prec33_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass33_2)

private def prec33_3 : ℕ := 0x5454444344575334434354354334443755444445344444544334354353634434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_3 : vtest56 141597760 64 8192 prec33_3=true := by decide +kernel
private theorem cert33_3 : Covers 141597760 142646336 :=
  covers_five 141597760 64 8192 prec33_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass33_3)

private theorem cert33 : Covers 138452032 142646336 := (covers_join cert33_0 (covers_join cert33_1 (covers_join cert33_2 cert33_3)))

private def prec34_0 : ℕ := 0x3553444445557454454444335345444345643644443465754443446445563545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_0 : vtest56 142646336 64 8192 prec34_0=true := by decide +kernel
private theorem cert34_0 : Covers 142646336 143694912 :=
  covers_five 142646336 64 8192 prec34_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass34_0)

private def prec34_1 : ℕ := 0x3756437663544455334534344446645435465434433544634546554434344393
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_1 : vtest56 143694912 64 8192 prec34_1=true := by decide +kernel
private theorem cert34_1 : Covers 143694912 144743488 :=
  covers_five 143694912 64 8192 prec34_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass34_1)

private def prec34_2 : ℕ := 0x4544445433554557454545656445444443444364345545453443444434535444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_2 : vtest56 144743488 64 8192 prec34_2=true := by decide +kernel
private theorem cert34_2 : Covers 144743488 145792064 :=
  covers_five 144743488 64 8192 prec34_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass34_2)

private def prec34_3 : ℕ := 0x5645353437645443553535454444343434364555635545644568545443433364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_3 : vtest56 145792064 64 8192 prec34_3=true := by decide +kernel
private theorem cert34_3 : Covers 145792064 146840640 :=
  covers_five 145792064 64 8192 prec34_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass34_3)

private theorem cert34 : Covers 142646336 146840640 := (covers_join cert34_0 (covers_join cert34_1 (covers_join cert34_2 cert34_3)))

private def prec35_0 : ℕ := 0x8435334544533464754453434743375446444455433434444546435356545353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_0 : vtest56 146840640 64 8192 prec35_0=true := by decide +kernel
private theorem cert35_0 : Covers 146840640 147889216 :=
  covers_five 146840640 64 8192 prec35_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass35_0)

private def prec35_1 : ℕ := 0x3343654443453448335464344643344645443453433443364633343344445444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_1 : vtest56 147889216 64 8192 prec35_1=true := by decide +kernel
private theorem cert35_1 : Covers 147889216 148937792 :=
  covers_five 147889216 64 8192 prec35_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass35_1)

private def prec35_2 : ℕ := 0x4544534545643455453443444364554543445356455334344554654645435444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_2 : vtest56 148937792 64 8192 prec35_2=true := by decide +kernel
private theorem cert35_2 : Covers 148937792 149986368 :=
  covers_five 148937792 64 8192 prec35_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass35_2)

private def prec35_3 : ℕ := 0x5546553544434463445546445465544555435533435455354439454633435446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_3 : vtest56 149986368 64 8192 prec35_3=true := by decide +kernel
private theorem cert35_3 : Covers 149986368 151034944 :=
  covers_five 149986368 64 8192 prec35_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass35_3)

private theorem cert35 : Covers 146840640 151034944 := (covers_join cert35_0 (covers_join cert35_1 (covers_join cert35_2 cert35_3)))

private def prec36_0 : ℕ := 0x5334546456343557466444544453434554344454444445443353455444443434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_0 : vtest56 151034944 64 8192 prec36_0=true := by decide +kernel
private theorem cert36_0 : Covers 151034944 152083520 :=
  covers_five 151034944 64 8192 prec36_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass36_0)

private def prec36_1 : ℕ := 0x4445374435463334854435454454464443455745363354344445543443444443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_1 : vtest56 152083520 64 8192 prec36_1=true := by decide +kernel
private theorem cert36_1 : Covers 152083520 153132096 :=
  covers_five 152083520 64 8192 prec36_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass36_1)

private def prec36_2 : ℕ := 0x7558436444444544444543343354443563344444533454446633455334544445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_2 : vtest56 153132096 64 8192 prec36_2=true := by decide +kernel
private theorem cert36_2 : Covers 153132096 154180672 :=
  covers_five 153132096 64 8192 prec36_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass36_2)

private def prec36_3 : ℕ := 0x5443545663434635544364458565343345343344334434444545756435433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_3 : vtest56 154180672 64 8192 prec36_3=true := by decide +kernel
private theorem cert36_3 : Covers 154180672 155229248 :=
  covers_five 154180672 64 8192 prec36_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass36_3)

private theorem cert36 : Covers 151034944 155229248 := (covers_join cert36_0 (covers_join cert36_1 (covers_join cert36_2 cert36_3)))

private def prec37_0 : ℕ := 0x3565445734344444534354335663475454443554554453444343644654474444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_0 : vtest56 155229248 64 8192 prec37_0=true := by decide +kernel
private theorem cert37_0 : Covers 155229248 156277824 :=
  covers_five 155229248 64 8192 prec37_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass37_0)

private def prec37_1 : ℕ := 0x4355434555683534344434354454553345455334433354454474654545555434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_1 : vtest56 156277824 64 8192 prec37_1=true := by decide +kernel
private theorem cert37_1 : Covers 156277824 157326400 :=
  covers_five 156277824 64 8192 prec37_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass37_1)

private def prec37_2 : ℕ := 0x4444564434544333533444454446643443443455545465344444534434353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_2 : vtest56 157326400 64 8192 prec37_2=true := by decide +kernel
private theorem cert37_2 : Covers 157326400 158374976 :=
  covers_five 157326400 64 8192 prec37_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass37_2)

private def prec37_3 : ℕ := 0x344446534345434343544434654b333364345446634544556434455346455444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_3 : vtest56 158374976 64 8192 prec37_3=true := by decide +kernel
private theorem cert37_3 : Covers 158374976 159423552 :=
  covers_five 158374976 64 8192 prec37_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass37_3)

private theorem cert37 : Covers 155229248 159423552 := (covers_join cert37_0 (covers_join cert37_1 (covers_join cert37_2 cert37_3)))

private def prec38_0 : ℕ := 0x3438455447544457355544555444446544444533344434344543563564336543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_0 : vtest56 159423552 64 8192 prec38_0=true := by decide +kernel
private theorem cert38_0 : Covers 159423552 160472128 :=
  covers_five 159423552 64 8192 prec38_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass38_0)

private def prec38_1 : ℕ := 0x5334633644353354545345347434353434844554464564454343445544344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_1 : vtest56 160472128 64 8192 prec38_1=true := by decide +kernel
private theorem cert38_1 : Covers 160472128 161520704 :=
  covers_five 160472128 64 8192 prec38_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass38_1)

private def prec38_2 : ℕ := 0x5343444356336453555444563534543454445469536765764544374334363443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_2 : vtest56 161520704 64 8192 prec38_2=true := by decide +kernel
private theorem cert38_2 : Covers 161520704 162569280 :=
  covers_five 161520704 64 8192 prec38_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass38_2)

private def prec38_3 : ℕ := 0x6356544533434435343444454544436353436455745455344444433344454433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_3 : vtest56 162569280 64 8192 prec38_3=true := by decide +kernel
private theorem cert38_3 : Covers 162569280 163617856 :=
  covers_five 162569280 64 8192 prec38_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass38_3)

private theorem cert38 : Covers 159423552 163617856 := (covers_join cert38_0 (covers_join cert38_1 (covers_join cert38_2 cert38_3)))

private def prec39_0 : ℕ := 0x4654554364443554666556545545433553444335553445443553545335444444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_0 : vtest56 163617856 64 8192 prec39_0=true := by decide +kernel
private theorem cert39_0 : Covers 163617856 164666432 :=
  covers_five 163617856 64 8192 prec39_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass39_0)

private def prec39_1 : ℕ := 0x4444435457464454454463464444565435436544444e54445543343454336544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_1 : vtest56 164666432 64 8192 prec39_1=true := by decide +kernel
private theorem cert39_1 : Covers 164666432 165715008 :=
  covers_five 164666432 64 8192 prec39_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass39_1)

private def prec39_2 : ℕ := 0x45454445b4444383356446384356444454336654444435445353464443434543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_2 : vtest56 165715008 64 8192 prec39_2=true := by decide +kernel
private theorem cert39_2 : Covers 165715008 166763584 :=
  covers_five 165715008 64 8192 prec39_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass39_2)

private def prec39_3 : ℕ := 0x4443534445454464344453454635343435457444344443555534354745534355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_3 : vtest56 166763584 64 8192 prec39_3=true := by decide +kernel
private theorem cert39_3 : Covers 166763584 167812160 :=
  covers_five 166763584 64 8192 prec39_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass39_3)

private theorem cert39 : Covers 163617856 167812160 := (covers_join cert39_0 (covers_join cert39_1 (covers_join cert39_2 cert39_3)))

private def prec40_0 : ℕ := 0x5334554443543454454535673444556554455644335465444534436334434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_0 : vtest56 167812160 64 8192 prec40_0=true := by decide +kernel
private theorem cert40_0 : Covers 167812160 168860736 :=
  covers_five 167812160 64 8192 prec40_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass40_0)

private def prec40_1 : ℕ := 0x5445354645484445453574453334465534355543346554344648443456433435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_1 : vtest56 168860736 64 8192 prec40_1=true := by decide +kernel
private theorem cert40_1 : Covers 168860736 169909312 :=
  covers_five 168860736 64 8192 prec40_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass40_1)

private def prec40_2 : ℕ := 0x4444844434636444455435653555535545437453564344366544343345443544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_2 : vtest56 169909312 64 8192 prec40_2=true := by decide +kernel
private theorem cert40_2 : Covers 169909312 170957888 :=
  covers_five 169909312 64 8192 prec40_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass40_2)

private def prec40_3 : ℕ := 0x5565434544444664344343454534376654646353464743533544644544444553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_3 : vtest56 170957888 64 8192 prec40_3=true := by decide +kernel
private theorem cert40_3 : Covers 170957888 172006464 :=
  covers_five 170957888 64 8192 prec40_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass40_3)

private theorem cert40 : Covers 167812160 172006464 := (covers_join cert40_0 (covers_join cert40_1 (covers_join cert40_2 cert40_3)))

private def prec41_0 : ℕ := 0x4534333334633333644454443443355445564454444355443344464343543367
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_0 : vtest56 172006464 64 8192 prec41_0=true := by decide +kernel
private theorem cert41_0 : Covers 172006464 173055040 :=
  covers_five 172006464 64 8192 prec41_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass41_0)

private def prec41_1 : ℕ := 0x3444353534436436654344343745433464555346443355555653463445344545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_1 : vtest56 173055040 64 8192 prec41_1=true := by decide +kernel
private theorem cert41_1 : Covers 173055040 174103616 :=
  covers_five 173055040 64 8192 prec41_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass41_1)

private def prec41_2 : ℕ := 0x6544543434346343453345344546443346645463635344354344455345853344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_2 : vtest56 174103616 64 8192 prec41_2=true := by decide +kernel
private theorem cert41_2 : Covers 174103616 175152192 :=
  covers_five 174103616 64 8192 prec41_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass41_2)

private def prec41_3 : ℕ := 0x5443353355544464345343754434758434453533855453434633344446355335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_3 : vtest56 175152192 64 8192 prec41_3=true := by decide +kernel
private theorem cert41_3 : Covers 175152192 176200768 :=
  covers_five 175152192 64 8192 prec41_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass41_3)

private theorem cert41 : Covers 172006464 176200768 := (covers_join cert41_0 (covers_join cert41_1 (covers_join cert41_2 cert41_3)))

private def prec42_0 : ℕ := 0x3545335445444453455684553453356446654443533345453546333344484584
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_0 : vtest56 176200768 64 8192 prec42_0=true := by decide +kernel
private theorem cert42_0 : Covers 176200768 177249344 :=
  covers_five 176200768 64 8192 prec42_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass42_0)

private def prec42_1 : ℕ := 0x4553754544544354453335344443345564364633444465744435463654643433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_1 : vtest56 177249344 64 8192 prec42_1=true := by decide +kernel
private theorem cert42_1 : Covers 177249344 178297920 :=
  covers_five 177249344 64 8192 prec42_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass42_1)

private def prec42_2 : ℕ := 0x3446335354445535573433446533544554545453353474644475434655546454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_2 : vtest56 178297920 64 8192 prec42_2=true := by decide +kernel
private theorem cert42_2 : Covers 178297920 179346496 :=
  covers_five 178297920 64 8192 prec42_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass42_2)

private def prec42_3 : ℕ := 0x3443355544344473644544345545343344435434434534454434334448534543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_3 : vtest56 179346496 64 8192 prec42_3=true := by decide +kernel
private theorem cert42_3 : Covers 179346496 180395072 :=
  covers_five 179346496 64 8192 prec42_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass42_3)

private theorem cert42 : Covers 176200768 180395072 := (covers_join cert42_0 (covers_join cert42_1 (covers_join cert42_2 cert42_3)))

private def prec43_0 : ℕ := 0x4374543474454434345745556445436444544444455644555444545345554433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_0 : vtest56 180395072 64 8192 prec43_0=true := by decide +kernel
private theorem cert43_0 : Covers 180395072 181443648 :=
  covers_five 180395072 64 8192 prec43_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass43_0)

private def prec43_1 : ℕ := 0x4455654673444334444543333343633334585354344345635455344655335354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_1 : vtest56 181443648 64 8192 prec43_1=true := by decide +kernel
private theorem cert43_1 : Covers 181443648 182492224 :=
  covers_five 181443648 64 8192 prec43_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass43_1)

private def prec43_2 : ℕ := 0x4643444554463435534343635454435444343634453343544453455944443434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_2 : vtest56 182492224 64 8192 prec43_2=true := by decide +kernel
private theorem cert43_2 : Covers 182492224 183540800 :=
  covers_five 182492224 64 8192 prec43_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass43_2)

private def prec43_3 : ℕ := 0x4335544444445343354333455544444434354447544445344554486434634673
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_3 : vtest56 183540800 64 8192 prec43_3=true := by decide +kernel
private theorem cert43_3 : Covers 183540800 184589376 :=
  covers_five 183540800 64 8192 prec43_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass43_3)

private theorem cert43 : Covers 180395072 184589376 := (covers_join cert43_0 (covers_join cert43_1 (covers_join cert43_2 cert43_3)))

private def prec44_0 : ℕ := 0x4453643355644544443544445433535345643434546554355643536455464544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_0 : vtest56 184589376 64 8192 prec44_0=true := by decide +kernel
private theorem cert44_0 : Covers 184589376 185637952 :=
  covers_five 184589376 64 8192 prec44_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass44_0)

private def prec44_1 : ℕ := 0x3446544445454444454433454447635443455444484644356345344455755435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_1 : vtest56 185637952 64 8192 prec44_1=true := by decide +kernel
private theorem cert44_1 : Covers 185637952 186686528 :=
  covers_five 185637952 64 8192 prec44_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass44_1)

private def prec44_2 : ℕ := 0x4346435734644444343544343533543344733543334364454444448643454453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_2 : vtest56 186686528 64 8192 prec44_2=true := by decide +kernel
private theorem cert44_2 : Covers 186686528 187735104 :=
  covers_five 186686528 64 8192 prec44_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass44_2)

private def prec44_3 : ℕ := 0x6456436445453433554444363454454654344354434433345555455454544536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_3 : vtest56 187735104 64 8192 prec44_3=true := by decide +kernel
private theorem cert44_3 : Covers 187735104 188783680 :=
  covers_five 187735104 64 8192 prec44_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass44_3)

private theorem cert44 : Covers 184589376 188783680 := (covers_join cert44_0 (covers_join cert44_1 (covers_join cert44_2 cert44_3)))

private def prec45_0 : ℕ := 0x4434354355453337444445634643736345464546563533444554445354344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_0 : vtest56 188783680 64 8192 prec45_0=true := by decide +kernel
private theorem cert45_0 : Covers 188783680 189832256 :=
  covers_five 188783680 64 8192 prec45_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass45_0)

private def prec45_1 : ℕ := 0x4334454535345335444454435344745545654335553457543343533354533445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_1 : vtest56 189832256 64 8192 prec45_1=true := by decide +kernel
private theorem cert45_1 : Covers 189832256 190880832 :=
  covers_five 189832256 64 8192 prec45_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass45_1)

private def prec45_2 : ℕ := 0x3444743564444445454454454344334635456447634534455434546334454454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_2 : vtest56 190880832 64 8192 prec45_2=true := by decide +kernel
private theorem cert45_2 : Covers 190880832 191929408 :=
  covers_five 190880832 64 8192 prec45_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass45_2)

private def prec45_3 : ℕ := 0x4753554444543465444345446454335534435353534445646433446434563444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_3 : vtest56 191929408 64 8192 prec45_3=true := by decide +kernel
private theorem cert45_3 : Covers 191929408 192977984 :=
  covers_five 191929408 64 8192 prec45_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass45_3)

private theorem cert45 : Covers 188783680 192977984 := (covers_join cert45_0 (covers_join cert45_1 (covers_join cert45_2 cert45_3)))

private def prec46_0 : ℕ := 0x4355445346433443464444435443544564644533464333444544444533744453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_0 : vtest56 192977984 64 8192 prec46_0=true := by decide +kernel
private theorem cert46_0 : Covers 192977984 194026560 :=
  covers_five 192977984 64 8192 prec46_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass46_0)

private def prec46_1 : ℕ := 0x3355334353544544443656533554445333443535444354373333345443554344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_1 : vtest56 194026560 64 8192 prec46_1=true := by decide +kernel
private theorem cert46_1 : Covers 194026560 195075136 :=
  covers_five 194026560 64 8192 prec46_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass46_1)

private def prec46_2 : ℕ := 0x3454443344544364544435345345343563443446453344474354645434464533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_2 : vtest56 195075136 64 8192 prec46_2=true := by decide +kernel
private theorem cert46_2 : Covers 195075136 196123712 :=
  covers_five 195075136 64 8192 prec46_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass46_2)

private def prec46_3 : ℕ := 0x5343654534564544344454435644444655445734454544443635573643374444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_3 : vtest56 196123712 64 8192 prec46_3=true := by decide +kernel
private theorem cert46_3 : Covers 196123712 197172288 :=
  covers_five 196123712 64 8192 prec46_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass46_3)

private theorem cert46 : Covers 192977984 197172288 := (covers_join cert46_0 (covers_join cert46_1 (covers_join cert46_2 cert46_3)))

private def prec47_0 : ℕ := 0x6443447334444534454557435354333354654554535733534445343445545434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_0 : vtest56 197172288 64 8192 prec47_0=true := by decide +kernel
private theorem cert47_0 : Covers 197172288 198220864 :=
  covers_five 197172288 64 8192 prec47_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass47_0)

private def prec47_1 : ℕ := 0x7435454434434754564543465434344655455434355434453543534444383434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_1 : vtest56 198220864 64 8192 prec47_1=true := by decide +kernel
private theorem cert47_1 : Covers 198220864 199269440 :=
  covers_five 198220864 64 8192 prec47_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass47_1)

private def prec47_2 : ℕ := 0x5435344444545635446554533364433354443436564563443545544433348444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_2 : vtest56 199269440 64 8192 prec47_2=true := by decide +kernel
private theorem cert47_2 : Covers 199269440 200318016 :=
  covers_five 199269440 64 8192 prec47_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass47_2)

private def prec47_3 : ℕ := 0x5454444337564434444745545634353336546536454555443455434844463563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_3 : vtest56 200318016 64 8192 prec47_3=true := by decide +kernel
private theorem cert47_3 : Covers 200318016 201366592 :=
  covers_five 200318016 64 8192 prec47_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass47_3)

private theorem cert47 : Covers 197172288 201366592 := (covers_join cert47_0 (covers_join cert47_1 (covers_join cert47_2 cert47_3)))

private def prec48_0 : ℕ := 0x4834555545434553454334354344545454444455443544434444454345453435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_0 : vtest56 201366592 64 8192 prec48_0=true := by decide +kernel
private theorem cert48_0 : Covers 201366592 202415168 :=
  covers_five 201366592 64 8192 prec48_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass48_0)

private def prec48_1 : ℕ := 0x5444444545535344583533533544553454436365445344546456434333645543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_1 : vtest56 202415168 64 8192 prec48_1=true := by decide +kernel
private theorem cert48_1 : Covers 202415168 203463744 :=
  covers_five 202415168 64 8192 prec48_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass48_1)

private def prec48_2 : ℕ := 0x4443534653443545565655444447655334344337334444555433573343344744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_2 : vtest56 203463744 64 8192 prec48_2=true := by decide +kernel
private theorem cert48_2 : Covers 203463744 204512320 :=
  covers_five 203463744 64 8192 prec48_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass48_2)

private def prec48_3 : ℕ := 0x6557445555444556444655343433435334444456346344433454344353445446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_3 : vtest56 204512320 64 8192 prec48_3=true := by decide +kernel
private theorem cert48_3 : Covers 204512320 205560896 :=
  covers_five 204512320 64 8192 prec48_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass48_3)

private theorem cert48 : Covers 201366592 205560896 := (covers_join cert48_0 (covers_join cert48_1 (covers_join cert48_2 cert48_3)))

private def prec49_0 : ℕ := 0x4444355445544354935374354664344344346334465545435344543444434585
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_0 : vtest56 205560896 64 8192 prec49_0=true := by decide +kernel
private theorem cert49_0 : Covers 205560896 206609472 :=
  covers_five 205560896 64 8192 prec49_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass49_0)

private def prec49_1 : ℕ := 0x5334354365335455335363455554545543354534434355544546653534545365
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_1 : vtest56 206609472 64 8192 prec49_1=true := by decide +kernel
private theorem cert49_1 : Covers 206609472 207658048 :=
  covers_five 206609472 64 8192 prec49_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass49_1)

private def prec49_2 : ℕ := 0x4534334545544345544544443447845355354446434344333354443445363454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_2 : vtest56 207658048 64 8192 prec49_2=true := by decide +kernel
private theorem cert49_2 : Covers 207658048 208706624 :=
  covers_five 207658048 64 8192 prec49_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass49_2)

private def prec49_3 : ℕ := 0x3444443355354633545463546434435455344355654443443554443354554644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_3 : vtest56 208706624 64 8192 prec49_3=true := by decide +kernel
private theorem cert49_3 : Covers 208706624 209755200 :=
  covers_five 208706624 64 8192 prec49_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass49_3)

private theorem cert49 : Covers 205560896 209755200 := (covers_join cert49_0 (covers_join cert49_1 (covers_join cert49_2 cert49_3)))

private def prec50_0 : ℕ := 0x7344655344544553443345633443734345746436544535695736466445634645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_0 : vtest56 209755200 64 8192 prec50_0=true := by decide +kernel
private theorem cert50_0 : Covers 209755200 210803776 :=
  covers_five 209755200 64 8192 prec50_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass50_0)

private def prec50_1 : ℕ := 0x3363534445454555555643543555443445544445355354446453434443343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_1 : vtest56 210803776 64 8192 prec50_1=true := by decide +kernel
private theorem cert50_1 : Covers 210803776 211852352 :=
  covers_five 210803776 64 8192 prec50_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass50_1)

private def prec50_2 : ℕ := 0x4453554377643734445333444555543435444544345463434434733346536384
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_2 : vtest56 211852352 64 8192 prec50_2=true := by decide +kernel
private theorem cert50_2 : Covers 211852352 212900928 :=
  covers_five 211852352 64 8192 prec50_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass50_2)

private def prec50_3 : ℕ := 0x3346447444394444474563454444445446435495634444345536344443543343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_3 : vtest56 212900928 64 8192 prec50_3=true := by decide +kernel
private theorem cert50_3 : Covers 212900928 213949504 :=
  covers_five 212900928 64 8192 prec50_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass50_3)

private theorem cert50 : Covers 209755200 213949504 := (covers_join cert50_0 (covers_join cert50_1 (covers_join cert50_2 cert50_3)))

private def prec51_0 : ℕ := 0x3344444453335345655654446444655443434448834454654444435444654454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_0 : vtest56 213949504 64 8192 prec51_0=true := by decide +kernel
private theorem cert51_0 : Covers 213949504 214998080 :=
  covers_five 213949504 64 8192 prec51_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass51_0)

private def prec51_1 : ℕ := 0x35534536453353335464555334445455434454445454455b4433435435545534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_1 : vtest56 214998080 64 8192 prec51_1=true := by decide +kernel
private theorem cert51_1 : Covers 214998080 216046656 :=
  covers_five 214998080 64 8192 prec51_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass51_1)

private def prec51_2 : ℕ := 0x3335353443333544443445634534445434444443453543365343447534333546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_2 : vtest56 216046656 64 8192 prec51_2=true := by decide +kernel
private theorem cert51_2 : Covers 216046656 217095232 :=
  covers_five 216046656 64 8192 prec51_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass51_2)

private def prec51_3 : ℕ := 0x4434444443374654655445434445545337435345454575544344644344344453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_3 : vtest56 217095232 64 8192 prec51_3=true := by decide +kernel
private theorem cert51_3 : Covers 217095232 218143808 :=
  covers_five 217095232 64 8192 prec51_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass51_3)

private theorem cert51 : Covers 213949504 218143808 := (covers_join cert51_0 (covers_join cert51_1 (covers_join cert51_2 cert51_3)))

private def prec52_0 : ℕ := 0x4535565444354544543464655455446433463463543356446546434354456834
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_0 : vtest56 218143808 64 8192 prec52_0=true := by decide +kernel
private theorem cert52_0 : Covers 218143808 219192384 :=
  covers_five 218143808 64 8192 prec52_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass52_0)

private def prec52_1 : ℕ := 0x5434547555554365535443543444645435353435545544573345555574543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_1 : vtest56 219192384 64 8192 prec52_1=true := by decide +kernel
private theorem cert52_1 : Covers 219192384 220240960 :=
  covers_five 219192384 64 8192 prec52_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass52_1)

private def prec52_2 : ℕ := 0x4564566333654534445446444454544365334474433443443445565463354534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_2 : vtest56 220240960 64 8192 prec52_2=true := by decide +kernel
private theorem cert52_2 : Covers 220240960 221289536 :=
  covers_five 220240960 64 8192 prec52_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass52_2)

private def prec52_3 : ℕ := 0x6345444544444544445544334455577443435454543454533444334446554333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_3 : vtest56 221289536 64 8192 prec52_3=true := by decide +kernel
private theorem cert52_3 : Covers 221289536 222338112 :=
  covers_five 221289536 64 8192 prec52_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass52_3)

private theorem cert52 : Covers 218143808 222338112 := (covers_join cert52_0 (covers_join cert52_1 (covers_join cert52_2 cert52_3)))

private def prec53_0 : ℕ := 0x5444537345465348545444444363433443334545574463434333445344463444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_0 : vtest56 222338112 64 8192 prec53_0=true := by decide +kernel
private theorem cert53_0 : Covers 222338112 223386688 :=
  covers_five 222338112 64 8192 prec53_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass53_0)

private def prec53_1 : ℕ := 0x5344564344444543544444434434544444585734443543343445464345333445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_1 : vtest56 223386688 64 8192 prec53_1=true := by decide +kernel
private theorem cert53_1 : Covers 223386688 224435264 :=
  covers_five 223386688 64 8192 prec53_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass53_1)

private def prec53_2 : ℕ := 0x3435555344737444355363543343455343444444435343446445634434753446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_2 : vtest56 224435264 64 8192 prec53_2=true := by decide +kernel
private theorem cert53_2 : Covers 224435264 225483840 :=
  covers_five 224435264 64 8192 prec53_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass53_2)

private def prec53_3 : ℕ := 0x4534544433343943455434445354455435534434546334643443353434443544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_3 : vtest56 225483840 64 8192 prec53_3=true := by decide +kernel
private theorem cert53_3 : Covers 225483840 226532416 :=
  covers_five 225483840 64 8192 prec53_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass53_3)

private theorem cert53 : Covers 222338112 226532416 := (covers_join cert53_0 (covers_join cert53_1 (covers_join cert53_2 cert53_3)))

private def prec54_0 : ℕ := 0x5343455454544434334353346349547454453554333554555543445444554544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_0 : vtest56 226532416 64 8192 prec54_0=true := by decide +kernel
private theorem cert54_0 : Covers 226532416 227580992 :=
  covers_five 226532416 64 8192 prec54_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass54_0)

private def prec54_1 : ℕ := 0x5453443645445335734644345345444455455545355433464343544643444544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_1 : vtest56 227580992 64 8192 prec54_1=true := by decide +kernel
private theorem cert54_1 : Covers 227580992 228629568 :=
  covers_five 227580992 64 8192 prec54_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass54_1)

private def prec54_2 : ℕ := 0x7534536444545544444446636733444553443455343346644553433433433544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_2 : vtest56 228629568 64 8192 prec54_2=true := by decide +kernel
private theorem cert54_2 : Covers 228629568 229678144 :=
  covers_five 228629568 64 8192 prec54_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass54_2)

private def prec54_3 : ℕ := 0x5434574648333543343435335456344444543544544467443334844746444344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_3 : vtest56 229678144 64 8192 prec54_3=true := by decide +kernel
private theorem cert54_3 : Covers 229678144 230726720 :=
  covers_five 229678144 64 8192 prec54_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass54_3)

private theorem cert54 : Covers 226532416 230726720 := (covers_join cert54_0 (covers_join cert54_1 (covers_join cert54_2 cert54_3)))

private def prec55_0 : ℕ := 0x3344534535634544554456535547335553633334454344444854684536544555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_0 : vtest56 230726720 64 8192 prec55_0=true := by decide +kernel
private theorem cert55_0 : Covers 230726720 231775296 :=
  covers_five 230726720 64 8192 prec55_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass55_0)

private def prec55_1 : ℕ := 0x6433546544354533446735446445443454455344343435343445654654635444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_1 : vtest56 231775296 64 8192 prec55_1=true := by decide +kernel
private theorem cert55_1 : Covers 231775296 232823872 :=
  covers_five 231775296 64 8192 prec55_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass55_1)

private def prec55_2 : ℕ := 0x4345435443454947655455535445345545344435343445464474444333345454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_2 : vtest56 232823872 64 8192 prec55_2=true := by decide +kernel
private theorem cert55_2 : Covers 232823872 233872448 :=
  covers_five 232823872 64 8192 prec55_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass55_2)

private def prec55_3 : ℕ := 0x4554536365544433443453463444554336335453344445543343435434343443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_3 : vtest56 233872448 64 8192 prec55_3=true := by decide +kernel
private theorem cert55_3 : Covers 233872448 234921024 :=
  covers_five 233872448 64 8192 prec55_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass55_3)

private theorem cert55 : Covers 230726720 234921024 := (covers_join cert55_0 (covers_join cert55_1 (covers_join cert55_2 cert55_3)))

private def prec56_0 : ℕ := 0x7544445344335344343544545443355346355544454443444544444544545446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_0 : vtest56 234921024 64 8192 prec56_0=true := by decide +kernel
private theorem cert56_0 : Covers 234921024 235969600 :=
  covers_five 234921024 64 8192 prec56_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass56_0)

private def prec56_1 : ℕ := 0x5334644434544556455444334765354345454544454446435445334344335445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_1 : vtest56 235969600 64 8192 prec56_1=true := by decide +kernel
private theorem cert56_1 : Covers 235969600 237018176 :=
  covers_five 235969600 64 8192 prec56_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass56_1)

private def prec56_2 : ℕ := 0x3444345343564473335544554364545534454546556334463553734454334654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_2 : vtest56 237018176 64 8192 prec56_2=true := by decide +kernel
private theorem cert56_2 : Covers 237018176 238066752 :=
  covers_five 237018176 64 8192 prec56_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass56_2)

private def prec56_3 : ℕ := 0x4476544354355455534433446334454445455544334445543543544535444354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_3 : vtest56 238066752 64 8192 prec56_3=true := by decide +kernel
private theorem cert56_3 : Covers 238066752 239115328 :=
  covers_five 238066752 64 8192 prec56_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass56_3)

private theorem cert56 : Covers 234921024 239115328 := (covers_join cert56_0 (covers_join cert56_1 (covers_join cert56_2 cert56_3)))

private def prec57_0 : ℕ := 0x5533444454545564444574344544535344344434464344535534645444555533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_0 : vtest56 239115328 64 8192 prec57_0=true := by decide +kernel
private theorem cert57_0 : Covers 239115328 240163904 :=
  covers_five 239115328 64 8192 prec57_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass57_0)

private def prec57_1 : ℕ := 0x4355544553544447535434646443444446563444664556446444453444835444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_1 : vtest56 240163904 64 8192 prec57_1=true := by decide +kernel
private theorem cert57_1 : Covers 240163904 241212480 :=
  covers_five 240163904 64 8192 prec57_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass57_1)

private def prec57_2 : ℕ := 0x5444355443446543844455655535444535333556334455433533434353456437
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_2 : vtest56 241212480 64 8192 prec57_2=true := by decide +kernel
private theorem cert57_2 : Covers 241212480 242261056 :=
  covers_five 241212480 64 8192 prec57_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass57_2)

private def prec57_3 : ℕ := 0x4366444534334446443453634363354434544453444443374335345445543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_3 : vtest56 242261056 64 8192 prec57_3=true := by decide +kernel
private theorem cert57_3 : Covers 242261056 243309632 :=
  covers_five 242261056 64 8192 prec57_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass57_3)

private theorem cert57 : Covers 239115328 243309632 := (covers_join cert57_0 (covers_join cert57_1 (covers_join cert57_2 cert57_3)))

private def prec58_0 : ℕ := 0x4554433634333354435446343353484343435354456434546454554555544654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_0 : vtest56 243309632 64 8192 prec58_0=true := by decide +kernel
private theorem cert58_0 : Covers 243309632 244358208 :=
  covers_five 243309632 64 8192 prec58_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass58_0)

private def prec58_1 : ℕ := 0x454544373843554454444444443454435446466543554334334344334765546a
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_1 : vtest56 244358208 64 8192 prec58_1=true := by decide +kernel
private theorem cert58_1 : Covers 244358208 245406784 :=
  covers_five 244358208 64 8192 prec58_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass58_1)

private def prec58_2 : ℕ := 0x4444543433343464443654434337744567545354435344475546366544443543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_2 : vtest56 245406784 64 8192 prec58_2=true := by decide +kernel
private theorem cert58_2 : Covers 245406784 246455360 :=
  covers_five 245406784 64 8192 prec58_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass58_2)

private def prec58_3 : ℕ := 0x5455354434546445535554453445754355434534344434654453433334433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_3 : vtest56 246455360 64 8192 prec58_3=true := by decide +kernel
private theorem cert58_3 : Covers 246455360 247503936 :=
  covers_five 246455360 64 8192 prec58_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass58_3)

private theorem cert58 : Covers 243309632 247503936 := (covers_join cert58_0 (covers_join cert58_1 (covers_join cert58_2 cert58_3)))

private def prec59_0 : ℕ := 0x6545334434635334343456334354363445554443455433354753443565446437
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_0 : vtest56 247503936 64 8192 prec59_0=true := by decide +kernel
private theorem cert59_0 : Covers 247503936 248552512 :=
  covers_five 247503936 64 8192 prec59_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass59_0)

private def prec59_1 : ℕ := 0x3644448343534445835555336454435634333644454344463545355658434335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_1 : vtest56 248552512 64 8192 prec59_1=true := by decide +kernel
private theorem cert59_1 : Covers 248552512 249601088 :=
  covers_five 248552512 64 8192 prec59_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass59_1)

private def prec59_2 : ℕ := 0x4445434547333335444544444453363454445474466435433535354444547333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_2 : vtest56 249601088 64 8192 prec59_2=true := by decide +kernel
private theorem cert59_2 : Covers 249601088 250649664 :=
  covers_five 249601088 64 8192 prec59_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass59_2)

private def prec59_3 : ℕ := 0x3464633445444464545453454444443656463468445464443544544344536643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_3 : vtest56 250649664 64 8192 prec59_3=true := by decide +kernel
private theorem cert59_3 : Covers 250649664 251698240 :=
  covers_five 250649664 64 8192 prec59_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass59_3)

private theorem cert59 : Covers 247503936 251698240 := (covers_join cert59_0 (covers_join cert59_1 (covers_join cert59_2 cert59_3)))

private def prec60_0 : ℕ := 0x4454343334443353444443444546454435345744454443543444334454485454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_0 : vtest56 251698240 64 8192 prec60_0=true := by decide +kernel
private theorem cert60_0 : Covers 251698240 252746816 :=
  covers_five 251698240 64 8192 prec60_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass60_0)

private def prec60_1 : ℕ := 0x4445453444434535448446633448535434435463444444554357645354434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_1 : vtest56 252746816 64 8192 prec60_1=true := by decide +kernel
private theorem cert60_1 : Covers 252746816 253795392 :=
  covers_five 252746816 64 8192 prec60_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass60_1)

private def prec60_2 : ℕ := 0x8336645544435643455533334435446635334444343446547363354364363443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_2 : vtest56 253795392 64 8192 prec60_2=true := by decide +kernel
private theorem cert60_2 : Covers 253795392 254843968 :=
  covers_five 253795392 64 8192 prec60_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass60_2)

private def prec60_3 : ℕ := 0x3544343635355444343554345444434533654454444445475443343443565355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_3 : vtest56 254843968 64 8192 prec60_3=true := by decide +kernel
private theorem cert60_3 : Covers 254843968 255892544 :=
  covers_five 254843968 64 8192 prec60_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass60_3)

private theorem cert60 : Covers 251698240 255892544 := (covers_join cert60_0 (covers_join cert60_1 (covers_join cert60_2 cert60_3)))

private def prec61_0 : ℕ := 0x4555654566644484543434653554354643744354347363553454454544443443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_0 : vtest56 255892544 64 8192 prec61_0=true := by decide +kernel
private theorem cert61_0 : Covers 255892544 256941120 :=
  covers_five 255892544 64 8192 prec61_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass61_0)

private def prec61_1 : ℕ := 0x5343545353446354445334445443455443444453455344354557435653443354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_1 : vtest56 256941120 64 8192 prec61_1=true := by decide +kernel
private theorem cert61_1 : Covers 256941120 257989696 :=
  covers_five 256941120 64 8192 prec61_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass61_1)

private def prec61_2 : ℕ := 0x4563344465454443353544555754656587345453544445563446454455345354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_2 : vtest56 257989696 64 8192 prec61_2=true := by decide +kernel
private theorem cert61_2 : Covers 257989696 259038272 :=
  covers_five 257989696 64 8192 prec61_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass61_2)

private def prec61_3 : ℕ := 0x4345455635454553444655454444444455334475546543346455553483344565
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_3 : vtest56 259038272 64 8192 prec61_3=true := by decide +kernel
private theorem cert61_3 : Covers 259038272 260086848 :=
  covers_five 259038272 64 8192 prec61_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass61_3)

private theorem cert61 : Covers 255892544 260086848 := (covers_join cert61_0 (covers_join cert61_1 (covers_join cert61_2 cert61_3)))

private def prec62_0 : ℕ := 0x5364344444456444434445754454373534354453343346446454445534435554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_0 : vtest56 260086848 64 8192 prec62_0=true := by decide +kernel
private theorem cert62_0 : Covers 260086848 261135424 :=
  covers_five 260086848 64 8192 prec62_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass62_0)

private def prec62_1 : ℕ := 0x3455345355543354333374344455448564354556334436334545454453544556
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_1 : vtest56 261135424 64 8192 prec62_1=true := by decide +kernel
private theorem cert62_1 : Covers 261135424 262184000 :=
  covers_five 261135424 64 8192 prec62_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass62_1)

private def prec62_2 : ℕ := 0x6594445443544554333343445535543456593334643445485434343566464536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_2 : vtest56 262184000 64 8192 prec62_2=true := by decide +kernel
private theorem cert62_2 : Covers 262184000 263232576 :=
  covers_five 262184000 64 8192 prec62_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass62_2)

private def prec62_3 : ℕ := 0x4554544443684574444655545347534443444445434544545433445443556544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_3 : vtest56 263232576 64 8192 prec62_3=true := by decide +kernel
private theorem cert62_3 : Covers 263232576 264281152 :=
  covers_five 263232576 64 8192 prec62_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass62_3)

private theorem cert62 : Covers 260086848 264281152 := (covers_join cert62_0 (covers_join cert62_1 (covers_join cert62_2 cert62_3)))

private def prec63_0 : ℕ := 0x4434543455563344447664454343543534343353345345344456434446555569
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_0 : vtest56 264281152 64 8192 prec63_0=true := by decide +kernel
private theorem cert63_0 : Covers 264281152 265329728 :=
  covers_five 264281152 64 8192 prec63_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass63_0)

private def prec63_1 : ℕ := 0x4655433445444445343433334434564733455463334554464344444633444535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_1 : vtest56 265329728 64 8192 prec63_1=true := by decide +kernel
private theorem cert63_1 : Covers 265329728 266378304 :=
  covers_five 265329728 64 8192 prec63_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass63_1)

private def prec63_2 : ℕ := 0x3444335534554353345334366345334534556544333555534643554553564444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_2 : vtest56 266378304 64 8192 prec63_2=true := by decide +kernel
private theorem cert63_2 : Covers 266378304 267426880 :=
  covers_five 266378304 64 8192 prec63_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass63_2)

private def prec63_3 : ℕ := 0x3443534464445446434433443534465543443344435553334434445443444433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_3 : vtest56 267426880 64 8192 prec63_3=true := by decide +kernel
private theorem cert63_3 : Covers 267426880 268475456 :=
  covers_five 267426880 64 8192 prec63_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass63_3)

private theorem cert63 : Covers 264281152 268475456 := (covers_join cert63_0 (covers_join cert63_1 (covers_join cert63_2 cert63_3)))

private def prec64_0 : ℕ := 0x3634647353844354375546546443566354535454374433444464534646433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_0 : vtest56 268475456 64 8192 prec64_0=true := by decide +kernel
private theorem cert64_0 : Covers 268475456 269524032 :=
  covers_five 268475456 64 8192 prec64_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass64_0)

private def prec64_1 : ℕ := 0x4466463455553353554553544363455636544333336444453453464375434543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_1 : vtest56 269524032 64 8192 prec64_1=true := by decide +kernel
private theorem cert64_1 : Covers 269524032 270572608 :=
  covers_five 269524032 64 8192 prec64_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass64_1)

private def prec64_2 : ℕ := 0x4444334545755467363654544454455543654347535645544554543345554355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_2 : vtest56 270572608 64 8192 prec64_2=true := by decide +kernel
private theorem cert64_2 : Covers 270572608 271621184 :=
  covers_five 270572608 64 8192 prec64_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass64_2)

private def prec64_3 : ℕ := 0x6733564435444543464575454443445334565544344454344453544457454335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_3 : vtest56 271621184 64 8192 prec64_3=true := by decide +kernel
private theorem cert64_3 : Covers 271621184 272669760 :=
  covers_five 271621184 64 8192 prec64_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass64_3)

private theorem cert64 : Covers 268475456 272669760 := (covers_join cert64_0 (covers_join cert64_1 (covers_join cert64_2 cert64_3)))

private def prec65_0 : ℕ := 0x3544354534455534534445444433334344546544335476435443544646664444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_0 : vtest56 272669760 64 8192 prec65_0=true := by decide +kernel
private theorem cert65_0 : Covers 272669760 273718336 :=
  covers_five 272669760 64 8192 prec65_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass65_0)

private def prec65_1 : ℕ := 0x5435336544564444555656344444464643444445453463445445555344545446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_1 : vtest56 273718336 64 8192 prec65_1=true := by decide +kernel
private theorem cert65_1 : Covers 273718336 274766912 :=
  covers_five 273718336 64 8192 prec65_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass65_1)

private def prec65_2 : ℕ := 0x4475443543445444334644643364353385343643434443345544434537534444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_2 : vtest56 274766912 64 8192 prec65_2=true := by decide +kernel
private theorem cert65_2 : Covers 274766912 275815488 :=
  covers_five 274766912 64 8192 prec65_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass65_2)

private def prec65_3 : ℕ := 0x3455345444745443767343445746355446345344534534464443435334453543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_3 : vtest56 275815488 64 8192 prec65_3=true := by decide +kernel
private theorem cert65_3 : Covers 275815488 276864064 :=
  covers_five 275815488 64 8192 prec65_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass65_3)

private theorem cert65 : Covers 272669760 276864064 := (covers_join cert65_0 (covers_join cert65_1 (covers_join cert65_2 cert65_3)))

private def prec66_0 : ℕ := 0x4455635454544454444544333456567534366468454354535555544443444333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_0 : vtest56 276864064 64 8192 prec66_0=true := by decide +kernel
private theorem cert66_0 : Covers 276864064 277912640 :=
  covers_five 276864064 64 8192 prec66_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass66_0)

private def prec66_1 : ℕ := 0x6636544543344353334634434453734446449445465535444344544444443455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_1 : vtest56 277912640 64 8192 prec66_1=true := by decide +kernel
private theorem cert66_1 : Covers 277912640 278961216 :=
  covers_five 277912640 64 8192 prec66_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass66_1)

private def prec66_2 : ℕ := 0x544444433455345434833a584337454564654343334433544343353345343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_2 : vtest56 278961216 64 8192 prec66_2=true := by decide +kernel
private theorem cert66_2 : Covers 278961216 280009792 :=
  covers_five 278961216 64 8192 prec66_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass66_2)

private def prec66_3 : ℕ := 0x4553446333345434344553355357443643454464544644435434644353343557
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_3 : vtest56 280009792 64 8192 prec66_3=true := by decide +kernel
private theorem cert66_3 : Covers 280009792 281058368 :=
  covers_five 280009792 64 8192 prec66_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass66_3)

private theorem cert66 : Covers 276864064 281058368 := (covers_join cert66_0 (covers_join cert66_1 (covers_join cert66_2 cert66_3)))

private def prec67_0 : ℕ := 0x4353544445334455537355343464355553334455454474344754444345375344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_0 : vtest56 281058368 64 8192 prec67_0=true := by decide +kernel
private theorem cert67_0 : Covers 281058368 282106944 :=
  covers_five 281058368 64 8192 prec67_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass67_0)

private def prec67_1 : ℕ := 0x4345343644344457336553455444464334343534444433445644345443444555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_1 : vtest56 282106944 64 8192 prec67_1=true := by decide +kernel
private theorem cert67_1 : Covers 282106944 283155520 :=
  covers_five 282106944 64 8192 prec67_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass67_1)

private def prec67_2 : ℕ := 0x5354545537864444346454464436334434544364456454574455454346454354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_2 : vtest56 283155520 64 8192 prec67_2=true := by decide +kernel
private theorem cert67_2 : Covers 283155520 284204096 :=
  covers_five 283155520 64 8192 prec67_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass67_2)

private def prec67_3 : ℕ := 0x5645433364434353633543564344554543445454563554446344453354545454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_3 : vtest56 284204096 64 8192 prec67_3=true := by decide +kernel
private theorem cert67_3 : Covers 284204096 285252672 :=
  covers_five 284204096 64 8192 prec67_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass67_3)

private theorem cert67 : Covers 281058368 285252672 := (covers_join cert67_0 (covers_join cert67_1 (covers_join cert67_2 cert67_3)))

private def prec68_0 : ℕ := 0x3454334443644a54554444448544459355445533433555533644536455433454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_0 : vtest56 285252672 64 8192 prec68_0=true := by decide +kernel
private theorem cert68_0 : Covers 285252672 286301248 :=
  covers_five 285252672 64 8192 prec68_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass68_0)

private def prec68_1 : ℕ := 0x4535355454455444334446343443434633545533443434334445445355343443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_1 : vtest56 286301248 64 8192 prec68_1=true := by decide +kernel
private theorem cert68_1 : Covers 286301248 287349824 :=
  covers_five 286301248 64 8192 prec68_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass68_1)

private def prec68_2 : ℕ := 0x6635433744574463556453334454343455534434434445535444445344464454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_2 : vtest56 287349824 64 8192 prec68_2=true := by decide +kernel
private theorem cert68_2 : Covers 287349824 288398400 :=
  covers_five 287349824 64 8192 prec68_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass68_2)

private def prec68_3 : ℕ := 0x3356547346344343534534468343445444567436644344556545334444355454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_3 : vtest56 288398400 64 8192 prec68_3=true := by decide +kernel
private theorem cert68_3 : Covers 288398400 289446976 :=
  covers_five 288398400 64 8192 prec68_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass68_3)

private theorem cert68 : Covers 285252672 289446976 := (covers_join cert68_0 (covers_join cert68_1 (covers_join cert68_2 cert68_3)))

private def prec69_0 : ℕ := 0x4534435444444433434444435344434334644648463334554343344455543334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_0 : vtest56 289446976 64 8192 prec69_0=true := by decide +kernel
private theorem cert69_0 : Covers 289446976 290495552 :=
  covers_five 289446976 64 8192 prec69_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass69_0)

private def prec69_1 : ℕ := 0x4344475343456446444345444554444343474663455345457435543344545444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_1 : vtest56 290495552 64 8192 prec69_1=true := by decide +kernel
private theorem cert69_1 : Covers 290495552 291544128 :=
  covers_five 290495552 64 8192 prec69_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass69_1)

private def prec69_2 : ℕ := 0x4447453965444355433343434555443555334635444434463645644444464374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_2 : vtest56 291544128 64 8192 prec69_2=true := by decide +kernel
private theorem cert69_2 : Covers 291544128 292592704 :=
  covers_five 291544128 64 8192 prec69_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass69_2)

private def prec69_3 : ℕ := 0x4664633644454435435544444545364434343633354644453443444544435345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_3 : vtest56 292592704 64 8192 prec69_3=true := by decide +kernel
private theorem cert69_3 : Covers 292592704 293641280 :=
  covers_five 292592704 64 8192 prec69_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass69_3)

private theorem cert69 : Covers 289446976 293641280 := (covers_join cert69_0 (covers_join cert69_1 (covers_join cert69_2 cert69_3)))

private def prec70_0 : ℕ := 0x3345433344465536545464344445445444334446435466444435445446358444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_0 : vtest56 293641280 64 8192 prec70_0=true := by decide +kernel
private theorem cert70_0 : Covers 293641280 294689856 :=
  covers_five 293641280 64 8192 prec70_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass70_0)

private def prec70_1 : ℕ := 0x5535445544444454344545354343443355646645544367445433444464433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_1 : vtest56 294689856 64 8192 prec70_1=true := by decide +kernel
private theorem cert70_1 : Covers 294689856 295738432 :=
  covers_five 294689856 64 8192 prec70_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass70_1)

private def prec70_2 : ℕ := 0x4333834454354463446444643444543446364335434443443545343743543755
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_2 : vtest56 295738432 64 8192 prec70_2=true := by decide +kernel
private theorem cert70_2 : Covers 295738432 296787008 :=
  covers_five 295738432 64 8192 prec70_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass70_2)

private def prec70_3 : ℕ := 0x5335544555454544457435454545557434333545473544484455443444443455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_3 : vtest56 296787008 64 8192 prec70_3=true := by decide +kernel
private theorem cert70_3 : Covers 296787008 297835584 :=
  covers_five 296787008 64 8192 prec70_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass70_3)

private theorem cert70 : Covers 293641280 297835584 := (covers_join cert70_0 (covers_join cert70_1 (covers_join cert70_2 cert70_3)))

private def prec71_0 : ℕ := 0x3454434454455543543436355554544545443347744363543563445533536433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_0 : vtest56 297835584 64 8192 prec71_0=true := by decide +kernel
private theorem cert71_0 : Covers 297835584 298884160 :=
  covers_five 297835584 64 8192 prec71_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass71_0)

private def prec71_1 : ℕ := 0x5344434433444465346543544455554554434344456654435554635333334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_1 : vtest56 298884160 64 8192 prec71_1=true := by decide +kernel
private theorem cert71_1 : Covers 298884160 299932736 :=
  covers_five 298884160 64 8192 prec71_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass71_1)

private def prec71_2 : ℕ := 0x5834443443344333434646344443663444445736644443464443435335454433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_2 : vtest56 299932736 64 8192 prec71_2=true := by decide +kernel
private theorem cert71_2 : Covers 299932736 300981312 :=
  covers_five 299932736 64 8192 prec71_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass71_2)

private def prec71_3 : ℕ := 0x4448456435458543443344545534755645544536554553534434454363544345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_3 : vtest56 300981312 64 8192 prec71_3=true := by decide +kernel
private theorem cert71_3 : Covers 300981312 302029888 :=
  covers_five 300981312 64 8192 prec71_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass71_3)

private theorem cert71 : Covers 297835584 302029888 := (covers_join cert71_0 (covers_join cert71_1 (covers_join cert71_2 cert71_3)))

private def prec72_0 : ℕ := 0x4343544353364454535544556644444345364453336546365344343364435345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_0 : vtest56 302029888 64 8192 prec72_0=true := by decide +kernel
private theorem cert72_0 : Covers 302029888 303078464 :=
  covers_five 302029888 64 8192 prec72_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass72_0)

private def prec72_1 : ℕ := 0x4354335455434645344444543563635333355454444434554434455434454663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_1 : vtest56 303078464 64 8192 prec72_1=true := by decide +kernel
private theorem cert72_1 : Covers 303078464 304127040 :=
  covers_five 303078464 64 8192 prec72_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass72_1)

private def prec72_2 : ℕ := 0x5434643545544734454544463336454344447535356335534645443334334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_2 : vtest56 304127040 64 8192 prec72_2=true := by decide +kernel
private theorem cert72_2 : Covers 304127040 305175616 :=
  covers_five 304127040 64 8192 prec72_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass72_2)

private def prec72_3 : ℕ := 0x5343435454334456444543435444536444445443444634344344544354553443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_3 : vtest56 305175616 64 8192 prec72_3=true := by decide +kernel
private theorem cert72_3 : Covers 305175616 306224192 :=
  covers_five 305175616 64 8192 prec72_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass72_3)

private theorem cert72 : Covers 302029888 306224192 := (covers_join cert72_0 (covers_join cert72_1 (covers_join cert72_2 cert72_3)))

private def prec73_0 : ℕ := 0x3434453364443343645543734444454444454346333634534466763344436435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_0 : vtest56 306224192 64 8192 prec73_0=true := by decide +kernel
private theorem cert73_0 : Covers 306224192 307272768 :=
  covers_five 306224192 64 8192 prec73_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass73_0)

private def prec73_1 : ℕ := 0x6444344354344454635347457464334665665544564435454643553433574346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_1 : vtest56 307272768 64 8192 prec73_1=true := by decide +kernel
private theorem cert73_1 : Covers 307272768 308321344 :=
  covers_five 307272768 64 8192 prec73_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass73_1)

private def prec73_2 : ℕ := 0x5444544544446443355744544544544465534556545544543443533445446354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_2 : vtest56 308321344 64 8192 prec73_2=true := by decide +kernel
private theorem cert73_2 : Covers 308321344 309369920 :=
  covers_five 308321344 64 8192 prec73_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass73_2)

private def prec73_3 : ℕ := 0x3435455333344634346445645363334433533546443435465364345454645445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_3 : vtest56 309369920 64 8192 prec73_3=true := by decide +kernel
private theorem cert73_3 : Covers 309369920 310418496 :=
  covers_five 309369920 64 8192 prec73_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass73_3)

private theorem cert73 : Covers 306224192 310418496 := (covers_join cert73_0 (covers_join cert73_1 (covers_join cert73_2 cert73_3)))

private def prec74_0 : ℕ := 0x5433435454443444554555433734444454344474344444464363444345445544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_0 : vtest56 310418496 64 8192 prec74_0=true := by decide +kernel
private theorem cert74_0 : Covers 310418496 311467072 :=
  covers_five 310418496 64 8192 prec74_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass74_0)

private def prec74_1 : ℕ := 0x4445344465443344373544654533344464364463444544485354334455543435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_1 : vtest56 311467072 64 8192 prec74_1=true := by decide +kernel
private theorem cert74_1 : Covers 311467072 312515648 :=
  covers_five 311467072 64 8192 prec74_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass74_1)

private def prec74_2 : ℕ := 0x6446454355343453343534344534634659555435454434534553335533453343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_2 : vtest56 312515648 64 8192 prec74_2=true := by decide +kernel
private theorem cert74_2 : Covers 312515648 313564224 :=
  covers_five 312515648 64 8192 prec74_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass74_2)

private def prec74_3 : ℕ := 0x3354636435454434845644554444353454433473533563454363446454445435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_3 : vtest56 313564224 64 8192 prec74_3=true := by decide +kernel
private theorem cert74_3 : Covers 313564224 314612800 :=
  covers_five 313564224 64 8192 prec74_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass74_3)

private theorem cert74 : Covers 310418496 314612800 := (covers_join cert74_0 (covers_join cert74_1 (covers_join cert74_2 cert74_3)))

private def prec75_0 : ℕ := 0x5346335434544434454566555544454373444433534446445435554535543445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_0 : vtest56 314612800 64 8192 prec75_0=true := by decide +kernel
private theorem cert75_0 : Covers 314612800 315661376 :=
  covers_five 314612800 64 8192 prec75_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass75_0)

private def prec75_1 : ℕ := 0x4475643755434555364535335434433455544555454445454344653435554434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_1 : vtest56 315661376 64 8192 prec75_1=true := by decide +kernel
private theorem cert75_1 : Covers 315661376 316709952 :=
  covers_five 315661376 64 8192 prec75_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass75_1)

private def prec75_2 : ℕ := 0x5343434544443544443543454553333634443544444334544543545455435355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_2 : vtest56 316709952 64 8192 prec75_2=true := by decide +kernel
private theorem cert75_2 : Covers 316709952 317758528 :=
  covers_five 316709952 64 8192 prec75_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass75_2)

private def prec75_3 : ℕ := 0x4736543475333455365454545654345334455444445444545435464363444343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_3 : vtest56 317758528 64 8192 prec75_3=true := by decide +kernel
private theorem cert75_3 : Covers 317758528 318807104 :=
  covers_five 317758528 64 8192 prec75_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass75_3)

private theorem cert75 : Covers 314612800 318807104 := (covers_join cert75_0 (covers_join cert75_1 (covers_join cert75_2 cert75_3)))

private def prec76_0 : ℕ := 0x5465873544535344535475334445453356345344744443354546655444344544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_0 : vtest56 318807104 64 8192 prec76_0=true := by decide +kernel
private theorem cert76_0 : Covers 318807104 319855680 :=
  covers_five 318807104 64 8192 prec76_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass76_0)

private def prec76_1 : ℕ := 0x5464433454745446446574445443664533343444454534343445545554444444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_1 : vtest56 319855680 64 8192 prec76_1=true := by decide +kernel
private theorem cert76_1 : Covers 319855680 320904256 :=
  covers_five 319855680 64 8192 prec76_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass76_1)

private def prec76_2 : ℕ := 0x5347354435334353345544545553463334374535355443443554356444444443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_2 : vtest56 320904256 64 8192 prec76_2=true := by decide +kernel
private theorem cert76_2 : Covers 320904256 321952832 :=
  covers_five 320904256 64 8192 prec76_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass76_2)

private def prec76_3 : ℕ := 0x4434454343466454754444345433445543463475443345354455443353546345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_3 : vtest56 321952832 64 8192 prec76_3=true := by decide +kernel
private theorem cert76_3 : Covers 321952832 323001408 :=
  covers_five 321952832 64 8192 prec76_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass76_3)

private theorem cert76 : Covers 318807104 323001408 := (covers_join cert76_0 (covers_join cert76_1 (covers_join cert76_2 cert76_3)))

private def prec77_0 : ℕ := 0x4554694544555346434446644446444463643455335563454435445454344354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_0 : vtest56 323001408 64 8192 prec77_0=true := by decide +kernel
private theorem cert77_0 : Covers 323001408 324049984 :=
  covers_five 323001408 64 8192 prec77_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass77_0)

private def prec77_1 : ℕ := 0x4356644434646655445554344564333436835334645534543484543334537444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_1 : vtest56 324049984 64 8192 prec77_1=true := by decide +kernel
private theorem cert77_1 : Covers 324049984 325098560 :=
  covers_five 324049984 64 8192 prec77_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass77_1)

private def prec77_2 : ℕ := 0x3434536344544554646453444545657444453365355764455535344443453366
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_2 : vtest56 325098560 64 8192 prec77_2=true := by decide +kernel
private theorem cert77_2 : Covers 325098560 326147136 :=
  covers_five 325098560 64 8192 prec77_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass77_2)

private def prec77_3 : ℕ := 0x4364554443544443744434647465444356556755464434345544545443455354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_3 : vtest56 326147136 64 8192 prec77_3=true := by decide +kernel
private theorem cert77_3 : Covers 326147136 327195712 :=
  covers_five 326147136 64 8192 prec77_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass77_3)

private theorem cert77 : Covers 323001408 327195712 := (covers_join cert77_0 (covers_join cert77_1 (covers_join cert77_2 cert77_3)))

private def prec78_0 : ℕ := 0x4464444345336345434463445464455353347545743464444543345355533544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_0 : vtest56 327195712 64 8192 prec78_0=true := by decide +kernel
private theorem cert78_0 : Covers 327195712 328244288 :=
  covers_five 327195712 64 8192 prec78_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass78_0)

private def prec78_1 : ℕ := 0x4354653533474444545544443463334459345444534654446463535444735443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_1 : vtest56 328244288 64 8192 prec78_1=true := by decide +kernel
private theorem cert78_1 : Covers 328244288 329292864 :=
  covers_five 328244288 64 8192 prec78_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass78_1)

private def prec78_2 : ℕ := 0x3353744434444674354946345445443645445434444344354455454335347444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_2 : vtest56 329292864 64 8192 prec78_2=true := by decide +kernel
private theorem cert78_2 : Covers 329292864 330341440 :=
  covers_five 329292864 64 8192 prec78_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass78_2)

private def prec78_3 : ℕ := 0x5443444443445434444445433345534543434445763548533344335344343338
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_3 : vtest56 330341440 64 8192 prec78_3=true := by decide +kernel
private theorem cert78_3 : Covers 330341440 331390016 :=
  covers_five 330341440 64 8192 prec78_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass78_3)

private theorem cert78 : Covers 327195712 331390016 := (covers_join cert78_0 (covers_join cert78_1 (covers_join cert78_2 cert78_3)))

private def prec79_0 : ℕ := 0x4343646445464453344455444443554334444543563544353634454436555443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_0 : vtest56 331390016 64 8192 prec79_0=true := by decide +kernel
private theorem cert79_0 : Covers 331390016 332438592 :=
  covers_five 331390016 64 8192 prec79_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass79_0)

private def prec79_1 : ℕ := 0x5537344354346345433434466534345465435544643453445453644655334353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_1 : vtest56 332438592 64 8192 prec79_1=true := by decide +kernel
private theorem cert79_1 : Covers 332438592 333487168 :=
  covers_five 332438592 64 8192 prec79_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass79_1)

private def prec79_2 : ℕ := 0x4434434335457554345434345545556454434443434474444764454453564545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_2 : vtest56 333487168 64 8192 prec79_2=true := by decide +kernel
private theorem cert79_2 : Covers 333487168 334535744 :=
  covers_five 333487168 64 8192 prec79_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass79_2)

private def prec79_3 : ℕ := 0x4354344553445463534534554345543446376664444643444534665443436445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_3 : vtest56 334535744 64 8192 prec79_3=true := by decide +kernel
private theorem cert79_3 : Covers 334535744 335584320 :=
  covers_five 334535744 64 8192 prec79_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass79_3)

private theorem cert79 : Covers 331390016 335584320 := (covers_join cert79_0 (covers_join cert79_1 (covers_join cert79_2 cert79_3)))

private def prec80_0 : ℕ := 0x7444453454544556454336634345443454444444533534353443443544474556
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_0 : vtest56 335584320 64 8192 prec80_0=true := by decide +kernel
private theorem cert80_0 : Covers 335584320 336632896 :=
  covers_five 335584320 64 8192 prec80_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass80_0)

private def prec80_1 : ℕ := 0x3664353545465534344534443356534557454763354464546454434364344345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_1 : vtest56 336632896 64 8192 prec80_1=true := by decide +kernel
private theorem cert80_1 : Covers 336632896 337681472 :=
  covers_five 336632896 64 8192 prec80_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass80_1)

private def prec80_2 : ℕ := 0x4564545535345435554654445345355445447334344544445493443666435753
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_2 : vtest56 337681472 64 8192 prec80_2=true := by decide +kernel
private theorem cert80_2 : Covers 337681472 338730048 :=
  covers_five 337681472 64 8192 prec80_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass80_2)

private def prec80_3 : ℕ := 0x6435545446443445553545346354444443544443463443535733453446544333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_3 : vtest56 338730048 64 8192 prec80_3=true := by decide +kernel
private theorem cert80_3 : Covers 338730048 339778624 :=
  covers_five 338730048 64 8192 prec80_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass80_3)

private theorem cert80 : Covers 335584320 339778624 := (covers_join cert80_0 (covers_join cert80_1 (covers_join cert80_2 cert80_3)))

private def prec81_0 : ℕ := 0x3443335434543444434533545446654746445644336553555348634345537445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_0 : vtest56 339778624 64 8192 prec81_0=true := by decide +kernel
private theorem cert81_0 : Covers 339778624 340827200 :=
  covers_five 339778624 64 8192 prec81_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass81_0)

private def prec81_1 : ℕ := 0x5444445454444634333476454343445645343474644644464435364444544344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_1 : vtest56 340827200 64 8192 prec81_1=true := by decide +kernel
private theorem cert81_1 : Covers 340827200 341875776 :=
  covers_five 340827200 64 8192 prec81_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass81_1)

private def prec81_2 : ℕ := 0x5436444544544455653446555664454344553543444444444745343334744464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_2 : vtest56 341875776 64 8192 prec81_2=true := by decide +kernel
private theorem cert81_2 : Covers 341875776 342924352 :=
  covers_five 341875776 64 8192 prec81_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass81_2)

private def prec81_3 : ℕ := 0x4445354434434453446444343454444333537444434453936463344555543634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_3 : vtest56 342924352 64 8192 prec81_3=true := by decide +kernel
private theorem cert81_3 : Covers 342924352 343972928 :=
  covers_five 342924352 64 8192 prec81_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass81_3)

private theorem cert81 : Covers 339778624 343972928 := (covers_join cert81_0 (covers_join cert81_1 (covers_join cert81_2 cert81_3)))

private def prec82_0 : ℕ := 0x4744444333554545357544335333444644354434443544365544434343564445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_0 : vtest56 343972928 64 8192 prec82_0=true := by decide +kernel
private theorem cert82_0 : Covers 343972928 345021504 :=
  covers_five 343972928 64 8192 prec82_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass82_0)

private def prec82_1 : ℕ := 0x5344336746443555354433553445445734444475634543445444363445554444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_1 : vtest56 345021504 64 8192 prec82_1=true := by decide +kernel
private theorem cert82_1 : Covers 345021504 346070080 :=
  covers_five 345021504 64 8192 prec82_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass82_1)

private def prec82_2 : ℕ := 0x4344444444434535444463453555354344444436654544444443455564453555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_2 : vtest56 346070080 64 8192 prec82_2=true := by decide +kernel
private theorem cert82_2 : Covers 346070080 347118656 :=
  covers_five 346070080 64 8192 prec82_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass82_2)

private def prec82_3 : ℕ := 0x4454444444454444335444543554334444456435345545565444484644533533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_3 : vtest56 347118656 64 8192 prec82_3=true := by decide +kernel
private theorem cert82_3 : Covers 347118656 348167232 :=
  covers_five 347118656 64 8192 prec82_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass82_3)

private theorem cert82 : Covers 343972928 348167232 := (covers_join cert82_0 (covers_join cert82_1 (covers_join cert82_2 cert82_3)))

private def prec83_0 : ℕ := 0x6448455444544455444455437543445444535445454444455453644446354355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_0 : vtest56 348167232 64 8192 prec83_0=true := by decide +kernel
private theorem cert83_0 : Covers 348167232 349215808 :=
  covers_five 348167232 64 8192 prec83_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass83_0)

private def prec83_1 : ℕ := 0x3444634556444665433435454375445444336635443543444574453575544333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_1 : vtest56 349215808 64 8192 prec83_1=true := by decide +kernel
private theorem cert83_1 : Covers 349215808 350264384 :=
  covers_five 349215808 64 8192 prec83_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass83_1)

private def prec83_2 : ℕ := 0x4375556475334343434444643433544555455445345535634454453544533344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_2 : vtest56 350264384 64 8192 prec83_2=true := by decide +kernel
private theorem cert83_2 : Covers 350264384 351312960 :=
  covers_five 350264384 64 8192 prec83_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass83_2)

private def prec83_3 : ℕ := 0x4435443545454443454443633356545553345543344854483444544456346744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_3 : vtest56 351312960 64 8192 prec83_3=true := by decide +kernel
private theorem cert83_3 : Covers 351312960 352361536 :=
  covers_five 351312960 64 8192 prec83_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass83_3)

private theorem cert83 : Covers 348167232 352361536 := (covers_join cert83_0 (covers_join cert83_1 (covers_join cert83_2 cert83_3)))

private def prec84_0 : ℕ := 0x5344353434335447546446344444364446454654555544844343443354534544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_0 : vtest56 352361536 64 8192 prec84_0=true := by decide +kernel
private theorem cert84_0 : Covers 352361536 353410112 :=
  covers_five 352361536 64 8192 prec84_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass84_0)

private def prec84_1 : ℕ := 0x4333544345444443444543434445445343345436454435445344554544547755
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_1 : vtest56 353410112 64 8192 prec84_1=true := by decide +kernel
private theorem cert84_1 : Covers 353410112 354458688 :=
  covers_five 353410112 64 8192 prec84_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass84_1)

private def prec84_2 : ℕ := 0x7336544434643354444453344645a34544545454354544654644443466444435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_2 : vtest56 354458688 64 8192 prec84_2=true := by decide +kernel
private theorem cert84_2 : Covers 354458688 355507264 :=
  covers_five 354458688 64 8192 prec84_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass84_2)

private def prec84_3 : ℕ := 0x3645584444645565643434455434464464544447444444354433445443344554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_3 : vtest56 355507264 64 8192 prec84_3=true := by decide +kernel
private theorem cert84_3 : Covers 355507264 356555840 :=
  covers_five 355507264 64 8192 prec84_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass84_3)

private theorem cert84 : Covers 352361536 356555840 := (covers_join cert84_0 (covers_join cert84_1 (covers_join cert84_2 cert84_3)))

private def prec85_0 : ℕ := 0x3344344445344445334343465544354543444535445546444575535434546443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_0 : vtest56 356555840 64 8192 prec85_0=true := by decide +kernel
private theorem cert85_0 : Covers 356555840 357604416 :=
  covers_five 356555840 64 8192 prec85_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass85_0)

private def prec85_1 : ℕ := 0x3544433453453654545443643653444443554367564556345535444334534444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_1 : vtest56 357604416 64 8192 prec85_1=true := by decide +kernel
private theorem cert85_1 : Covers 357604416 358652992 :=
  covers_five 357604416 64 8192 prec85_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass85_1)

private def prec85_2 : ℕ := 0x6734564375435444445545444543444333433674556444443534353444344554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_2 : vtest56 358652992 64 8192 prec85_2=true := by decide +kernel
private theorem cert85_2 : Covers 358652992 359701568 :=
  covers_five 358652992 64 8192 prec85_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass85_2)

private def prec85_3 : ℕ := 0x4544443436445334343334445554444546453544443456543345545555435353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_3 : vtest56 359701568 64 8192 prec85_3=true := by decide +kernel
private theorem cert85_3 : Covers 359701568 360750144 :=
  covers_five 359701568 64 8192 prec85_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass85_3)

private theorem cert85 : Covers 356555840 360750144 := (covers_join cert85_0 (covers_join cert85_1 (covers_join cert85_2 cert85_3)))

private def prec86_0 : ℕ := 0x3454644533454343544454434434534536356573454553464443536435664434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_0 : vtest56 360750144 64 8192 prec86_0=true := by decide +kernel
private theorem cert86_0 : Covers 360750144 361798720 :=
  covers_five 360750144 64 8192 prec86_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass86_0)

private def prec86_1 : ℕ := 0x3345535644444475634333433653757454554554543445434463334346443565
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_1 : vtest56 361798720 64 8192 prec86_1=true := by decide +kernel
private theorem cert86_1 : Covers 361798720 362847296 :=
  covers_five 361798720 64 8192 prec86_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass86_1)

private def prec86_2 : ℕ := 0x3333643533566455464564356344635544463354353553444433444436445454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_2 : vtest56 362847296 64 8192 prec86_2=true := by decide +kernel
private theorem cert86_2 : Covers 362847296 363895872 :=
  covers_five 362847296 64 8192 prec86_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass86_2)

private def prec86_3 : ℕ := 0x5443456443467544443354343444454543438443444434444433446335334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_3 : vtest56 363895872 64 8192 prec86_3=true := by decide +kernel
private theorem cert86_3 : Covers 363895872 364944448 :=
  covers_five 363895872 64 8192 prec86_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass86_3)

private theorem cert86 : Covers 360750144 364944448 := (covers_join cert86_0 (covers_join cert86_1 (covers_join cert86_2 cert86_3)))

private def prec87_0 : ℕ := 0x4544444454445443444443454643348643544334453345355354754567445353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_0 : vtest56 364944448 64 8192 prec87_0=true := by decide +kernel
private theorem cert87_0 : Covers 364944448 365993024 :=
  covers_five 364944448 64 8192 prec87_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass87_0)

private def prec87_1 : ℕ := 0x5444433535543544454435553445435634444545353465464353553454534455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_1 : vtest56 365993024 64 8192 prec87_1=true := by decide +kernel
private theorem cert87_1 : Covers 365993024 367041600 :=
  covers_five 365993024 64 8192 prec87_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass87_1)

private def prec87_2 : ℕ := 0x4443454455354454444435444345435443454443434433443455448534355564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_2 : vtest56 367041600 64 8192 prec87_2=true := by decide +kernel
private theorem cert87_2 : Covers 367041600 368090176 :=
  covers_five 367041600 64 8192 prec87_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass87_2)

private def prec87_3 : ℕ := 0x3343644437434343743435364473454544433464375343346434434554655444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_3 : vtest56 368090176 64 8192 prec87_3=true := by decide +kernel
private theorem cert87_3 : Covers 368090176 369138752 :=
  covers_five 368090176 64 8192 prec87_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass87_3)

private theorem cert87 : Covers 364944448 369138752 := (covers_join cert87_0 (covers_join cert87_1 (covers_join cert87_2 cert87_3)))

private def prec88_0 : ℕ := 0x5533344435444344455444356333434453563445443455544343463555454546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_0 : vtest56 369138752 64 8192 prec88_0=true := by decide +kernel
private theorem cert88_0 : Covers 369138752 370187328 :=
  covers_five 369138752 64 8192 prec88_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass88_0)

private def prec88_1 : ℕ := 0x4445533354436544545434445444334534454454455345474464454433354445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_1 : vtest56 370187328 64 8192 prec88_1=true := by decide +kernel
private theorem cert88_1 : Covers 370187328 371235904 :=
  covers_five 370187328 64 8192 prec88_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass88_1)

private def prec88_2 : ℕ := 0x3755335434666555334554344343647443434434443343333436476544535454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_2 : vtest56 371235904 64 8192 prec88_2=true := by decide +kernel
private theorem cert88_2 : Covers 371235904 372284480 :=
  covers_five 371235904 64 8192 prec88_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass88_2)

private def prec88_3 : ℕ := 0x5466446445647754445444334444535464344635644545743464443356543533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_3 : vtest56 372284480 64 8192 prec88_3=true := by decide +kernel
private theorem cert88_3 : Covers 372284480 373333056 :=
  covers_five 372284480 64 8192 prec88_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass88_3)

private theorem cert88 : Covers 369138752 373333056 := (covers_join cert88_0 (covers_join cert88_1 (covers_join cert88_2 cert88_3)))

private def prec89_0 : ℕ := 0x4564536655456464546434336453446335443444543454346345354354633454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_0 : vtest56 373333056 64 8192 prec89_0=true := by decide +kernel
private theorem cert89_0 : Covers 373333056 374381632 :=
  covers_five 373333056 64 8192 prec89_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass89_0)

private def prec89_1 : ℕ := 0x4434447345866434444447534534344444444343444434555436564544544454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_1 : vtest56 374381632 64 8192 prec89_1=true := by decide +kernel
private theorem cert89_1 : Covers 374381632 375430208 :=
  covers_five 374381632 64 8192 prec89_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass89_1)

private def prec89_2 : ℕ := 0x4534564454354443575354333543358455535333474443333353334443833545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_2 : vtest56 375430208 64 8192 prec89_2=true := by decide +kernel
private theorem cert89_2 : Covers 375430208 376478784 :=
  covers_five 375430208 64 8192 prec89_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass89_2)

private def prec89_3 : ℕ := 0x3574545446543556346633334436353454453474579434463434535454534444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_3 : vtest56 376478784 64 8192 prec89_3=true := by decide +kernel
private theorem cert89_3 : Covers 376478784 377527360 :=
  covers_five 376478784 64 8192 prec89_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass89_3)

private theorem cert89 : Covers 373333056 377527360 := (covers_join cert89_0 (covers_join cert89_1 (covers_join cert89_2 cert89_3)))

private def prec90_0 : ℕ := 0x4533335554333536543444335456344344484645685374353335434343443455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_0 : vtest56 377527360 64 8192 prec90_0=true := by decide +kernel
private theorem cert90_0 : Covers 377527360 378575936 :=
  covers_five 377527360 64 8192 prec90_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass90_0)

private def prec90_1 : ℕ := 0x5343435354434453443574434435443445675556633553444433455365444366
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_1 : vtest56 378575936 64 8192 prec90_1=true := by decide +kernel
private theorem cert90_1 : Covers 378575936 379624512 :=
  covers_five 378575936 64 8192 prec90_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass90_1)

private def prec90_2 : ℕ := 0x5464544b44444744345434744455433545534435335545643434556645635354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_2 : vtest56 379624512 64 8192 prec90_2=true := by decide +kernel
private theorem cert90_2 : Covers 379624512 380673088 :=
  covers_five 379624512 64 8192 prec90_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass90_2)

private def prec90_3 : ℕ := 0x3344344347544655565444535354465634343347545444433456345445344534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_3 : vtest56 380673088 64 8192 prec90_3=true := by decide +kernel
private theorem cert90_3 : Covers 380673088 381721664 :=
  covers_five 380673088 64 8192 prec90_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass90_3)

private theorem cert90 : Covers 377527360 381721664 := (covers_join cert90_0 (covers_join cert90_1 (covers_join cert90_2 cert90_3)))

private def prec91_0 : ℕ := 0x3445334334435444434644434533454443345353363433455544434365454536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_0 : vtest56 381721664 64 8192 prec91_0=true := by decide +kernel
private theorem cert91_0 : Covers 381721664 382770240 :=
  covers_five 381721664 64 8192 prec91_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass91_0)

private def prec91_1 : ℕ := 0x4643846664544446444443444345545644349455544453535454453644553434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_1 : vtest56 382770240 64 8192 prec91_1=true := by decide +kernel
private theorem cert91_1 : Covers 382770240 383818816 :=
  covers_five 382770240 64 8192 prec91_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass91_1)

private def prec91_2 : ℕ := 0x3644554445465434556335553645444334543544445433444348543533476633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_2 : vtest56 383818816 64 8192 prec91_2=true := by decide +kernel
private theorem cert91_2 : Covers 383818816 384867392 :=
  covers_five 383818816 64 8192 prec91_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass91_2)

private def prec91_3 : ℕ := 0x5344455353554654666564644443544734644345344534543453645585434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_3 : vtest56 384867392 64 8192 prec91_3=true := by decide +kernel
private theorem cert91_3 : Covers 384867392 385915968 :=
  covers_five 384867392 64 8192 prec91_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass91_3)

private theorem cert91 : Covers 381721664 385915968 := (covers_join cert91_0 (covers_join cert91_1 (covers_join cert91_2 cert91_3)))

private def prec92_0 : ℕ := 0x4434445544345343443364545434344444534447456545354453535444435434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_0 : vtest56 385915968 64 8192 prec92_0=true := by decide +kernel
private theorem cert92_0 : Covers 385915968 386964544 :=
  covers_five 385915968 64 8192 prec92_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass92_0)

private def prec92_1 : ℕ := 0x4434743354444436344434544433445445785444543353375443533344345463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_1 : vtest56 386964544 64 8192 prec92_1=true := by decide +kernel
private theorem cert92_1 : Covers 386964544 388013120 :=
  covers_five 386964544 64 8192 prec92_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass92_1)

private def prec92_2 : ℕ := 0x3445644356545443564364333555436346446435455435454364533444444534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_2 : vtest56 388013120 64 8192 prec92_2=true := by decide +kernel
private theorem cert92_2 : Covers 388013120 389061696 :=
  covers_five 388013120 64 8192 prec92_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass92_2)

private def prec92_3 : ℕ := 0x4445536554345454344543563544443436444454556653544444434443446455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_3 : vtest56 389061696 64 8192 prec92_3=true := by decide +kernel
private theorem cert92_3 : Covers 389061696 390110272 :=
  covers_five 389061696 64 8192 prec92_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass92_3)

private theorem cert92 : Covers 385915968 390110272 := (covers_join cert92_0 (covers_join cert92_1 (covers_join cert92_2 cert92_3)))

private def prec93_0 : ℕ := 0x3553344644447444434644436344453436453444764534545354544443433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_0 : vtest56 390110272 64 8192 prec93_0=true := by decide +kernel
private theorem cert93_0 : Covers 390110272 391158848 :=
  covers_five 390110272 64 8192 prec93_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass93_0)

private def prec93_1 : ℕ := 0x5543576445755583453545555543456466674443446433856443533554576544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_1 : vtest56 391158848 64 8192 prec93_1=true := by decide +kernel
private theorem cert93_1 : Covers 391158848 392207424 :=
  covers_five 391158848 64 8192 prec93_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass93_1)

private def prec93_2 : ℕ := 0x4435543553654733334544446444344555345433434435474644443574857444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_2 : vtest56 392207424 64 8192 prec93_2=true := by decide +kernel
private theorem cert93_2 : Covers 392207424 393256000 :=
  covers_five 392207424 64 8192 prec93_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass93_2)

private def prec93_3 : ℕ := 0x3443443544436334473654456545435344443443344533446649363454365553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_3 : vtest56 393256000 64 8192 prec93_3=true := by decide +kernel
private theorem cert93_3 : Covers 393256000 394304576 :=
  covers_five 393256000 64 8192 prec93_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass93_3)

private theorem cert93 : Covers 390110272 394304576 := (covers_join cert93_0 (covers_join cert93_1 (covers_join cert93_2 cert93_3)))

private def prec94_0 : ℕ := 0x6444443644434464455343565453543445564434355344435544455343634344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_0 : vtest56 394304576 64 8192 prec94_0=true := by decide +kernel
private theorem cert94_0 : Covers 394304576 395353152 :=
  covers_five 394304576 64 8192 prec94_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass94_0)

private def prec94_1 : ℕ := 0x4534434448434444554345436445444565454555447454374653434454344554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_1 : vtest56 395353152 64 8192 prec94_1=true := by decide +kernel
private theorem cert94_1 : Covers 395353152 396401728 :=
  covers_five 395353152 64 8192 prec94_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass94_1)

private def prec94_2 : ℕ := 0x4444345543455343345373843545543455334556644363844765367535555555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_2 : vtest56 396401728 64 8192 prec94_2=true := by decide +kernel
private theorem cert94_2 : Covers 396401728 397450304 :=
  covers_five 396401728 64 8192 prec94_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass94_2)

private def prec94_3 : ℕ := 0x4644454563653634446545435534335456535433344564573554565464343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_3 : vtest56 397450304 64 8192 prec94_3=true := by decide +kernel
private theorem cert94_3 : Covers 397450304 398498880 :=
  covers_five 397450304 64 8192 prec94_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass94_3)

private theorem cert94 : Covers 394304576 398498880 := (covers_join cert94_0 (covers_join cert94_1 (covers_join cert94_2 cert94_3)))

private def prec95_0 : ℕ := 0x544653443573545744b454556444344565453534344545443545444544337445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_0 : vtest56 398498880 64 8192 prec95_0=true := by decide +kernel
private theorem cert95_0 : Covers 398498880 399547456 :=
  covers_five 398498880 64 8192 prec95_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass95_0)

private def prec95_1 : ℕ := 0x4544444443533444434444644543443653366845435445544454455574546353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_1 : vtest56 399547456 64 8192 prec95_1=true := by decide +kernel
private theorem cert95_1 : Covers 399547456 400596032 :=
  covers_five 399547456 64 8192 prec95_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass95_1)

private def prec95_2 : ℕ := 0x5533456464554734345445545543434365496575533644363345653655454354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_2 : vtest56 400596032 64 8192 prec95_2=true := by decide +kernel
private theorem cert95_2 : Covers 400596032 401644608 :=
  covers_five 400596032 64 8192 prec95_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass95_2)

private def prec95_3 : ℕ := 0x4545745544375534433643353444344466674345434665456543456474545454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_3 : vtest56 401644608 64 8192 prec95_3=true := by decide +kernel
private theorem cert95_3 : Covers 401644608 402693184 :=
  covers_five 401644608 64 8192 prec95_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass95_3)

private theorem cert95 : Covers 398498880 402693184 := (covers_join cert95_0 (covers_join cert95_1 (covers_join cert95_2 cert95_3)))

private def prec96_0 : ℕ := 0x7344434344443544454553444443464434463663433345454445355564547454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_0 : vtest56 402693184 64 8192 prec96_0=true := by decide +kernel
private theorem cert96_0 : Covers 402693184 403741760 :=
  covers_five 402693184 64 8192 prec96_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass96_0)

private def prec96_1 : ℕ := 0x4444335464445544455544444435634453635344443344334544436353344364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_1 : vtest56 403741760 64 8192 prec96_1=true := by decide +kernel
private theorem cert96_1 : Covers 403741760 404790336 :=
  covers_five 403741760 64 8192 prec96_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass96_1)

private def prec96_2 : ℕ := 0x4544465336434445335447574643553533334444455533466444444434344434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_2 : vtest56 404790336 64 8192 prec96_2=true := by decide +kernel
private theorem cert96_2 : Covers 404790336 405838912 :=
  covers_five 404790336 64 8192 prec96_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass96_2)

private def prec96_3 : ℕ := 0x5434353367433553478344364537345454454543334444544344544454444433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_3 : vtest56 405838912 64 8192 prec96_3=true := by decide +kernel
private theorem cert96_3 : Covers 405838912 406887488 :=
  covers_five 405838912 64 8192 prec96_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass96_3)

private theorem cert96 : Covers 402693184 406887488 := (covers_join cert96_0 (covers_join cert96_1 (covers_join cert96_2 cert96_3)))

private def prec97_0 : ℕ := 0x4344557544445354355645444443354443443435444444656434634434544444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_0 : vtest56 406887488 64 8192 prec97_0=true := by decide +kernel
private theorem cert97_0 : Covers 406887488 407936064 :=
  covers_five 406887488 64 8192 prec97_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass97_0)

private def prec97_1 : ℕ := 0x63434353634445564444433454466344645365435454344744454344643636a5
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_1 : vtest56 407936064 64 8192 prec97_1=true := by decide +kernel
private theorem cert97_1 : Covers 407936064 408984640 :=
  covers_five 407936064 64 8192 prec97_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass97_1)

private def prec97_2 : ℕ := 0x4565448457544335534443453534533544645553846353454446433544334534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_2 : vtest56 408984640 64 8192 prec97_2=true := by decide +kernel
private theorem cert97_2 : Covers 408984640 410033216 :=
  covers_five 408984640 64 8192 prec97_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass97_2)

private def prec97_3 : ℕ := 0x3343446333434353454645334335346433445434534353644637653555543745
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_3 : vtest56 410033216 64 8192 prec97_3=true := by decide +kernel
private theorem cert97_3 : Covers 410033216 411081792 :=
  covers_five 410033216 64 8192 prec97_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass97_3)

private theorem cert97 : Covers 406887488 411081792 := (covers_join cert97_0 (covers_join cert97_1 (covers_join cert97_2 cert97_3)))

private def prec98_0 : ℕ := 0x3346464456435455533534444334453343545336443354444454444543543754
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_0 : vtest56 411081792 64 8192 prec98_0=true := by decide +kernel
private theorem cert98_0 : Covers 411081792 412130368 :=
  covers_five 411081792 64 8192 prec98_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass98_0)

private def prec98_1 : ℕ := 0x5333443344554644553345443734434555344345453445553345354644445453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_1 : vtest56 412130368 64 8192 prec98_1=true := by decide +kernel
private theorem cert98_1 : Covers 412130368 413178944 :=
  covers_five 412130368 64 8192 prec98_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass98_1)

private def prec98_2 : ℕ := 0x443344345345444434454b444536446433443463554434545435434455856757
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_2 : vtest56 413178944 64 8192 prec98_2=true := by decide +kernel
private theorem cert98_2 : Covers 413178944 414227520 :=
  covers_five 413178944 64 8192 prec98_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass98_2)

private def prec98_3 : ℕ := 0x3454555444555445453644444345454464434453544463433547444634544355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_3 : vtest56 414227520 64 8192 prec98_3=true := by decide +kernel
private theorem cert98_3 : Covers 414227520 415276096 :=
  covers_five 414227520 64 8192 prec98_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass98_3)

private theorem cert98 : Covers 411081792 415276096 := (covers_join cert98_0 (covers_join cert98_1 (covers_join cert98_2 cert98_3)))

private def prec99_0 : ℕ := 0x3655454533334343544343435534445445643546343463545443445664355445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_0 : vtest56 415276096 64 8192 prec99_0=true := by decide +kernel
private theorem cert99_0 : Covers 415276096 416324672 :=
  covers_five 415276096 64 8192 prec99_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass99_0)

private def prec99_1 : ℕ := 0x3345455355447465554434545433455645436334433454636534554635633464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_1 : vtest56 416324672 64 8192 prec99_1=true := by decide +kernel
private theorem cert99_1 : Covers 416324672 417373248 :=
  covers_five 416324672 64 8192 prec99_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass99_1)

private def prec99_2 : ℕ := 0x4344335434456544346456344434544434345533367434354335544444354464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_2 : vtest56 417373248 64 8192 prec99_2=true := by decide +kernel
private theorem cert99_2 : Covers 417373248 418421824 :=
  covers_five 417373248 64 8192 prec99_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass99_2)

private def prec99_3 : ℕ := 0x4356344536544444446443353444544544355344475347443335443444543754
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_3 : vtest56 418421824 64 8192 prec99_3=true := by decide +kernel
private theorem cert99_3 : Covers 418421824 419470400 :=
  covers_five 418421824 64 8192 prec99_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass99_3)

private theorem cert99 : Covers 415276096 419470400 := (covers_join cert99_0 (covers_join cert99_1 (covers_join cert99_2 cert99_3)))

private def prec100_0 : ℕ := 0x4354463545456434345567446356543445534354639435533645454664343445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_0 : vtest56 419470400 64 8192 prec100_0=true := by decide +kernel
private theorem cert100_0 : Covers 419470400 420518976 :=
  covers_five 419470400 64 8192 prec100_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass100_0)

private def prec100_1 : ℕ := 0x3353364434464347334444454445565548443556454455434333355444447455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_1 : vtest56 420518976 64 8192 prec100_1=true := by decide +kernel
private theorem cert100_1 : Covers 420518976 421567552 :=
  covers_five 420518976 64 8192 prec100_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass100_1)

private def prec100_2 : ℕ := 0x5554434544544443544334534534444463433545435563534346533446635446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_2 : vtest56 421567552 64 8192 prec100_2=true := by decide +kernel
private theorem cert100_2 : Covers 421567552 422616128 :=
  covers_five 421567552 64 8192 prec100_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass100_2)

private def prec100_3 : ℕ := 0x4434444455545353353434745334454355534443444544643543643454444335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_3 : vtest56 422616128 64 8192 prec100_3=true := by decide +kernel
private theorem cert100_3 : Covers 422616128 423664704 :=
  covers_five 422616128 64 8192 prec100_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass100_3)

private theorem cert100 : Covers 419470400 423664704 := (covers_join cert100_0 (covers_join cert100_1 (covers_join cert100_2 cert100_3)))

private def prec101_0 : ℕ := 0x5334544643434364333534433534344433537534554553535436543344356543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_0 : vtest56 423664704 64 8192 prec101_0=true := by decide +kernel
private theorem cert101_0 : Covers 423664704 424713280 :=
  covers_five 423664704 64 8192 prec101_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass101_0)

private def prec101_1 : ℕ := 0x436365543544453454335433335365554434346447b444445433454464435444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_1 : vtest56 424713280 64 8192 prec101_1=true := by decide +kernel
private theorem cert101_1 : Covers 424713280 425761856 :=
  covers_five 424713280 64 8192 prec101_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass101_1)

private def prec101_2 : ℕ := 0x4444433545446544344534674443444434553344664444544366574446344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_2 : vtest56 425761856 64 8192 prec101_2=true := by decide +kernel
private theorem cert101_2 : Covers 425761856 426810432 :=
  covers_five 425761856 64 8192 prec101_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass101_2)

private def prec101_3 : ℕ := 0x4454653434445534345544445335454454446544444435547444543337633455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_3 : vtest56 426810432 64 8192 prec101_3=true := by decide +kernel
private theorem cert101_3 : Covers 426810432 427859008 :=
  covers_five 426810432 64 8192 prec101_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass101_3)

private theorem cert101 : Covers 423664704 427859008 := (covers_join cert101_0 (covers_join cert101_1 (covers_join cert101_2 cert101_3)))

private def prec102_0 : ℕ := 0x4533543853344534344464455433345454554463434435645455445444544454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_0 : vtest56 427859008 64 8192 prec102_0=true := by decide +kernel
private theorem cert102_0 : Covers 427859008 428907584 :=
  covers_five 427859008 64 8192 prec102_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass102_0)

private def prec102_1 : ℕ := 0x4554333444453445353446445335343644435545445754344445645566363444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_1 : vtest56 428907584 64 8192 prec102_1=true := by decide +kernel
private theorem cert102_1 : Covers 428907584 429956160 :=
  covers_five 428907584 64 8192 prec102_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass102_1)

private def prec102_2 : ℕ := 0x4653443463444544445354437556454553533555333444944444344443455447
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_2 : vtest56 429956160 64 8192 prec102_2=true := by decide +kernel
private theorem cert102_2 : Covers 429956160 431004736 :=
  covers_five 429956160 64 8192 prec102_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass102_2)

private def prec102_3 : ℕ := 0x4434454466353373446553343447564434644544435345455444545443345335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_3 : vtest56 431004736 64 8192 prec102_3=true := by decide +kernel
private theorem cert102_3 : Covers 431004736 432053312 :=
  covers_five 431004736 64 8192 prec102_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass102_3)

private theorem cert102 : Covers 427859008 432053312 := (covers_join cert102_0 (covers_join cert102_1 (covers_join cert102_2 cert102_3)))

private def prec103_0 : ℕ := 0x6734555433533553544545455544434644354653443533343345436446535356
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_0 : vtest56 432053312 64 8192 prec103_0=true := by decide +kernel
private theorem cert103_0 : Covers 432053312 433101888 :=
  covers_five 432053312 64 8192 prec103_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass103_0)

private def prec103_1 : ℕ := 0x5434363435544335463733355344543665449334566356444434544434434345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_1 : vtest56 433101888 64 8192 prec103_1=true := by decide +kernel
private theorem cert103_1 : Covers 433101888 434150464 :=
  covers_five 433101888 64 8192 prec103_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass103_1)

private def prec103_2 : ℕ := 0x6464544544454854554337634445444343643364378443353534464545443544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_2 : vtest56 434150464 64 8192 prec103_2=true := by decide +kernel
private theorem cert103_2 : Covers 434150464 435199040 :=
  covers_five 434150464 64 8192 prec103_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass103_2)

private def prec103_3 : ℕ := 0x3444444334753544446554433666434443433443444554343334543346443345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_3 : vtest56 435199040 64 8192 prec103_3=true := by decide +kernel
private theorem cert103_3 : Covers 435199040 436247616 :=
  covers_five 435199040 64 8192 prec103_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass103_3)

private theorem cert103 : Covers 432053312 436247616 := (covers_join cert103_0 (covers_join cert103_1 (covers_join cert103_2 cert103_3)))

private def prec104_0 : ℕ := 0x4444455543354355364543647643445454364445434433443353634444343374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_0 : vtest56 436247616 64 8192 prec104_0=true := by decide +kernel
private theorem cert104_0 : Covers 436247616 437296192 :=
  covers_five 436247616 64 8192 prec104_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass104_0)

private def prec104_1 : ℕ := 0x743345345543434444545353655544546555a444556447344887433744543444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_1 : vtest56 437296192 64 8192 prec104_1=true := by decide +kernel
private theorem cert104_1 : Covers 437296192 438344768 :=
  covers_five 437296192 64 8192 prec104_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass104_1)

private def prec104_2 : ℕ := 0x3436544534334634453445434465544544433434453565433564343565344553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_2 : vtest56 438344768 64 8192 prec104_2=true := by decide +kernel
private theorem cert104_2 : Covers 438344768 439393344 :=
  covers_five 438344768 64 8192 prec104_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass104_2)

private def prec104_3 : ℕ := 0x4465345454354444536356443334644468345433434354646434535355343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_3 : vtest56 439393344 64 8192 prec104_3=true := by decide +kernel
private theorem cert104_3 : Covers 439393344 440441920 :=
  covers_five 439393344 64 8192 prec104_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass104_3)

private theorem cert104 : Covers 436247616 440441920 := (covers_join cert104_0 (covers_join cert104_1 (covers_join cert104_2 cert104_3)))

private def prec105_0 : ℕ := 0x343434663434455464454443454443644a443444635463433554544565533744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_0 : vtest56 440441920 64 8192 prec105_0=true := by decide +kernel
private theorem cert105_0 : Covers 440441920 441490496 :=
  covers_five 440441920 64 8192 prec105_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass105_0)

private def prec105_1 : ℕ := 0x4455647563335453434444454455433445454555334445444344544433455735
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_1 : vtest56 441490496 64 8192 prec105_1=true := by decide +kernel
private theorem cert105_1 : Covers 441490496 442539072 :=
  covers_five 441490496 64 8192 prec105_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass105_1)

private def prec105_2 : ℕ := 0x5445644433543443545445484563434454444464544464656434556636434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_2 : vtest56 442539072 64 8192 prec105_2=true := by decide +kernel
private theorem cert105_2 : Covers 442539072 443587648 :=
  covers_five 442539072 64 8192 prec105_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass105_2)

private def prec105_3 : ℕ := 0x5345443443635434363444545333547454435334556536444553355463653564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_3 : vtest56 443587648 64 8192 prec105_3=true := by decide +kernel
private theorem cert105_3 : Covers 443587648 444636224 :=
  covers_five 443587648 64 8192 prec105_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass105_3)

private theorem cert105 : Covers 440441920 444636224 := (covers_join cert105_0 (covers_join cert105_1 (covers_join cert105_2 cert105_3)))

private def prec106_0 : ℕ := 0x5337633443354436543455344436454354466433454444534446433454566433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_0 : vtest56 444636224 64 8192 prec106_0=true := by decide +kernel
private theorem cert106_0 : Covers 444636224 445684800 :=
  covers_five 444636224 64 8192 prec106_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass106_0)

private def prec106_1 : ℕ := 0x3344536453536644643545555346353444544544544465335453443344443446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_1 : vtest56 445684800 64 8192 prec106_1=true := by decide +kernel
private theorem cert106_1 : Covers 445684800 446733376 :=
  covers_five 445684800 64 8192 prec106_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass106_1)

private def prec106_2 : ℕ := 0x4633544444464643536443445455444554645343463445455343633445534345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_2 : vtest56 446733376 64 8192 prec106_2=true := by decide +kernel
private theorem cert106_2 : Covers 446733376 447781952 :=
  covers_five 446733376 64 8192 prec106_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass106_2)

private def prec106_3 : ℕ := 0x6454444454866545444453363445435545434545354553545444466563455434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_3 : vtest56 447781952 64 8192 prec106_3=true := by decide +kernel
private theorem cert106_3 : Covers 447781952 448830528 :=
  covers_five 447781952 64 8192 prec106_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass106_3)

private theorem cert106 : Covers 444636224 448830528 := (covers_join cert106_0 (covers_join cert106_1 (covers_join cert106_2 cert106_3)))

private def prec107_0 : ℕ := 0x5454454354434354353334443364646344456533455565344464446334443544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_0 : vtest56 448830528 64 8192 prec107_0=true := by decide +kernel
private theorem cert107_0 : Covers 448830528 449879104 :=
  covers_five 448830528 64 8192 prec107_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass107_0)

private def prec107_1 : ℕ := 0x3343534674464455443444544344344366643445463444544643444535353535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_1 : vtest56 449879104 64 8192 prec107_1=true := by decide +kernel
private theorem cert107_1 : Covers 449879104 450927680 :=
  covers_five 449879104 64 8192 prec107_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass107_1)

private def prec107_2 : ℕ := 0x3444335544443544444643333443533455544333535544454443463554436433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_2 : vtest56 450927680 64 8192 prec107_2=true := by decide +kernel
private theorem cert107_2 : Covers 450927680 451976256 :=
  covers_five 450927680 64 8192 prec107_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass107_2)

private def prec107_3 : ℕ := 0x3444546364544534634433454555435565535464335546555554445543344535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_3 : vtest56 451976256 64 8192 prec107_3=true := by decide +kernel
private theorem cert107_3 : Covers 451976256 453024832 :=
  covers_five 451976256 64 8192 prec107_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass107_3)

private theorem cert107 : Covers 448830528 453024832 := (covers_join cert107_0 (covers_join cert107_1 (covers_join cert107_2 cert107_3)))

private def prec108_0 : ℕ := 0x44485433354544543344454445344353534454a5555434544564455635544674
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_0 : vtest56 453024832 64 8192 prec108_0=true := by decide +kernel
private theorem cert108_0 : Covers 453024832 454073408 :=
  covers_five 453024832 64 8192 prec108_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass108_0)

private def prec108_1 : ℕ := 0x3843445454344536454544553446634444444354444354634344444534443453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_1 : vtest56 454073408 64 8192 prec108_1=true := by decide +kernel
private theorem cert108_1 : Covers 454073408 455121984 :=
  covers_five 454073408 64 8192 prec108_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass108_1)

private def prec108_2 : ℕ := 0x4445355344335343453455553456344344547455564333545534553546457435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_2 : vtest56 455121984 64 8192 prec108_2=true := by decide +kernel
private theorem cert108_2 : Covers 455121984 456170560 :=
  covers_five 455121984 64 8192 prec108_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass108_2)

private def prec108_3 : ℕ := 0x3644534454543344453557533645444446344435334453553435443554444345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_3 : vtest56 456170560 64 8192 prec108_3=true := by decide +kernel
private theorem cert108_3 : Covers 456170560 457219136 :=
  covers_five 456170560 64 8192 prec108_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass108_3)

private theorem cert108 : Covers 453024832 457219136 := (covers_join cert108_0 (covers_join cert108_1 (covers_join cert108_2 cert108_3)))

private def prec109_0 : ℕ := 0x5644544464565545343546556654334444443664434353575453543454354445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_0 : vtest56 457219136 64 8192 prec109_0=true := by decide +kernel
private theorem cert109_0 : Covers 457219136 458267712 :=
  covers_five 457219136 64 8192 prec109_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass109_0)

private def prec109_1 : ℕ := 0x5444453353453433443484633446445333464453473435454463763553444333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_1 : vtest56 458267712 64 8192 prec109_1=true := by decide +kernel
private theorem cert109_1 : Covers 458267712 459316288 :=
  covers_five 458267712 64 8192 prec109_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass109_1)

private def prec109_2 : ℕ := 0x4354535535455343454444553444365445544465447454443444349445644644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_2 : vtest56 459316288 64 8192 prec109_2=true := by decide +kernel
private theorem cert109_2 : Covers 459316288 460364864 :=
  covers_five 459316288 64 8192 prec109_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass109_2)

private def prec109_3 : ℕ := 0x4354345354343444553446434456564565644544355536953446364534344446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_3 : vtest56 460364864 64 8192 prec109_3=true := by decide +kernel
private theorem cert109_3 : Covers 460364864 461413440 :=
  covers_five 460364864 64 8192 prec109_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass109_3)

private theorem cert109 : Covers 457219136 461413440 := (covers_join cert109_0 (covers_join cert109_1 (covers_join cert109_2 cert109_3)))

private def prec110_0 : ℕ := 0x3555747534344434553435345436434345363574435353354445445445564344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_0 : vtest56 461413440 64 8192 prec110_0=true := by decide +kernel
private theorem cert110_0 : Covers 461413440 462462016 :=
  covers_five 461413440 64 8192 prec110_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass110_0)

private def prec110_1 : ℕ := 0x4438345445365433464354437435445455435454433434453434345353543444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_1 : vtest56 462462016 64 8192 prec110_1=true := by decide +kernel
private theorem cert110_1 : Covers 462462016 463510592 :=
  covers_five 462462016 64 8192 prec110_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass110_1)

private def prec110_2 : ℕ := 0x3553353455344444534574364334363343673535465474434435543546354435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_2 : vtest56 463510592 64 8192 prec110_2=true := by decide +kernel
private theorem cert110_2 : Covers 463510592 464559168 :=
  covers_five 463510592 64 8192 prec110_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass110_2)

private def prec110_3 : ℕ := 0x3563443454335563555454754455434484454645335644474365454335455453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_3 : vtest56 464559168 64 8192 prec110_3=true := by decide +kernel
private theorem cert110_3 : Covers 464559168 465607744 :=
  covers_five 464559168 64 8192 prec110_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass110_3)

private theorem cert110 : Covers 461413440 465607744 := (covers_join cert110_0 (covers_join cert110_1 (covers_join cert110_2 cert110_3)))

private def prec111_0 : ℕ := 0x3544646453444554456554446543444436434554543444443345534554444355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_0 : vtest56 465607744 64 8192 prec111_0=true := by decide +kernel
private theorem cert111_0 : Covers 465607744 466656320 :=
  covers_five 465607744 64 8192 prec111_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass111_0)

private def prec111_1 : ℕ := 0x4534443766353343455534754443433353553463643433555444434453543534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_1 : vtest56 466656320 64 8192 prec111_1=true := by decide +kernel
private theorem cert111_1 : Covers 466656320 467704896 :=
  covers_five 466656320 64 8192 prec111_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass111_1)

private def prec111_2 : ℕ := 0x7354344373334553444444444473494343444344434354534444443445334347
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_2 : vtest56 467704896 64 8192 prec111_2=true := by decide +kernel
private theorem cert111_2 : Covers 467704896 468753472 :=
  covers_five 467704896 64 8192 prec111_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass111_2)

private def prec111_3 : ℕ := 0x5535343445545334475354534634453455533435464834344755565445747435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_3 : vtest56 468753472 64 8192 prec111_3=true := by decide +kernel
private theorem cert111_3 : Covers 468753472 469802048 :=
  covers_five 468753472 64 8192 prec111_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass111_3)

private theorem cert111 : Covers 465607744 469802048 := (covers_join cert111_0 (covers_join cert111_1 (covers_join cert111_2 cert111_3)))

private def prec112_0 : ℕ := 0x3563634547433553455453443555466643564434534664536543654464484443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_0 : vtest56 469802048 64 8192 prec112_0=true := by decide +kernel
private theorem cert112_0 : Covers 469802048 470850624 :=
  covers_five 469802048 64 8192 prec112_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass112_0)

private def prec112_1 : ℕ := 0x5535355353444634355553444653544443643453684654555445446333443453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_1 : vtest56 470850624 64 8192 prec112_1=true := by decide +kernel
private theorem cert112_1 : Covers 470850624 471899200 :=
  covers_five 470850624 64 8192 prec112_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass112_1)

private def prec112_2 : ℕ := 0x3654445354343474346473444554435443443545753674355544564437434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_2 : vtest56 471899200 64 8192 prec112_2=true := by decide +kernel
private theorem cert112_2 : Covers 471899200 472947776 :=
  covers_five 471899200 64 8192 prec112_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass112_2)

private def prec112_3 : ℕ := 0x6433445434455635545454644344555353654565343534363443736556456445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_3 : vtest56 472947776 64 8192 prec112_3=true := by decide +kernel
private theorem cert112_3 : Covers 472947776 473996352 :=
  covers_five 472947776 64 8192 prec112_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass112_3)

private theorem cert112 : Covers 469802048 473996352 := (covers_join cert112_0 (covers_join cert112_1 (covers_join cert112_2 cert112_3)))

private def prec113_0 : ℕ := 0x5434733445345474444545555443634334345443444833456565463444444435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_0 : vtest56 473996352 64 8192 prec113_0=true := by decide +kernel
private theorem cert113_0 : Covers 473996352 475044928 :=
  covers_five 473996352 64 8192 prec113_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass113_0)

private def prec113_1 : ℕ := 0x4544434354374534433363464664353545344445343344334534334455446554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_1 : vtest56 475044928 64 8192 prec113_1=true := by decide +kernel
private theorem cert113_1 : Covers 475044928 476093504 :=
  covers_five 475044928 64 8192 prec113_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass113_1)

private def prec113_2 : ℕ := 0x3355444555554444464444465484346343345534544474334334444554465334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_2 : vtest56 476093504 64 8192 prec113_2=true := by decide +kernel
private theorem cert113_2 : Covers 476093504 477142080 :=
  covers_five 476093504 64 8192 prec113_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass113_2)

private def prec113_3 : ℕ := 0x5444443436544455544543445463455546556444344343454535434343355743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_3 : vtest56 477142080 64 8192 prec113_3=true := by decide +kernel
private theorem cert113_3 : Covers 477142080 478190656 :=
  covers_five 477142080 64 8192 prec113_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass113_3)

private theorem cert113 : Covers 473996352 478190656 := (covers_join cert113_0 (covers_join cert113_1 (covers_join cert113_2 cert113_3)))

private def prec114_0 : ℕ := 0x4444364444435463335544335444443663343655433335434354446343436344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_0 : vtest56 478190656 64 8192 prec114_0=true := by decide +kernel
private theorem cert114_0 : Covers 478190656 479239232 :=
  covers_five 478190656 64 8192 prec114_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass114_0)

private def prec114_1 : ℕ := 0x3445643343453544683744534845545436438443334643746534546344434534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_1 : vtest56 479239232 64 8192 prec114_1=true := by decide +kernel
private theorem cert114_1 : Covers 479239232 480287808 :=
  covers_five 479239232 64 8192 prec114_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass114_1)

private def prec114_2 : ℕ := 0x4444435533534563534434444734435464433643456354344443343444544647
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_2 : vtest56 480287808 64 8192 prec114_2=true := by decide +kernel
private theorem cert114_2 : Covers 480287808 481336384 :=
  covers_five 480287808 64 8192 prec114_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass114_2)

private def prec114_3 : ℕ := 0x3764644654437444743446547344443435655455433574454574335545344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_3 : vtest56 481336384 64 8192 prec114_3=true := by decide +kernel
private theorem cert114_3 : Covers 481336384 482384960 :=
  covers_five 481336384 64 8192 prec114_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass114_3)

private theorem cert114 : Covers 478190656 482384960 := (covers_join cert114_0 (covers_join cert114_1 (covers_join cert114_2 cert114_3)))

private def prec115_0 : ℕ := 0x4344446843333445556684435444445454354545443464654564343445453363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_0 : vtest56 482384960 64 8192 prec115_0=true := by decide +kernel
private theorem cert115_0 : Covers 482384960 483433536 :=
  covers_five 482384960 64 8192 prec115_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass115_0)

private def prec115_1 : ℕ := 0x5444433533475434433445335444644354356443553654454563364455643544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_1 : vtest56 483433536 64 8192 prec115_1=true := by decide +kernel
private theorem cert115_1 : Covers 483433536 484482112 :=
  covers_five 483433536 64 8192 prec115_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass115_1)

private def prec115_2 : ℕ := 0x4533444933543444455434466547447444443434334654436454563444445443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_2 : vtest56 484482112 64 8192 prec115_2=true := by decide +kernel
private theorem cert115_2 : Covers 484482112 485530688 :=
  covers_five 484482112 64 8192 prec115_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass115_2)

private def prec115_3 : ℕ := 0x6544333554544333547546343636344446444436635434464444454447433445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_3 : vtest56 485530688 64 8192 prec115_3=true := by decide +kernel
private theorem cert115_3 : Covers 485530688 486579264 :=
  covers_five 485530688 64 8192 prec115_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass115_3)

private theorem cert115 : Covers 482384960 486579264 := (covers_join cert115_0 (covers_join cert115_1 (covers_join cert115_2 cert115_3)))

private def prec116_0 : ℕ := 0x5553455454335354533473353553364355345454444354435544443565437434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_0 : vtest56 486579264 64 8192 prec116_0=true := by decide +kernel
private theorem cert116_0 : Covers 486579264 487627840 :=
  covers_five 486579264 64 8192 prec116_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass116_0)

private def prec116_1 : ℕ := 0x4556345535463534354554455476554444344853454555534444343434545443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_1 : vtest56 487627840 64 8192 prec116_1=true := by decide +kernel
private theorem cert116_1 : Covers 487627840 488676416 :=
  covers_five 487627840 64 8192 prec116_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass116_1)

private def prec116_2 : ℕ := 0x4446456635354454443534543365333643463334344433554456334346444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_2 : vtest56 488676416 64 8192 prec116_2=true := by decide +kernel
private theorem cert116_2 : Covers 488676416 489724992 :=
  covers_five 488676416 64 8192 prec116_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass116_2)

private def prec116_3 : ℕ := 0x3345355337333434334443546436464464454336345433454356356443534346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_3 : vtest56 489724992 64 8192 prec116_3=true := by decide +kernel
private theorem cert116_3 : Covers 489724992 490773568 :=
  covers_five 489724992 64 8192 prec116_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass116_3)

private theorem cert116 : Covers 486579264 490773568 := (covers_join cert116_0 (covers_join cert116_1 (covers_join cert116_2 cert116_3)))

private def prec117_0 : ℕ := 0x6356344444633464434444444544364534344556564543633533338443635354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_0 : vtest56 490773568 64 8192 prec117_0=true := by decide +kernel
private theorem cert117_0 : Covers 490773568 491822144 :=
  covers_five 490773568 64 8192 prec117_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass117_0)

private def prec117_1 : ℕ := 0x6656334344353335434455353654345545564443634334434554545556454334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_1 : vtest56 491822144 64 8192 prec117_1=true := by decide +kernel
private theorem cert117_1 : Covers 491822144 492870720 :=
  covers_five 491822144 64 8192 prec117_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass117_1)

private def prec117_2 : ℕ := 0x3545433454433434353444346554656345768336543544333565454344335345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_2 : vtest56 492870720 64 8192 prec117_2=true := by decide +kernel
private theorem cert117_2 : Covers 492870720 493919296 :=
  covers_five 492870720 64 8192 prec117_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass117_2)

private def prec117_3 : ℕ := 0x6353445445434365463434454344436344433455457444543445454533444444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_3 : vtest56 493919296 64 8192 prec117_3=true := by decide +kernel
private theorem cert117_3 : Covers 493919296 494967872 :=
  covers_five 493919296 64 8192 prec117_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass117_3)

private theorem cert117 : Covers 490773568 494967872 := (covers_join cert117_0 (covers_join cert117_1 (covers_join cert117_2 cert117_3)))

private def prec118_0 : ℕ := 0x3463455445453435643456374364344544544445443343933467553444345364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_0 : vtest56 494967872 64 8192 prec118_0=true := by decide +kernel
private theorem cert118_0 : Covers 494967872 496016448 :=
  covers_five 494967872 64 8192 prec118_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass118_0)

private def prec118_1 : ℕ := 0x4544443554545543654445546534444443444653354465544435466555335344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_1 : vtest56 496016448 64 8192 prec118_1=true := by decide +kernel
private theorem cert118_1 : Covers 496016448 497065024 :=
  covers_five 496016448 64 8192 prec118_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass118_1)

private def prec118_2 : ℕ := 0x4555344434544345544435543454434444335345366544435644444646654553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_2 : vtest56 497065024 64 8192 prec118_2=true := by decide +kernel
private theorem cert118_2 : Covers 497065024 498113600 :=
  covers_five 497065024 64 8192 prec118_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass118_2)

private def prec118_3 : ℕ := 0x3445534448354445445434534644644333363743744533474453447464545445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_3 : vtest56 498113600 64 8192 prec118_3=true := by decide +kernel
private theorem cert118_3 : Covers 498113600 499162176 :=
  covers_five 498113600 64 8192 prec118_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass118_3)

private theorem cert118 : Covers 494967872 499162176 := (covers_join cert118_0 (covers_join cert118_1 (covers_join cert118_2 cert118_3)))

private def prec119_0 : ℕ := 0x5536544354455645345346467433454554445454443445447443643463355455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_0 : vtest56 499162176 64 8192 prec119_0=true := by decide +kernel
private theorem cert119_0 : Covers 499162176 500210752 :=
  covers_five 499162176 64 8192 prec119_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass119_0)

private def prec119_1 : ℕ := 0x3464355434555465453363543345344363555343444343343554444543445533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_1 : vtest56 500210752 64 8192 prec119_1=true := by decide +kernel
private theorem cert119_1 : Covers 500210752 501259328 :=
  covers_five 500210752 64 8192 prec119_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass119_1)

private def prec119_2 : ℕ := 0x4644355643344533563454444454454734643434334444455343454444443555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_2 : vtest56 501259328 64 8192 prec119_2=true := by decide +kernel
private theorem cert119_2 : Covers 501259328 502307904 :=
  covers_five 501259328 64 8192 prec119_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass119_2)

private def prec119_3 : ℕ := 0x5556365354334434544454454445433744554754546544574434445564447644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_3 : vtest56 502307904 64 8192 prec119_3=true := by decide +kernel
private theorem cert119_3 : Covers 502307904 503356480 :=
  covers_five 502307904 64 8192 prec119_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass119_3)

private theorem cert119 : Covers 499162176 503356480 := (covers_join cert119_0 (covers_join cert119_1 (covers_join cert119_2 cert119_3)))

private def prec120_0 : ℕ := 0x5344544573454344344443533334534734535446345455634545345345464344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_0 : vtest56 503356480 64 8192 prec120_0=true := by decide +kernel
private theorem cert120_0 : Covers 503356480 504405056 :=
  covers_five 503356480 64 8192 prec120_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass120_0)

private def prec120_1 : ℕ := 0x4445346343364434543554555636455444533454756353446484644334444553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_1 : vtest56 504405056 64 8192 prec120_1=true := by decide +kernel
private theorem cert120_1 : Covers 504405056 505453632 :=
  covers_five 504405056 64 8192 prec120_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass120_1)

private def prec120_2 : ℕ := 0x6444443443454446565664656344634434343574444345433554435535744644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_2 : vtest56 505453632 64 8192 prec120_2=true := by decide +kernel
private theorem cert120_2 : Covers 505453632 506502208 :=
  covers_five 505453632 64 8192 prec120_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass120_2)

private def prec120_3 : ℕ := 0x7444646544335353445434544544434344355445445545456447543345345446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_3 : vtest56 506502208 64 8192 prec120_3=true := by decide +kernel
private theorem cert120_3 : Covers 506502208 507550784 :=
  covers_five 506502208 64 8192 prec120_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass120_3)

private theorem cert120 : Covers 503356480 507550784 := (covers_join cert120_0 (covers_join cert120_1 (covers_join cert120_2 cert120_3)))

private def prec121_0 : ℕ := 0x4444434553343437454345443444444444653444334754444545534554554444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_0 : vtest56 507550784 64 8192 prec121_0=true := by decide +kernel
private theorem cert121_0 : Covers 507550784 508599360 :=
  covers_five 507550784 64 8192 prec121_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass121_0)

private def prec121_1 : ℕ := 0x3434546554554434444453653334454465446436755844453544554456334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_1 : vtest56 508599360 64 8192 prec121_1=true := by decide +kernel
private theorem cert121_1 : Covers 508599360 509647936 :=
  covers_five 508599360 64 8192 prec121_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass121_1)

private def prec121_2 : ℕ := 0x8654333635346456554444343443446343764534473544553645344443673533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_2 : vtest56 509647936 64 8192 prec121_2=true := by decide +kernel
private theorem cert121_2 : Covers 509647936 510696512 :=
  covers_five 509647936 64 8192 prec121_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass121_2)

private def prec121_3 : ℕ := 0x4674383344445556445333543536433563454473444555454434444444434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_3 : vtest56 510696512 64 8192 prec121_3=true := by decide +kernel
private theorem cert121_3 : Covers 510696512 511745088 :=
  covers_five 510696512 64 8192 prec121_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass121_3)

private theorem cert121 : Covers 507550784 511745088 := (covers_join cert121_0 (covers_join cert121_1 (covers_join cert121_2 cert121_3)))

private def prec122_0 : ℕ := 0x5434445534433353354354558464465444654634455643454354337453443534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_0 : vtest56 511745088 64 8192 prec122_0=true := by decide +kernel
private theorem cert122_0 : Covers 511745088 512793664 :=
  covers_five 511745088 64 8192 prec122_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass122_0)

private def prec122_1 : ℕ := 0x4454444444368543645544343434474434584344445555635334344445444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_1 : vtest56 512793664 64 8192 prec122_1=true := by decide +kernel
private theorem cert122_1 : Covers 512793664 513842240 :=
  covers_five 512793664 64 8192 prec122_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass122_1)

private def prec122_2 : ℕ := 0x4343544334444363345364445353544554464635646644353443436454436466
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_2 : vtest56 513842240 64 8192 prec122_2=true := by decide +kernel
private theorem cert122_2 : Covers 513842240 514890816 :=
  covers_five 513842240 64 8192 prec122_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass122_2)

private def prec122_3 : ℕ := 0x5544355353543564444434444454454563445663435345446544364643453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_3 : vtest56 514890816 64 8192 prec122_3=true := by decide +kernel
private theorem cert122_3 : Covers 514890816 515939392 :=
  covers_five 514890816 64 8192 prec122_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass122_3)

private theorem cert122 : Covers 511745088 515939392 := (covers_join cert122_0 (covers_join cert122_1 (covers_join cert122_2 cert122_3)))

private def prec123_0 : ℕ := 0x6663373765334545633454645443345344446444534454545545444454644545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_0 : vtest56 515939392 64 8192 prec123_0=true := by decide +kernel
private theorem cert123_0 : Covers 515939392 516987968 :=
  covers_five 515939392 64 8192 prec123_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass123_0)

private def prec123_1 : ℕ := 0x4433345435444344334333544434454435454453463364554534b46544445344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_1 : vtest56 516987968 64 8192 prec123_1=true := by decide +kernel
private theorem cert123_1 : Covers 516987968 518036544 :=
  covers_five 516987968 64 8192 prec123_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass123_1)

private def prec123_2 : ℕ := 0x4455645454345474444539435335446474454435356564365453435665443445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_2 : vtest56 518036544 64 8192 prec123_2=true := by decide +kernel
private theorem cert123_2 : Covers 518036544 519085120 :=
  covers_five 518036544 64 8192 prec123_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass123_2)

private def prec123_3 : ℕ := 0x6554454445646545355455453344436344335334355345444754554435436574
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_3 : vtest56 519085120 64 8192 prec123_3=true := by decide +kernel
private theorem cert123_3 : Covers 519085120 520133696 :=
  covers_five 519085120 64 8192 prec123_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass123_3)

private theorem cert123 : Covers 515939392 520133696 := (covers_join cert123_0 (covers_join cert123_1 (covers_join cert123_2 cert123_3)))

private def prec124_0 : ℕ := 0x6454433655646455334564343454456336434445443434554653544368454353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_0 : vtest56 520133696 64 8192 prec124_0=true := by decide +kernel
private theorem cert124_0 : Covers 520133696 521182272 :=
  covers_five 520133696 64 8192 prec124_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass124_0)

private def prec124_1 : ℕ := 0x4444645434445444345453555434444444544534534443553443544364464544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_1 : vtest56 521182272 64 8192 prec124_1=true := by decide +kernel
private theorem cert124_1 : Covers 521182272 522230848 :=
  covers_five 521182272 64 8192 prec124_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass124_1)

private def prec124_2 : ℕ := 0x5444433453553333464443343455434334444634543464435474455564556636
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_2 : vtest56 522230848 64 8192 prec124_2=true := by decide +kernel
private theorem cert124_2 : Covers 522230848 523279424 :=
  covers_five 522230848 64 8192 prec124_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass124_2)

private def prec124_3 : ℕ := 0x3467334546433543353455435364535843445646454344565354534735353354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_3 : vtest56 523279424 64 8192 prec124_3=true := by decide +kernel
private theorem cert124_3 : Covers 523279424 524328000 :=
  covers_five 523279424 64 8192 prec124_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass124_3)

private theorem cert124 : Covers 520133696 524328000 := (covers_join cert124_0 (covers_join cert124_1 (covers_join cert124_2 cert124_3)))

private def prec125_0 : ℕ := 0x4355543356434464353436643463443346544653346476454558554444554445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_0 : vtest56 524328000 64 8192 prec125_0=true := by decide +kernel
private theorem cert125_0 : Covers 524328000 525376576 :=
  covers_five 524328000 64 8192 prec125_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass125_0)

private def prec125_1 : ℕ := 0x5545453554455555444544333644634454545433444546834454545444563454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_1 : vtest56 525376576 64 8192 prec125_1=true := by decide +kernel
private theorem cert125_1 : Covers 525376576 526425152 :=
  covers_five 525376576 64 8192 prec125_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass125_1)

private def prec125_2 : ℕ := 0x6444434465365464444447353334446544344435433365354443474434464455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_2 : vtest56 526425152 64 8192 prec125_2=true := by decide +kernel
private theorem cert125_2 : Covers 526425152 527473728 :=
  covers_five 526425152 64 8192 prec125_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass125_2)

private def prec125_3 : ℕ := 0x5a59444346635444455435435443444533443346745344333555534456444445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_3 : vtest56 527473728 64 8192 prec125_3=true := by decide +kernel
private theorem cert125_3 : Covers 527473728 528522304 :=
  covers_five 527473728 64 8192 prec125_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass125_3)

private theorem cert125 : Covers 524328000 528522304 := (covers_join cert125_0 (covers_join cert125_1 (covers_join cert125_2 cert125_3)))

private def prec126_0 : ℕ := 0x3544644434644337446534644655644434443344434443436364553456334345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_0 : vtest56 528522304 64 8192 prec126_0=true := by decide +kernel
private theorem cert126_0 : Covers 528522304 529570880 :=
  covers_five 528522304 64 8192 prec126_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass126_0)

private def prec126_1 : ℕ := 0x3455434447444543355357546343434444343343534545354363334544454443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_1 : vtest56 529570880 64 8192 prec126_1=true := by decide +kernel
private theorem cert126_1 : Covers 529570880 530619456 :=
  covers_five 529570880 64 8192 prec126_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass126_1)

private def prec126_2 : ℕ := 0x4554374464333354644343433543434344444544554533654643555534453464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_2 : vtest56 530619456 64 8192 prec126_2=true := by decide +kernel
private theorem cert126_2 : Covers 530619456 531668032 :=
  covers_five 530619456 64 8192 prec126_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass126_2)

private def prec126_3 : ℕ := 0x4665566544354345544353455644543354343454455355736453453435343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_3 : vtest56 531668032 64 8192 prec126_3=true := by decide +kernel
private theorem cert126_3 : Covers 531668032 532716608 :=
  covers_five 531668032 64 8192 prec126_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass126_3)

private theorem cert126 : Covers 528522304 532716608 := (covers_join cert126_0 (covers_join cert126_1 (covers_join cert126_2 cert126_3)))

private def prec127_0 : ℕ := 0x4454477355344443457443544446494454346435346534566633643434445533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_0 : vtest56 532716608 64 8192 prec127_0=true := by decide +kernel
private theorem cert127_0 : Covers 532716608 533765184 :=
  covers_five 532716608 64 8192 prec127_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass127_0)

private def prec127_1 : ℕ := 0x3475655634345333453545633334555644363434354345333444453343334454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_1 : vtest56 533765184 64 8192 prec127_1=true := by decide +kernel
private theorem cert127_1 : Covers 533765184 534813760 :=
  covers_five 533765184 64 8192 prec127_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass127_1)

private def prec127_2 : ℕ := 0x5545444455444346444566433544456344333343334443444344435354444364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_2 : vtest56 534813760 64 8192 prec127_2=true := by decide +kernel
private theorem cert127_2 : Covers 534813760 535862336 :=
  covers_five 534813760 64 8192 prec127_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass127_2)

private def prec127_3 : ℕ := 0x5544445444444567445334435355436346537573444554575534634345544336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_3 : vtest56 535862336 64 8192 prec127_3=true := by decide +kernel
private theorem cert127_3 : Covers 535862336 536910912 :=
  covers_five 535862336 64 8192 prec127_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass127_3)

private theorem cert127 : Covers 532716608 536910912 := (covers_join cert127_0 (covers_join cert127_1 (covers_join cert127_2 cert127_3)))

private def prec128_0 : ℕ := 0x54444543357444645333365343344437463456443b3544555434536437544445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_0 : vtest56 536910912 64 8192 prec128_0=true := by decide +kernel
private theorem cert128_0 : Covers 536910912 537959488 :=
  covers_five 536910912 64 8192 prec128_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass128_0)

private def prec128_1 : ℕ := 0x5345453445744545654464464443343685563464333453634883535443354745
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_1 : vtest56 537959488 64 8192 prec128_1=true := by decide +kernel
private theorem cert128_1 : Covers 537959488 539008064 :=
  covers_five 537959488 64 8192 prec128_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass128_1)

private def prec128_2 : ℕ := 0x4344454643433335544344544344545563345354345434354354443545544546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_2 : vtest56 539008064 64 8192 prec128_2=true := by decide +kernel
private theorem cert128_2 : Covers 539008064 540056640 :=
  covers_five 539008064 64 8192 prec128_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass128_2)

private def prec128_3 : ℕ := 0x4574555545336436544445444375445334544544354594435764436434466634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_3 : vtest56 540056640 64 8192 prec128_3=true := by decide +kernel
private theorem cert128_3 : Covers 540056640 541105216 :=
  covers_five 540056640 64 8192 prec128_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass128_3)

private theorem cert128 : Covers 536910912 541105216 := (covers_join cert128_0 (covers_join cert128_1 (covers_join cert128_2 cert128_3)))

private def prec129_0 : ℕ := 0x5655365344445445333334364344544343344454483334534444333463454534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_0 : vtest56 541105216 64 8192 prec129_0=true := by decide +kernel
private theorem cert129_0 : Covers 541105216 542153792 :=
  covers_five 541105216 64 8192 prec129_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass129_0)

private def prec129_1 : ℕ := 0x3445444434545665354444445444544633444435444554454544444634355343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_1 : vtest56 542153792 64 8192 prec129_1=true := by decide +kernel
private theorem cert129_1 : Covers 542153792 543202368 :=
  covers_five 542153792 64 8192 prec129_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass129_1)

private def prec129_2 : ℕ := 0x4334544335454454554444445444537543335444333554656344344543463434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_2 : vtest56 543202368 64 8192 prec129_2=true := by decide +kernel
private theorem cert129_2 : Covers 543202368 544250944 :=
  covers_five 543202368 64 8192 prec129_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass129_2)

private def prec129_3 : ℕ := 0x5453463585374433444446556463533534564443354454564555344434534344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_3 : vtest56 544250944 64 8192 prec129_3=true := by decide +kernel
private theorem cert129_3 : Covers 544250944 545299520 :=
  covers_five 544250944 64 8192 prec129_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass129_3)

private theorem cert129 : Covers 541105216 545299520 := (covers_join cert129_0 (covers_join cert129_1 (covers_join cert129_2 cert129_3)))

private def prec130_0 : ℕ := 0x33444553595444446443454444445454635654544335445344564aa434464554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_0 : vtest56 545299520 64 8192 prec130_0=true := by decide +kernel
private theorem cert130_0 : Covers 545299520 546348096 :=
  covers_five 545299520 64 8192 prec130_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass130_0)

private def prec130_1 : ℕ := 0x3446553443455445644464353464435543536364335484633443544534344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_1 : vtest56 546348096 64 8192 prec130_1=true := by decide +kernel
private theorem cert130_1 : Covers 546348096 547396672 :=
  covers_five 546348096 64 8192 prec130_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass130_1)

private def prec130_2 : ℕ := 0x5535443443444554344343634454434343343454358345434677453475447346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_2 : vtest56 547396672 64 8192 prec130_2=true := by decide +kernel
private theorem cert130_2 : Covers 547396672 548445248 :=
  covers_five 547396672 64 8192 prec130_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass130_2)

private def prec130_3 : ℕ := 0x4345334544436437454533695335353465444543555434544555354444444364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_3 : vtest56 548445248 64 8192 prec130_3=true := by decide +kernel
private theorem cert130_3 : Covers 548445248 549493824 :=
  covers_five 548445248 64 8192 prec130_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass130_3)

private theorem cert130 : Covers 545299520 549493824 := (covers_join cert130_0 (covers_join cert130_1 (covers_join cert130_2 cert130_3)))

private def prec131_0 : ℕ := 0x4643535464764544633443444433443544443444334354434343544343444445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_0 : vtest56 549493824 64 8192 prec131_0=true := by decide +kernel
private theorem cert131_0 : Covers 549493824 550542400 :=
  covers_five 549493824 64 8192 prec131_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass131_0)

private def prec131_1 : ℕ := 0x4445546443363644333543454435464443546543443434445664537434434436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_1 : vtest56 550542400 64 8192 prec131_1=true := by decide +kernel
private theorem cert131_1 : Covers 550542400 551590976 :=
  covers_five 550542400 64 8192 prec131_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass131_1)

private def prec131_2 : ℕ := 0x6564643457353735633437535443645445343384343438946433365354534455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_2 : vtest56 551590976 64 8192 prec131_2=true := by decide +kernel
private theorem cert131_2 : Covers 551590976 552639552 :=
  covers_five 551590976 64 8192 prec131_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass131_2)

private def prec131_3 : ℕ := 0x4454344334654454563654353356434364435453436554643643455335354344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_3 : vtest56 552639552 64 8192 prec131_3=true := by decide +kernel
private theorem cert131_3 : Covers 552639552 553688128 :=
  covers_five 552639552 64 8192 prec131_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass131_3)

private theorem cert131 : Covers 549493824 553688128 := (covers_join cert131_0 (covers_join cert131_1 (covers_join cert131_2 cert131_3)))

private def prec132_0 : ℕ := 0x3444465444535954444465433454544543453553354544434353555543653553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_0 : vtest56 553688128 64 8192 prec132_0=true := by decide +kernel
private theorem cert132_0 : Covers 553688128 554736704 :=
  covers_five 553688128 64 8192 prec132_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass132_0)

private def prec132_1 : ℕ := 0x3354437444335643435365345545464463644344443345864434443354344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_1 : vtest56 554736704 64 8192 prec132_1=true := by decide +kernel
private theorem cert132_1 : Covers 554736704 555785280 :=
  covers_five 554736704 64 8192 prec132_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass132_1)

private def prec132_2 : ℕ := 0x3345344343545444445343744444538343544344455434435435343444433344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_2 : vtest56 555785280 64 8192 prec132_2=true := by decide +kernel
private theorem cert132_2 : Covers 555785280 556833856 :=
  covers_five 555785280 64 8192 prec132_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass132_2)

private def prec132_3 : ℕ := 0x4456545444635445455543655653645443544334444464446535443434473534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_3 : vtest56 556833856 64 8192 prec132_3=true := by decide +kernel
private theorem cert132_3 : Covers 556833856 557882432 :=
  covers_five 556833856 64 8192 prec132_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass132_3)

private theorem cert132 : Covers 553688128 557882432 := (covers_join cert132_0 (covers_join cert132_1 (covers_join cert132_2 cert132_3)))

private def prec133_0 : ℕ := 0x4534544535453443445544564355344365447454645464445553454545446454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_0 : vtest56 557882432 64 8192 prec133_0=true := by decide +kernel
private theorem cert133_0 : Covers 557882432 558931008 :=
  covers_five 557882432 64 8192 prec133_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass133_0)

private def prec133_1 : ℕ := 0x4635545554433355443344454454555443644453444455533435633345544453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_1 : vtest56 558931008 64 8192 prec133_1=true := by decide +kernel
private theorem cert133_1 : Covers 558931008 559979584 :=
  covers_five 558931008 64 8192 prec133_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass133_1)

private def prec133_2 : ℕ := 0x3554533474346645555654433445344437534334545447433434345434655334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_2 : vtest56 559979584 64 8192 prec133_2=true := by decide +kernel
private theorem cert133_2 : Covers 559979584 561028160 :=
  covers_five 559979584 64 8192 prec133_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass133_2)

private def prec133_3 : ℕ := 0x7334334344353555356335434444545444444445544454444554446534454663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_3 : vtest56 561028160 64 8192 prec133_3=true := by decide +kernel
private theorem cert133_3 : Covers 561028160 562076736 :=
  covers_five 561028160 64 8192 prec133_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass133_3)

private theorem cert133 : Covers 557882432 562076736 := (covers_join cert133_0 (covers_join cert133_1 (covers_join cert133_2 cert133_3)))

private def prec134_0 : ℕ := 0x4753344463465445443435536453344555465456543344554454446634445465
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_0 : vtest56 562076736 64 8192 prec134_0=true := by decide +kernel
private theorem cert134_0 : Covers 562076736 563125312 :=
  covers_five 562076736 64 8192 prec134_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass134_0)

private def prec134_1 : ℕ := 0x3344555445535345434543433454344333435547444644343434554645455443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_1 : vtest56 563125312 64 8192 prec134_1=true := by decide +kernel
private theorem cert134_1 : Covers 563125312 564173888 :=
  covers_five 563125312 64 8192 prec134_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass134_1)

private def prec134_2 : ℕ := 0x3446654344455355474433435434333434543445444774444434654443435455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_2 : vtest56 564173888 64 8192 prec134_2=true := by decide +kernel
private theorem cert134_2 : Covers 564173888 565222464 :=
  covers_five 564173888 64 8192 prec134_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass134_2)

private def prec134_3 : ℕ := 0x4344436434344434553656463853674435359455453535553534444543556466
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_3 : vtest56 565222464 64 8192 prec134_3=true := by decide +kernel
private theorem cert134_3 : Covers 565222464 566271040 :=
  covers_five 565222464 64 8192 prec134_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass134_3)

private theorem cert134 : Covers 562076736 566271040 := (covers_join cert134_0 (covers_join cert134_1 (covers_join cert134_2 cert134_3)))

private def prec135_0 : ℕ := 0x6554444654348455445334453566374464743535345343343358453344456353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_0 : vtest56 566271040 64 8192 prec135_0=true := by decide +kernel
private theorem cert135_0 : Covers 566271040 567319616 :=
  covers_five 566271040 64 8192 prec135_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass135_0)

private def prec135_1 : ℕ := 0x4564453345454535344834333353444334464445555434333544333435344466
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_1 : vtest56 567319616 64 8192 prec135_1=true := by decide +kernel
private theorem cert135_1 : Covers 567319616 568368192 :=
  covers_five 567319616 64 8192 prec135_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass135_1)

private def prec135_2 : ℕ := 0x3554545446844354453454333653335364444444464554655454543445434453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_2 : vtest56 568368192 64 8192 prec135_2=true := by decide +kernel
private theorem cert135_2 : Covers 568368192 569416768 :=
  covers_five 568368192 64 8192 prec135_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass135_2)

private def prec135_3 : ℕ := 0x454463333a343463645543444335555554744643344443443345635355334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_3 : vtest56 569416768 64 8192 prec135_3=true := by decide +kernel
private theorem cert135_3 : Covers 569416768 570465344 :=
  covers_five 569416768 64 8192 prec135_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass135_3)

private theorem cert135 : Covers 566271040 570465344 := (covers_join cert135_0 (covers_join cert135_1 (covers_join cert135_2 cert135_3)))

private def prec136_0 : ℕ := 0x4354444335354443554534443334475344454336535535434546455473534444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_0 : vtest56 570465344 64 8192 prec136_0=true := by decide +kernel
private theorem cert136_0 : Covers 570465344 571513920 :=
  covers_five 570465344 64 8192 prec136_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass136_0)

private def prec136_1 : ℕ := 0x3543456434454454546447435474433344545454435543433434433454735347
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_1 : vtest56 571513920 64 8192 prec136_1=true := by decide +kernel
private theorem cert136_1 : Covers 571513920 572562496 :=
  covers_five 571513920 64 8192 prec136_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass136_1)

private def prec136_2 : ℕ := 0x3354443434344546434345554355435554443354755444445355644456547546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_2 : vtest56 572562496 64 8192 prec136_2=true := by decide +kernel
private theorem cert136_2 : Covers 572562496 573611072 :=
  covers_five 572562496 64 8192 prec136_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass136_2)

private def prec136_3 : ℕ := 0x4344435553444445353655455555365433454454643543443435443446444534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_3 : vtest56 573611072 64 8192 prec136_3=true := by decide +kernel
private theorem cert136_3 : Covers 573611072 574659648 :=
  covers_five 573611072 64 8192 prec136_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass136_3)

private theorem cert136 : Covers 570465344 574659648 := (covers_join cert136_0 (covers_join cert136_1 (covers_join cert136_2 cert136_3)))

private def prec137_0 : ℕ := 0x4453434534454347435743434446533546544435444334444354433334435345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_0 : vtest56 574659648 64 8192 prec137_0=true := by decide +kernel
private theorem cert137_0 : Covers 574659648 575708224 :=
  covers_five 574659648 64 8192 prec137_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass137_0)

private def prec137_1 : ℕ := 0x5535345644533333533435445435575354343545634334443544564443344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_1 : vtest56 575708224 64 8192 prec137_1=true := by decide +kernel
private theorem cert137_1 : Covers 575708224 576756800 :=
  covers_five 575708224 64 8192 prec137_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass137_1)

private def prec137_2 : ℕ := 0x5435355336643533355535444564544433544354444565344554648455543633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_2 : vtest56 576756800 64 8192 prec137_2=true := by decide +kernel
private theorem cert137_2 : Covers 576756800 577805376 :=
  covers_five 576756800 64 8192 prec137_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass137_2)

private def prec137_3 : ℕ := 0x4434534534544433353433744364335534643675543454353544544433345334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_3 : vtest56 577805376 64 8192 prec137_3=true := by decide +kernel
private theorem cert137_3 : Covers 577805376 578853952 :=
  covers_five 577805376 64 8192 prec137_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass137_3)

private theorem cert137 : Covers 574659648 578853952 := (covers_join cert137_0 (covers_join cert137_1 (covers_join cert137_2 cert137_3)))

private def prec138_0 : ℕ := 0x4544454643494453344666445434444444553444643444435644563344544544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_0 : vtest56 578853952 64 8192 prec138_0=true := by decide +kernel
private theorem cert138_0 : Covers 578853952 579902528 :=
  covers_five 578853952 64 8192 prec138_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass138_0)

private def prec138_1 : ℕ := 0x5334444355543644644434445443645654445543364356544554554335544436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_1 : vtest56 579902528 64 8192 prec138_1=true := by decide +kernel
private theorem cert138_1 : Covers 579902528 580951104 :=
  covers_five 579902528 64 8192 prec138_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass138_1)

private def prec138_2 : ℕ := 0x4453534345674667453463333444547444456333436437473744354344533533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_2 : vtest56 580951104 64 8192 prec138_2=true := by decide +kernel
private theorem cert138_2 : Covers 580951104 581999680 :=
  covers_five 580951104 64 8192 prec138_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass138_2)

private def prec138_3 : ℕ := 0x4345343444344343644335337465453434576545343344445535448533343555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_3 : vtest56 581999680 64 8192 prec138_3=true := by decide +kernel
private theorem cert138_3 : Covers 581999680 583048256 :=
  covers_five 581999680 64 8192 prec138_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass138_3)

private theorem cert138 : Covers 578853952 583048256 := (covers_join cert138_0 (covers_join cert138_1 (covers_join cert138_2 cert138_3)))

private def prec139_0 : ℕ := 0x4676534533446733543555464554343445433544443444436533345563343853
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_0 : vtest56 583048256 64 8192 prec139_0=true := by decide +kernel
private theorem cert139_0 : Covers 583048256 584096832 :=
  covers_five 583048256 64 8192 prec139_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass139_0)

private def prec139_1 : ℕ := 0x4353555444534547633345555334446537357355444464533434444445565433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_1 : vtest56 584096832 64 8192 prec139_1=true := by decide +kernel
private theorem cert139_1 : Covers 584096832 585145408 :=
  covers_five 584096832 64 8192 prec139_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass139_1)

private def prec139_2 : ℕ := 0x3555473545445345337444545448533473435345364453565354453444555434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_2 : vtest56 585145408 64 8192 prec139_2=true := by decide +kernel
private theorem cert139_2 : Covers 585145408 586193984 :=
  covers_five 585145408 64 8192 prec139_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass139_2)

private def prec139_3 : ℕ := 0x4433433546544455336534444345544335454344434445346674333764434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_3 : vtest56 586193984 64 8192 prec139_3=true := by decide +kernel
private theorem cert139_3 : Covers 586193984 587242560 :=
  covers_five 586193984 64 8192 prec139_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass139_3)

private theorem cert139 : Covers 583048256 587242560 := (covers_join cert139_0 (covers_join cert139_1 (covers_join cert139_2 cert139_3)))

private def prec140_0 : ℕ := 0x4445344363346744336564434333454435455337553343554456533444434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_0 : vtest56 587242560 64 8192 prec140_0=true := by decide +kernel
private theorem cert140_0 : Covers 587242560 588291136 :=
  covers_five 587242560 64 8192 prec140_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass140_0)

private def prec140_1 : ℕ := 0x344545443356534434567744344543443334456a363434434443344434635436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_1 : vtest56 588291136 64 8192 prec140_1=true := by decide +kernel
private theorem cert140_1 : Covers 588291136 589339712 :=
  covers_five 588291136 64 8192 prec140_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass140_1)

private def prec140_2 : ℕ := 0x4535433353535464544563443555544543443545444833445454535553445536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_2 : vtest56 589339712 64 8192 prec140_2=true := by decide +kernel
private theorem cert140_2 : Covers 589339712 590388288 :=
  covers_five 589339712 64 8192 prec140_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass140_2)

private def prec140_3 : ℕ := 0x3348434345543446343444654444435446434453463534444453544436347434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_3 : vtest56 590388288 64 8192 prec140_3=true := by decide +kernel
private theorem cert140_3 : Covers 590388288 591436864 :=
  covers_five 590388288 64 8192 prec140_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass140_3)

private theorem cert140 : Covers 587242560 591436864 := (covers_join cert140_0 (covers_join cert140_1 (covers_join cert140_2 cert140_3)))

private def prec141_0 : ℕ := 0x3644444373453353385335644535446453358354444344544435444444536856
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_0 : vtest56 591436864 64 8192 prec141_0=true := by decide +kernel
private theorem cert141_0 : Covers 591436864 592485440 :=
  covers_five 591436864 64 8192 prec141_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass141_0)

private def prec141_1 : ℕ := 0x3543633434335346863345434346444444434354443435564534744535345444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_1 : vtest56 592485440 64 8192 prec141_1=true := by decide +kernel
private theorem cert141_1 : Covers 592485440 593534016 :=
  covers_five 592485440 64 8192 prec141_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass141_1)

private def prec141_2 : ℕ := 0x4434643644544444337444834434643434445445433443343433443465433554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_2 : vtest56 593534016 64 8192 prec141_2=true := by decide +kernel
private theorem cert141_2 : Covers 593534016 594582592 :=
  covers_five 593534016 64 8192 prec141_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass141_2)

private def prec141_3 : ℕ := 0x3445553553453466443435345473544446447344464554445445445354435553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_3 : vtest56 594582592 64 8192 prec141_3=true := by decide +kernel
private theorem cert141_3 : Covers 594582592 595631168 :=
  covers_five 594582592 64 8192 prec141_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass141_3)

private theorem cert141 : Covers 591436864 595631168 := (covers_join cert141_0 (covers_join cert141_1 (covers_join cert141_2 cert141_3)))

private def prec142_0 : ℕ := 0x4458353444446345354345354374654464436454664694434374434454354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_0 : vtest56 595631168 64 8192 prec142_0=true := by decide +kernel
private theorem cert142_0 : Covers 595631168 596679744 :=
  covers_five 595631168 64 8192 prec142_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass142_0)

private def prec142_1 : ℕ := 0x4363444444354444456446338533434343743544444453444644466745354445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_1 : vtest56 596679744 64 8192 prec142_1=true := by decide +kernel
private theorem cert142_1 : Covers 596679744 597728320 :=
  covers_five 596679744 64 8192 prec142_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass142_1)

private def prec142_2 : ℕ := 0x3433733334344333353445543463645434445534535443365354537454495456
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_2 : vtest56 597728320 64 8192 prec142_2=true := by decide +kernel
private theorem cert142_2 : Covers 597728320 598776896 :=
  covers_five 597728320 64 8192 prec142_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass142_2)

private def prec142_3 : ℕ := 0x3544543546345354444444354534953454445444555474335344365644553445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_3 : vtest56 598776896 64 8192 prec142_3=true := by decide +kernel
private theorem cert142_3 : Covers 598776896 599825472 :=
  covers_five 598776896 64 8192 prec142_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass142_3)

private theorem cert142 : Covers 595631168 599825472 := (covers_join cert142_0 (covers_join cert142_1 (covers_join cert142_2 cert142_3)))

private def prec143_0 : ℕ := 0x3643a34564534744443543453543444743444583536543436544534558435643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_0 : vtest56 599825472 64 8192 prec143_0=true := by decide +kernel
private theorem cert143_0 : Covers 599825472 600874048 :=
  covers_five 599825472 64 8192 prec143_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass143_0)

private def prec143_1 : ℕ := 0x5464544453544343335456545445555465454535645453354434444454345544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_1 : vtest56 600874048 64 8192 prec143_1=true := by decide +kernel
private theorem cert143_1 : Covers 600874048 601922624 :=
  covers_five 600874048 64 8192 prec143_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass143_1)

private def prec143_2 : ℕ := 0x4564455344445354344365344444453544444333545455433544444344354663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_2 : vtest56 601922624 64 8192 prec143_2=true := by decide +kernel
private theorem cert143_2 : Covers 601922624 602971200 :=
  covers_five 601922624 64 8192 prec143_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass143_2)

private def prec143_3 : ℕ := 0x5545543443434443344453445435644443553443333364444444644544455444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_3 : vtest56 602971200 64 8192 prec143_3=true := by decide +kernel
private theorem cert143_3 : Covers 602971200 604019776 :=
  covers_five 602971200 64 8192 prec143_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass143_3)

private theorem cert143 : Covers 599825472 604019776 := (covers_join cert143_0 (covers_join cert143_1 (covers_join cert143_2 cert143_3)))

private def prec144_0 : ℕ := 0x4434554445446443566443443453344444634454433444474544336334353435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_0 : vtest56 604019776 64 8192 prec144_0=true := by decide +kernel
private theorem cert144_0 : Covers 604019776 605068352 :=
  covers_five 604019776 64 8192 prec144_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass144_0)

private def prec144_1 : ℕ := 0x4434563457443433646444444534437343445646444436734335554444643344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_1 : vtest56 605068352 64 8192 prec144_1=true := by decide +kernel
private theorem cert144_1 : Covers 605068352 606116928 :=
  covers_five 605068352 64 8192 prec144_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass144_1)

private def prec144_2 : ℕ := 0x3334636335544346355434343353444446437463448335444333575445547463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_2 : vtest56 606116928 64 8192 prec144_2=true := by decide +kernel
private theorem cert144_2 : Covers 606116928 607165504 :=
  covers_five 606116928 64 8192 prec144_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass144_2)

private def prec144_3 : ℕ := 0x4454854534355544434445454536453444443354444535433554455446454554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_3 : vtest56 607165504 64 8192 prec144_3=true := by decide +kernel
private theorem cert144_3 : Covers 607165504 608214080 :=
  covers_five 607165504 64 8192 prec144_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass144_3)

private theorem cert144 : Covers 604019776 608214080 := (covers_join cert144_0 (covers_join cert144_1 (covers_join cert144_2 cert144_3)))

private def prec145_0 : ℕ := 0x5635454444844445457365445466635345445636433433444344554433343445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_0 : vtest56 608214080 64 8192 prec145_0=true := by decide +kernel
private theorem cert145_0 : Covers 608214080 609262656 :=
  covers_five 608214080 64 8192 prec145_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass145_0)

private def prec145_1 : ℕ := 0x3455558454445444364453444555335334553555343434556444544634446433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_1 : vtest56 609262656 64 8192 prec145_1=true := by decide +kernel
private theorem cert145_1 : Covers 609262656 610311232 :=
  covers_five 609262656 64 8192 prec145_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass145_1)

private def prec145_2 : ℕ := 0x5343754544464564453543446434443443444344544346544644344463744534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_2 : vtest56 610311232 64 8192 prec145_2=true := by decide +kernel
private theorem cert145_2 : Covers 610311232 611359808 :=
  covers_five 610311232 64 8192 prec145_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass145_2)

private def prec145_3 : ℕ := 0x3544544445333345458554455646545445436664444353544544344443434435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_3 : vtest56 611359808 64 8192 prec145_3=true := by decide +kernel
private theorem cert145_3 : Covers 611359808 612408384 :=
  covers_five 611359808 64 8192 prec145_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass145_3)

private theorem cert145 : Covers 608214080 612408384 := (covers_join cert145_0 (covers_join cert145_1 (covers_join cert145_2 cert145_3)))

private def prec146_0 : ℕ := 0x5345343434566444485543433354445345554455444543544545643444453455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_0 : vtest56 612408384 64 8192 prec146_0=true := by decide +kernel
private theorem cert146_0 : Covers 612408384 613456960 :=
  covers_five 612408384 64 8192 prec146_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass146_0)

private def prec146_1 : ℕ := 0x3444453345345434444445434573483354444554544334444466354453436454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_1 : vtest56 613456960 64 8192 prec146_1=true := by decide +kernel
private theorem cert146_1 : Covers 613456960 614505536 :=
  covers_five 613456960 64 8192 prec146_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass146_1)

private def prec146_2 : ℕ := 0x4454363534643455455553444534545333443345344345646435635445555563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_2 : vtest56 614505536 64 8192 prec146_2=true := by decide +kernel
private theorem cert146_2 : Covers 614505536 615554112 :=
  covers_five 614505536 64 8192 prec146_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass146_2)

private def prec146_3 : ℕ := 0x43434444344345573553455535433454544456a3434444443564544353337534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_3 : vtest56 615554112 64 8192 prec146_3=true := by decide +kernel
private theorem cert146_3 : Covers 615554112 616602688 :=
  covers_five 615554112 64 8192 prec146_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass146_3)

private theorem cert146 : Covers 612408384 616602688 := (covers_join cert146_0 (covers_join cert146_1 (covers_join cert146_2 cert146_3)))

private def prec147_0 : ℕ := 0x4433446444444434644544453336544445643344454554446443345374553443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_0 : vtest56 616602688 64 8192 prec147_0=true := by decide +kernel
private theorem cert147_0 : Covers 616602688 617651264 :=
  covers_five 616602688 64 8192 prec147_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass147_0)

private def prec147_1 : ℕ := 0x4433434443356555454444534434454543344543644334454446454364653346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_1 : vtest56 617651264 64 8192 prec147_1=true := by decide +kernel
private theorem cert147_1 : Covers 617651264 618699840 :=
  covers_five 617651264 64 8192 prec147_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass147_1)

private def prec147_2 : ℕ := 0x4555334555545454535556535434834455654445355345453465634553434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_2 : vtest56 618699840 64 8192 prec147_2=true := by decide +kernel
private theorem cert147_2 : Covers 618699840 619748416 :=
  covers_five 618699840 64 8192 prec147_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass147_2)

private def prec147_3 : ℕ := 0x6445444333354553443536556344473364553553463445553735355444465543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_3 : vtest56 619748416 64 8192 prec147_3=true := by decide +kernel
private theorem cert147_3 : Covers 619748416 620796992 :=
  covers_five 619748416 64 8192 prec147_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass147_3)

private theorem cert147 : Covers 616602688 620796992 := (covers_join cert147_0 (covers_join cert147_1 (covers_join cert147_2 cert147_3)))

private def prec148_0 : ℕ := 0x5556554666554555434344653354456344644545443365334435667434338733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_0 : vtest56 620796992 64 8192 prec148_0=true := by decide +kernel
private theorem cert148_0 : Covers 620796992 621845568 :=
  covers_five 620796992 64 8192 prec148_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass148_0)

private def prec148_1 : ℕ := 0x3334554453444474444455453443545354443343443454434354436443554436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_1 : vtest56 621845568 64 8192 prec148_1=true := by decide +kernel
private theorem cert148_1 : Covers 621845568 622894144 :=
  covers_five 621845568 64 8192 prec148_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass148_1)

private def prec148_2 : ℕ := 0x4444454454553345335443464354433454545433545335443363354434358444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_2 : vtest56 622894144 64 8192 prec148_2=true := by decide +kernel
private theorem cert148_2 : Covers 622894144 623942720 :=
  covers_five 622894144 64 8192 prec148_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass148_2)

private def prec148_3 : ℕ := 0x3355345335644653437764353457435645553346555456433543444444445554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_3 : vtest56 623942720 64 8192 prec148_3=true := by decide +kernel
private theorem cert148_3 : Covers 623942720 624991296 :=
  covers_five 623942720 64 8192 prec148_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass148_3)

private theorem cert148 : Covers 620796992 624991296 := (covers_join cert148_0 (covers_join cert148_1 (covers_join cert148_2 cert148_3)))

private def prec149_0 : ℕ := 0x4753333365335453434544453455444454464443544455444455544335344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_0 : vtest56 624991296 64 8192 prec149_0=true := by decide +kernel
private theorem cert149_0 : Covers 624991296 626039872 :=
  covers_five 624991296 64 8192 prec149_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass149_0)

private def prec149_1 : ℕ := 0x4443346533534456544344344634846443344445444444743343473534356345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_1 : vtest56 626039872 64 8192 prec149_1=true := by decide +kernel
private theorem cert149_1 : Covers 626039872 627088448 :=
  covers_five 626039872 64 8192 prec149_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass149_1)

private def prec149_2 : ℕ := 0x4445446455434333454343554444445445554543543566334555355443345443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_2 : vtest56 627088448 64 8192 prec149_2=true := by decide +kernel
private theorem cert149_2 : Covers 627088448 628137024 :=
  covers_five 627088448 64 8192 prec149_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass149_2)

private def prec149_3 : ℕ := 0x3434344564853554434445444465445634456433454343544353455333444554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_3 : vtest56 628137024 64 8192 prec149_3=true := by decide +kernel
private theorem cert149_3 : Covers 628137024 629185600 :=
  covers_five 628137024 64 8192 prec149_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass149_3)

private theorem cert149 : Covers 624991296 629185600 := (covers_join cert149_0 (covers_join cert149_1 (covers_join cert149_2 cert149_3)))

private def prec150_0 : ℕ := 0x5434443443344555344534544445444434536544534763454444545443444444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_0 : vtest56 629185600 64 8192 prec150_0=true := by decide +kernel
private theorem cert150_0 : Covers 629185600 630234176 :=
  covers_five 629185600 64 8192 prec150_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass150_0)

private def prec150_1 : ℕ := 0x6534453453444444465543333444444444445434445455344664445455556546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_1 : vtest56 630234176 64 8192 prec150_1=true := by decide +kernel
private theorem cert150_1 : Covers 630234176 631282752 :=
  covers_five 630234176 64 8192 prec150_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass150_1)

private def prec150_2 : ℕ := 0x3443645344544444454445544354644554444674364465455444545446456345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_2 : vtest56 631282752 64 8192 prec150_2=true := by decide +kernel
private theorem cert150_2 : Covers 631282752 632331328 :=
  covers_five 631282752 64 8192 prec150_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass150_2)

private def prec150_3 : ℕ := 0x4464464444434434553434644343743544553444443444635453454444354538
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_3 : vtest56 632331328 64 8192 prec150_3=true := by decide +kernel
private theorem cert150_3 : Covers 632331328 633379904 :=
  covers_five 632331328 64 8192 prec150_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass150_3)

private theorem cert150 : Covers 629185600 633379904 := (covers_join cert150_0 (covers_join cert150_1 (covers_join cert150_2 cert150_3)))

private def prec151_0 : ℕ := 0x4355334464366455433435453447543344543475345464745335434674645643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_0 : vtest56 633379904 64 8192 prec151_0=true := by decide +kernel
private theorem cert151_0 : Covers 633379904 634428480 :=
  covers_five 633379904 64 8192 prec151_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass151_0)

private def prec151_1 : ℕ := 0x4454353343345453343434344433344346434454344443533434364335456444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_1 : vtest56 634428480 64 8192 prec151_1=true := by decide +kernel
private theorem cert151_1 : Covers 634428480 635477056 :=
  covers_five 634428480 64 8192 prec151_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass151_1)

private def prec151_2 : ℕ := 0x453434535563343544344344454454754344444335454434335334c435445584
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_2 : vtest56 635477056 64 8192 prec151_2=true := by decide +kernel
private theorem cert151_2 : Covers 635477056 636525632 :=
  covers_five 635477056 64 8192 prec151_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass151_2)

private def prec151_3 : ℕ := 0x4643433433334344433434833444444446435435453535443655354455445434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_3 : vtest56 636525632 64 8192 prec151_3=true := by decide +kernel
private theorem cert151_3 : Covers 636525632 637574208 :=
  covers_five 636525632 64 8192 prec151_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass151_3)

private theorem cert151 : Covers 633379904 637574208 := (covers_join cert151_0 (covers_join cert151_1 (covers_join cert151_2 cert151_3)))

private def prec152_0 : ℕ := 0x3336454345434574445545745433435344344443444334443457435464553453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_0 : vtest56 637574208 64 8192 prec152_0=true := by decide +kernel
private theorem cert152_0 : Covers 637574208 638622784 :=
  covers_five 637574208 64 8192 prec152_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass152_0)

private def prec152_1 : ℕ := 0x5565445355444643445465454544644356346645435354344344454435437453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_1 : vtest56 638622784 64 8192 prec152_1=true := by decide +kernel
private theorem cert152_1 : Covers 638622784 639671360 :=
  covers_five 638622784 64 8192 prec152_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass152_1)

private def prec152_2 : ℕ := 0x4435545353444454453453547653634435544433563356443476453554344464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_2 : vtest56 639671360 64 8192 prec152_2=true := by decide +kernel
private theorem cert152_2 : Covers 639671360 640719936 :=
  covers_five 639671360 64 8192 prec152_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass152_2)

private def prec152_3 : ℕ := 0x6355447445535345455344535443546347356444633545445545545444654733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_3 : vtest56 640719936 64 8192 prec152_3=true := by decide +kernel
private theorem cert152_3 : Covers 640719936 641768512 :=
  covers_five 640719936 64 8192 prec152_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass152_3)

private theorem cert152 : Covers 637574208 641768512 := (covers_join cert152_0 (covers_join cert152_1 (covers_join cert152_2 cert152_3)))

private def prec153_0 : ℕ := 0x4443334444554455446446454434453384547444353344454355354438444446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_0 : vtest56 641768512 64 8192 prec153_0=true := by decide +kernel
private theorem cert153_0 : Covers 641768512 642817088 :=
  covers_five 641768512 64 8192 prec153_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass153_0)

private def prec153_1 : ℕ := 0x3475453543443353435454345474554364353543454345454544564344644454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_1 : vtest56 642817088 64 8192 prec153_1=true := by decide +kernel
private theorem cert153_1 : Covers 642817088 643865664 :=
  covers_five 642817088 64 8192 prec153_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass153_1)

private def prec153_2 : ℕ := 0x5454444435553444336435544464454464454565447553434456444445533345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_2 : vtest56 643865664 64 8192 prec153_2=true := by decide +kernel
private theorem cert153_2 : Covers 643865664 644914240 :=
  covers_five 643865664 64 8192 prec153_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass153_2)

private def prec153_3 : ℕ := 0x4335674457657554454464456444535565355565333343493454543335535345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_3 : vtest56 644914240 64 8192 prec153_3=true := by decide +kernel
private theorem cert153_3 : Covers 644914240 645962816 :=
  covers_five 644914240 64 8192 prec153_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass153_3)

private theorem cert153 : Covers 641768512 645962816 := (covers_join cert153_0 (covers_join cert153_1 (covers_join cert153_2 cert153_3)))

private def prec154_0 : ℕ := 0x5844355534454355445474338545545445436347353444537533535464335345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_0 : vtest56 645962816 64 8192 prec154_0=true := by decide +kernel
private theorem cert154_0 : Covers 645962816 647011392 :=
  covers_five 645962816 64 8192 prec154_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass154_0)

private def prec154_1 : ℕ := 0x5355455344647454544465335443533435445334445434445444545534544553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_1 : vtest56 647011392 64 8192 prec154_1=true := by decide +kernel
private theorem cert154_1 : Covers 647011392 648059968 :=
  covers_five 647011392 64 8192 prec154_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass154_1)

private def prec154_2 : ℕ := 0x4344444336534444464445743554544336563353443343344443544533455353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_2 : vtest56 648059968 64 8192 prec154_2=true := by decide +kernel
private theorem cert154_2 : Covers 648059968 649108544 :=
  covers_five 648059968 64 8192 prec154_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass154_2)

private def prec154_3 : ℕ := 0x4443345363453445434644664545365534336444944543686536433364655364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_3 : vtest56 649108544 64 8192 prec154_3=true := by decide +kernel
private theorem cert154_3 : Covers 649108544 650157120 :=
  covers_five 649108544 64 8192 prec154_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass154_3)

private theorem cert154 : Covers 645962816 650157120 := (covers_join cert154_0 (covers_join cert154_1 (covers_join cert154_2 cert154_3)))

private def prec155_0 : ℕ := 0x353444444454455444343843454336354645646444444466344a444554374434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_0 : vtest56 650157120 64 8192 prec155_0=true := by decide +kernel
private theorem cert155_0 : Covers 650157120 651205696 :=
  covers_five 650157120 64 8192 prec155_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass155_0)

private def prec155_1 : ℕ := 0x4437544454465547356456353445353344434564455443445444453563435344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_1 : vtest56 651205696 64 8192 prec155_1=true := by decide +kernel
private theorem cert155_1 : Covers 651205696 652254272 :=
  covers_five 651205696 64 8192 prec155_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass155_1)

private def prec155_2 : ℕ := 0x4344534555433656453347534649443447445434654534468444344433436354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_2 : vtest56 652254272 64 8192 prec155_2=true := by decide +kernel
private theorem cert155_2 : Covers 652254272 653302848 :=
  covers_five 652254272 64 8192 prec155_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass155_2)

private def prec155_3 : ℕ := 0x5a45444445445544643434544454334553445333345433543746644457544335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_3 : vtest56 653302848 64 8192 prec155_3=true := by decide +kernel
private theorem cert155_3 : Covers 653302848 654351424 :=
  covers_five 653302848 64 8192 prec155_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass155_3)

private theorem cert155 : Covers 650157120 654351424 := (covers_join cert155_0 (covers_join cert155_1 (covers_join cert155_2 cert155_3)))

private def prec156_0 : ℕ := 0x4454544555446364533433453553435535663645344454434554655553435544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_0 : vtest56 654351424 64 8192 prec156_0=true := by decide +kernel
private theorem cert156_0 : Covers 654351424 655400000 :=
  covers_five 654351424 64 8192 prec156_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass156_0)

private def prec156_1 : ℕ := 0x4454365334543444555343444356454353343833344564546454555454454343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_1 : vtest56 655400000 64 8192 prec156_1=true := by decide +kernel
private theorem cert156_1 : Covers 655400000 656448576 :=
  covers_five 655400000 64 8192 prec156_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass156_1)

private def prec156_2 : ℕ := 0x4453567553434346434654444543444445334344444443454555644564544434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_2 : vtest56 656448576 64 8192 prec156_2=true := by decide +kernel
private theorem cert156_2 : Covers 656448576 657497152 :=
  covers_five 656448576 64 8192 prec156_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass156_2)

private def prec156_3 : ℕ := 0x4435664335458444444543343463544544634643437643546584455645343336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_3 : vtest56 657497152 64 8192 prec156_3=true := by decide +kernel
private theorem cert156_3 : Covers 657497152 658545728 :=
  covers_five 657497152 64 8192 prec156_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass156_3)

private theorem cert156 : Covers 654351424 658545728 := (covers_join cert156_0 (covers_join cert156_1 (covers_join cert156_2 cert156_3)))

private def prec157_0 : ℕ := 0x4434446434454454644644354445444735453553664434435556545453664765
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_0 : vtest56 658545728 64 8192 prec157_0=true := by decide +kernel
private theorem cert157_0 : Covers 658545728 659594304 :=
  covers_five 658545728 64 8192 prec157_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass157_0)

private def prec157_1 : ℕ := 0x4436353355545454555474436535644435544334333363654447454554485753
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_1 : vtest56 659594304 64 8192 prec157_1=true := by decide +kernel
private theorem cert157_1 : Covers 659594304 660642880 :=
  covers_five 659594304 64 8192 prec157_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass157_1)

private def prec157_2 : ℕ := 0x3543343444654743444443364444435534443654344436435535764445443835
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_2 : vtest56 660642880 64 8192 prec157_2=true := by decide +kernel
private theorem cert157_2 : Covers 660642880 661691456 :=
  covers_five 660642880 64 8192 prec157_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass157_2)

private def prec157_3 : ℕ := 0x4444444344443364454455537545643355443343546453564454535346436454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_3 : vtest56 661691456 64 8192 prec157_3=true := by decide +kernel
private theorem cert157_3 : Covers 661691456 662740032 :=
  covers_five 661691456 64 8192 prec157_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass157_3)

private theorem cert157 : Covers 658545728 662740032 := (covers_join cert157_0 (covers_join cert157_1 (covers_join cert157_2 cert157_3)))

private def prec158_0 : ℕ := 0x4453563345443334545347436443434443445544453443344553484344574455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_0 : vtest56 662740032 64 8192 prec158_0=true := by decide +kernel
private theorem cert158_0 : Covers 662740032 663788608 :=
  covers_five 662740032 64 8192 prec158_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass158_0)

private def prec158_1 : ℕ := 0x4453553554533543334364674345465433343553466555355543554335546654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_1 : vtest56 663788608 64 8192 prec158_1=true := by decide +kernel
private theorem cert158_1 : Covers 663788608 664837184 :=
  covers_five 663788608 64 8192 prec158_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass158_1)

private def prec158_2 : ℕ := 0x5444553555445733333433334464444745353443444364345445645444545334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_2 : vtest56 664837184 64 8192 prec158_2=true := by decide +kernel
private theorem cert158_2 : Covers 664837184 665885760 :=
  covers_five 664837184 64 8192 prec158_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass158_2)

private def prec158_3 : ℕ := 0x3447444444435443354547444663445454445544545443435434354534544544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_3 : vtest56 665885760 64 8192 prec158_3=true := by decide +kernel
private theorem cert158_3 : Covers 665885760 666934336 :=
  covers_five 665885760 64 8192 prec158_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass158_3)

private theorem cert158 : Covers 662740032 666934336 := (covers_join cert158_0 (covers_join cert158_1 (covers_join cert158_2 cert158_3)))

private def prec159_0 : ℕ := 0x4445364343446635437546454453644444554757344336544535434435453343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_0 : vtest56 666934336 64 8192 prec159_0=true := by decide +kernel
private theorem cert159_0 : Covers 666934336 667982912 :=
  covers_five 666934336 64 8192 prec159_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass159_0)

private def prec159_1 : ℕ := 0x5345433435353555456435535843434543364454444554535344433335445634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_1 : vtest56 667982912 64 8192 prec159_1=true := by decide +kernel
private theorem cert159_1 : Covers 667982912 669031488 :=
  covers_five 667982912 64 8192 prec159_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass159_1)

private def prec159_2 : ℕ := 0x7534553456644754334546645544344543443364443435533346443345355333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_2 : vtest56 669031488 64 8192 prec159_2=true := by decide +kernel
private theorem cert159_2 : Covers 669031488 670080064 :=
  covers_five 669031488 64 8192 prec159_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass159_2)

private def prec159_3 : ℕ := 0x5444444444544563433444443356446434534463445345334455535335644664
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_3 : vtest56 670080064 64 8192 prec159_3=true := by decide +kernel
private theorem cert159_3 : Covers 670080064 671128640 :=
  covers_five 670080064 64 8192 prec159_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass159_3)

private theorem cert159 : Covers 666934336 671128640 := (covers_join cert159_0 (covers_join cert159_1 (covers_join cert159_2 cert159_3)))

private def prec160_0 : ℕ := 0x4345356455473456335465434855444445454433373444443344345456456353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_0 : vtest56 671128640 64 8192 prec160_0=true := by decide +kernel
private theorem cert160_0 : Covers 671128640 672177216 :=
  covers_five 671128640 64 8192 prec160_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass160_0)

private def prec160_1 : ℕ := 0x3444484443433473455364434353453444454546433654435445475344444355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_1 : vtest56 672177216 64 8192 prec160_1=true := by decide +kernel
private theorem cert160_1 : Covers 672177216 673225792 :=
  covers_five 672177216 64 8192 prec160_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass160_1)

private def prec160_2 : ℕ := 0x4555553574553444465533444545544463343444445536535744445444354445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_2 : vtest56 673225792 64 8192 prec160_2=true := by decide +kernel
private theorem cert160_2 : Covers 673225792 674274368 :=
  covers_five 673225792 64 8192 prec160_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass160_2)

private def prec160_3 : ℕ := 0x5533554334656475353555464574453543443535445446454454456633433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_3 : vtest56 674274368 64 8192 prec160_3=true := by decide +kernel
private theorem cert160_3 : Covers 674274368 675322944 :=
  covers_five 674274368 64 8192 prec160_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass160_3)

private theorem cert160 : Covers 671128640 675322944 := (covers_join cert160_0 (covers_join cert160_1 (covers_join cert160_2 cert160_3)))

private def prec161_0 : ℕ := 0x5333445544546438438374344434345545573454346454534443454445444343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_0 : vtest56 675322944 64 8192 prec161_0=true := by decide +kernel
private theorem cert161_0 : Covers 675322944 676371520 :=
  covers_five 675322944 64 8192 prec161_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass161_0)

private def prec161_1 : ℕ := 0x4644456534465553433543545433345457445745453374645435554454553555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_1 : vtest56 676371520 64 8192 prec161_1=true := by decide +kernel
private theorem cert161_1 : Covers 676371520 677420096 :=
  covers_five 676371520 64 8192 prec161_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass161_1)

private def prec161_2 : ℕ := 0x3443435435435473654433344744445463434446334446555474754333444455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_2 : vtest56 677420096 64 8192 prec161_2=true := by decide +kernel
private theorem cert161_2 : Covers 677420096 678468672 :=
  covers_five 677420096 64 8192 prec161_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass161_2)

private def prec161_3 : ℕ := 0x3354444344366354643444446445345465434345643635364455344435434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_3 : vtest56 678468672 64 8192 prec161_3=true := by decide +kernel
private theorem cert161_3 : Covers 678468672 679517248 :=
  covers_five 678468672 64 8192 prec161_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass161_3)

private theorem cert161 : Covers 675322944 679517248 := (covers_join cert161_0 (covers_join cert161_1 (covers_join cert161_2 cert161_3)))

private def prec162_0 : ℕ := 0x3444554343544346443463534444464445354443445433543734533544443446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_0 : vtest56 679517248 64 8192 prec162_0=true := by decide +kernel
private theorem cert162_0 : Covers 679517248 680565824 :=
  covers_five 679517248 64 8192 prec162_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass162_0)

private def prec162_1 : ℕ := 0x4434565335454445465473454444744443555443443543344655446444543445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_1 : vtest56 680565824 64 8192 prec162_1=true := by decide +kernel
private theorem cert162_1 : Covers 680565824 681614400 :=
  covers_five 680565824 64 8192 prec162_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass162_1)

private def prec162_2 : ℕ := 0x3634434454434435636343453333378354334343554554656364543445333553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_2 : vtest56 681614400 64 8192 prec162_2=true := by decide +kernel
private theorem cert162_2 : Covers 681614400 682662976 :=
  covers_five 681614400 64 8192 prec162_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass162_2)

private def prec162_3 : ℕ := 0x3535444444453555445435454344543453334439566334334533943355435633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_3 : vtest56 682662976 64 8192 prec162_3=true := by decide +kernel
private theorem cert162_3 : Covers 682662976 683711552 :=
  covers_five 682662976 64 8192 prec162_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass162_3)

private theorem cert162 : Covers 679517248 683711552 := (covers_join cert162_0 (covers_join cert162_1 (covers_join cert162_2 cert162_3)))

private def prec163_0 : ℕ := 0x5345545454564344554535444654536444534445545433336543444444454463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_0 : vtest56 683711552 64 8192 prec163_0=true := by decide +kernel
private theorem cert163_0 : Covers 683711552 684760128 :=
  covers_five 683711552 64 8192 prec163_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass163_0)

private def prec163_1 : ℕ := 0x5555434346336334433533435466555446355434353444355354553643543553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_1 : vtest56 684760128 64 8192 prec163_1=true := by decide +kernel
private theorem cert163_1 : Covers 684760128 685808704 :=
  covers_five 684760128 64 8192 prec163_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass163_1)

private def prec163_2 : ℕ := 0x4444645644355366555453434455353464644456433546444435444745543454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_2 : vtest56 685808704 64 8192 prec163_2=true := by decide +kernel
private theorem cert163_2 : Covers 685808704 686857280 :=
  covers_five 685808704 64 8192 prec163_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass163_2)

private def prec163_3 : ℕ := 0x5347335363343445435734655445433454344435444547353444543346446356
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_3 : vtest56 686857280 64 8192 prec163_3=true := by decide +kernel
private theorem cert163_3 : Covers 686857280 687905856 :=
  covers_five 686857280 64 8192 prec163_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass163_3)

private theorem cert163 : Covers 683711552 687905856 := (covers_join cert163_0 (covers_join cert163_1 (covers_join cert163_2 cert163_3)))

private def prec164_0 : ℕ := 0x4544744434554363644335453434495554444445536454443534545543534534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_0 : vtest56 687905856 64 8192 prec164_0=true := by decide +kernel
private theorem cert164_0 : Covers 687905856 688954432 :=
  covers_five 687905856 64 8192 prec164_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass164_0)

private def prec164_1 : ℕ := 0x3545433533344355347544334443755455363445343455843453484445394435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_1 : vtest56 688954432 64 8192 prec164_1=true := by decide +kernel
private theorem cert164_1 : Covers 688954432 690003008 :=
  covers_five 688954432 64 8192 prec164_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass164_1)

private def prec164_2 : ℕ := 0x3644356355453344444334354465443645845454444555445774345343654354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_2 : vtest56 690003008 64 8192 prec164_2=true := by decide +kernel
private theorem cert164_2 : Covers 690003008 691051584 :=
  covers_five 690003008 64 8192 prec164_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass164_2)

private def prec164_3 : ℕ := 0x4445555344463334444453346347355665545445336647643843543444433544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_3 : vtest56 691051584 64 8192 prec164_3=true := by decide +kernel
private theorem cert164_3 : Covers 691051584 692100160 :=
  covers_five 691051584 64 8192 prec164_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass164_3)

private theorem cert164 : Covers 687905856 692100160 := (covers_join cert164_0 (covers_join cert164_1 (covers_join cert164_2 cert164_3)))

private def prec165_0 : ℕ := 0x3344444344555344536335464445544346646445543443444433344454453345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_0 : vtest56 692100160 64 8192 prec165_0=true := by decide +kernel
private theorem cert165_0 : Covers 692100160 693148736 :=
  covers_five 692100160 64 8192 prec165_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass165_0)

private def prec165_1 : ℕ := 0x4443643435553733538545344535563444346464644744355443454546564433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_1 : vtest56 693148736 64 8192 prec165_1=true := by decide +kernel
private theorem cert165_1 : Covers 693148736 694197312 :=
  covers_five 693148736 64 8192 prec165_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass165_1)

private def prec165_2 : ℕ := 0x5545554583654465534553536555544834433543333344434335465445343345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_2 : vtest56 694197312 64 8192 prec165_2=true := by decide +kernel
private theorem cert165_2 : Covers 694197312 695245888 :=
  covers_five 694197312 64 8192 prec165_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass165_2)

private def prec165_3 : ℕ := 0x4346354443634435544474445443445543436344454445444334943554473334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_3 : vtest56 695245888 64 8192 prec165_3=true := by decide +kernel
private theorem cert165_3 : Covers 695245888 696294464 :=
  covers_five 695245888 64 8192 prec165_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass165_3)

private theorem cert165 : Covers 692100160 696294464 := (covers_join cert165_0 (covers_join cert165_1 (covers_join cert165_2 cert165_3)))

private def prec166_0 : ℕ := 0x4353343543473437445344356535553456443634534546454434554456643354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_0 : vtest56 696294464 64 8192 prec166_0=true := by decide +kernel
private theorem cert166_0 : Covers 696294464 697343040 :=
  covers_five 696294464 64 8192 prec166_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass166_0)

private def prec166_1 : ℕ := 0x3544556433536855654458434345344544555544454564347445554343346546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_1 : vtest56 697343040 64 8192 prec166_1=true := by decide +kernel
private theorem cert166_1 : Covers 697343040 698391616 :=
  covers_five 697343040 64 8192 prec166_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass166_1)

private def prec166_2 : ℕ := 0x3454433345434443345445444344653454444534644433345554543545453634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_2 : vtest56 698391616 64 8192 prec166_2=true := by decide +kernel
private theorem cert166_2 : Covers 698391616 699440192 :=
  covers_five 698391616 64 8192 prec166_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass166_2)

private def prec166_3 : ℕ := 0x4434633545436453354844444456444634444544634574356636345774455434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_3 : vtest56 699440192 64 8192 prec166_3=true := by decide +kernel
private theorem cert166_3 : Covers 699440192 700488768 :=
  covers_five 699440192 64 8192 prec166_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass166_3)

private theorem cert166 : Covers 696294464 700488768 := (covers_join cert166_0 (covers_join cert166_1 (covers_join cert166_2 cert166_3)))

private def prec167_0 : ℕ := 0x4664644443554554565536645435445454544343653345545335344343453354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_0 : vtest56 700488768 64 8192 prec167_0=true := by decide +kernel
private theorem cert167_0 : Covers 700488768 701537344 :=
  covers_five 700488768 64 8192 prec167_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass167_0)

private def prec167_1 : ℕ := 0x4436466465434353434455354443645534437645463443344343433633533343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_1 : vtest56 701537344 64 8192 prec167_1=true := by decide +kernel
private theorem cert167_1 : Covers 701537344 702585920 :=
  covers_five 701537344 64 8192 prec167_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass167_1)

private def prec167_2 : ℕ := 0x6453474654444346434353554364445573446344364435336533434553445544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_2 : vtest56 702585920 64 8192 prec167_2=true := by decide +kernel
private theorem cert167_2 : Covers 702585920 703634496 :=
  covers_five 702585920 64 8192 prec167_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass167_2)

private def prec167_3 : ℕ := 0x5435654354433545444544453444547444354354454445343443575533334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_3 : vtest56 703634496 64 8192 prec167_3=true := by decide +kernel
private theorem cert167_3 : Covers 703634496 704683072 :=
  covers_five 703634496 64 8192 prec167_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass167_3)

private theorem cert167 : Covers 700488768 704683072 := (covers_join cert167_0 (covers_join cert167_1 (covers_join cert167_2 cert167_3)))

private def prec168_0 : ℕ := 0x4657534463444446445347454534555533435563534445565733565454543444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_0 : vtest56 704683072 64 8192 prec168_0=true := by decide +kernel
private theorem cert168_0 : Covers 704683072 705731648 :=
  covers_five 704683072 64 8192 prec168_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass168_0)

private def prec168_1 : ℕ := 0x4436344543364374444355447433545344554563845464553346653536344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_1 : vtest56 705731648 64 8192 prec168_1=true := by decide +kernel
private theorem cert168_1 : Covers 705731648 706780224 :=
  covers_five 705731648 64 8192 prec168_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass168_1)

private def prec168_2 : ℕ := 0x6445354344455545754435345633467534464454554353353454434365533455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_2 : vtest56 706780224 64 8192 prec168_2=true := by decide +kernel
private theorem cert168_2 : Covers 706780224 707828800 :=
  covers_five 706780224 64 8192 prec168_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass168_2)

private def prec168_3 : ℕ := 0x5455434333444444443356443446353655435654435344343345544645545453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_3 : vtest56 707828800 64 8192 prec168_3=true := by decide +kernel
private theorem cert168_3 : Covers 707828800 708877376 :=
  covers_five 707828800 64 8192 prec168_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass168_3)

private theorem cert168 : Covers 704683072 708877376 := (covers_join cert168_0 (covers_join cert168_1 (covers_join cert168_2 cert168_3)))

private def prec169_0 : ℕ := 0x4345534455454533333355565444454566435567444534434334645646433635
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_0 : vtest56 708877376 64 8192 prec169_0=true := by decide +kernel
private theorem cert169_0 : Covers 708877376 709925952 :=
  covers_five 708877376 64 8192 prec169_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass169_0)

private def prec169_1 : ℕ := 0x5443345545636443447643456384535455543635634446435343444556453545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_1 : vtest56 709925952 64 8192 prec169_1=true := by decide +kernel
private theorem cert169_1 : Covers 709925952 710974528 :=
  covers_five 709925952 64 8192 prec169_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass169_1)

private def prec169_2 : ℕ := 0x6664436536454345553544444335556533443443465553434755553444657647
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_2 : vtest56 710974528 64 8192 prec169_2=true := by decide +kernel
private theorem cert169_2 : Covers 710974528 712023104 :=
  covers_five 710974528 64 8192 prec169_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass169_2)

private def prec169_3 : ℕ := 0x3434334645544344344345455444455535336645444544545544373335454335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_3 : vtest56 712023104 64 8192 prec169_3=true := by decide +kernel
private theorem cert169_3 : Covers 712023104 713071680 :=
  covers_five 712023104 64 8192 prec169_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass169_3)

private theorem cert169 : Covers 708877376 713071680 := (covers_join cert169_0 (covers_join cert169_1 (covers_join cert169_2 cert169_3)))

private def prec170_0 : ℕ := 0x3336543433764644553654435785857645453534435545447363443574433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_0 : vtest56 713071680 64 8192 prec170_0=true := by decide +kernel
private theorem cert170_0 : Covers 713071680 714120256 :=
  covers_five 713071680 64 8192 prec170_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass170_0)

private def prec170_1 : ℕ := 0x4353454564545355448353445444545344355534446436365353345694555345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_1 : vtest56 714120256 64 8192 prec170_1=true := by decide +kernel
private theorem cert170_1 : Covers 714120256 715168832 :=
  covers_five 714120256 64 8192 prec170_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass170_1)

private def prec170_2 : ℕ := 0x3343355343454545545446544433553447434456346464384646754564553644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_2 : vtest56 715168832 64 8192 prec170_2=true := by decide +kernel
private theorem cert170_2 : Covers 715168832 716217408 :=
  covers_five 715168832 64 8192 prec170_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass170_2)

private def prec170_3 : ℕ := 0x3534543434346444435463443353454553546434554444354555434453444534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_3 : vtest56 716217408 64 8192 prec170_3=true := by decide +kernel
private theorem cert170_3 : Covers 716217408 717265984 :=
  covers_five 716217408 64 8192 prec170_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass170_3)

private theorem cert170 : Covers 713071680 717265984 := (covers_join cert170_0 (covers_join cert170_1 (covers_join cert170_2 cert170_3)))

private def prec171_0 : ℕ := 0x5545444635344554443355436346474456344535444346545345544553344644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_0 : vtest56 717265984 64 8192 prec171_0=true := by decide +kernel
private theorem cert171_0 : Covers 717265984 718314560 :=
  covers_five 717265984 64 8192 prec171_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass171_0)

private def prec171_1 : ℕ := 0x4354355353535464344436443444433434435336744344334434543445457453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_1 : vtest56 718314560 64 8192 prec171_1=true := by decide +kernel
private theorem cert171_1 : Covers 718314560 719363136 :=
  covers_five 718314560 64 8192 prec171_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass171_1)

private def prec171_2 : ℕ := 0x6345443544444534574564344354463453454454544544544455374754343559
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_2 : vtest56 719363136 64 8192 prec171_2=true := by decide +kernel
private theorem cert171_2 : Covers 719363136 720411712 :=
  covers_five 719363136 64 8192 prec171_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass171_2)

private def prec171_3 : ℕ := 0x4344554444443353355533554443634344635444454345535764334649644345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_3 : vtest56 720411712 64 8192 prec171_3=true := by decide +kernel
private theorem cert171_3 : Covers 720411712 721460288 :=
  covers_five 720411712 64 8192 prec171_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass171_3)

private theorem cert171 : Covers 717265984 721460288 := (covers_join cert171_0 (covers_join cert171_1 (covers_join cert171_2 cert171_3)))

private def prec172_0 : ℕ := 0x4645344643545446543345535443544366444543438545344535344745643334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_0 : vtest56 721460288 64 8192 prec172_0=true := by decide +kernel
private theorem cert172_0 : Covers 721460288 722508864 :=
  covers_five 721460288 64 8192 prec172_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass172_0)

private def prec172_1 : ℕ := 0x3344435544355855534343647453335444646446355464333743635433446443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_1 : vtest56 722508864 64 8192 prec172_1=true := by decide +kernel
private theorem cert172_1 : Covers 722508864 723557440 :=
  covers_five 722508864 64 8192 prec172_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass172_1)

private def prec172_2 : ℕ := 0x3344553444543445454435434343447433374643544435355433454544635643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_2 : vtest56 723557440 64 8192 prec172_2=true := by decide +kernel
private theorem cert172_2 : Covers 723557440 724606016 :=
  covers_five 723557440 64 8192 prec172_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass172_2)

private def prec172_3 : ℕ := 0x5434354653354545543444544444443563553444535536454554345335475454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_3 : vtest56 724606016 64 8192 prec172_3=true := by decide +kernel
private theorem cert172_3 : Covers 724606016 725654592 :=
  covers_five 724606016 64 8192 prec172_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass172_3)

private theorem cert172 : Covers 721460288 725654592 := (covers_join cert172_0 (covers_join cert172_1 (covers_join cert172_2 cert172_3)))

private def prec173_0 : ℕ := 0x6373345548445344334454354556555334443354356464443434534445434556
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_0 : vtest56 725654592 64 8192 prec173_0=true := by decide +kernel
private theorem cert173_0 : Covers 725654592 726703168 :=
  covers_five 725654592 64 8192 prec173_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass173_0)

private def prec173_1 : ℕ := 0x5336664544556446333534643554345445535565554444543344454545543553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_1 : vtest56 726703168 64 8192 prec173_1=true := by decide +kernel
private theorem cert173_1 : Covers 726703168 727751744 :=
  covers_five 726703168 64 8192 prec173_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass173_1)

private def prec173_2 : ℕ := 0x3444535644346544343433665744464644364433553574533343445474453454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_2 : vtest56 727751744 64 8192 prec173_2=true := by decide +kernel
private theorem cert173_2 : Covers 727751744 728800320 :=
  covers_five 727751744 64 8192 prec173_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass173_2)

private def prec173_3 : ℕ := 0x4543345334553454443533534535343544354375344354444645564545473543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_3 : vtest56 728800320 64 8192 prec173_3=true := by decide +kernel
private theorem cert173_3 : Covers 728800320 729848896 :=
  covers_five 728800320 64 8192 prec173_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass173_3)

private theorem cert173 : Covers 725654592 729848896 := (covers_join cert173_0 (covers_join cert173_1 (covers_join cert173_2 cert173_3)))

private def prec174_0 : ℕ := 0x4444445346456444555654355435544534344347447444343466835464455444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_0 : vtest56 729848896 64 8192 prec174_0=true := by decide +kernel
private theorem cert174_0 : Covers 729848896 730897472 :=
  covers_five 729848896 64 8192 prec174_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass174_0)

private def prec174_1 : ℕ := 0x3464554435446457464544333545474453367453534375454534343545444353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_1 : vtest56 730897472 64 8192 prec174_1=true := by decide +kernel
private theorem cert174_1 : Covers 730897472 731946048 :=
  covers_five 730897472 64 8192 prec174_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass174_1)

private def prec174_2 : ℕ := 0x33463434355444394444334434544854d3345445454345535454444463435543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_2 : vtest56 731946048 64 8192 prec174_2=true := by decide +kernel
private theorem cert174_2 : Covers 731946048 732994624 :=
  covers_five 731946048 64 8192 prec174_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass174_2)

private def prec174_3 : ℕ := 0x4354444644344344643446534444347544343738453564687743433534463453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_3 : vtest56 732994624 64 8192 prec174_3=true := by decide +kernel
private theorem cert174_3 : Covers 732994624 734043200 :=
  covers_five 732994624 64 8192 prec174_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass174_3)

private theorem cert174 : Covers 729848896 734043200 := (covers_join cert174_0 (covers_join cert174_1 (covers_join cert174_2 cert174_3)))

private def prec175_0 : ℕ := 0x4355644344453374344443344535743435335443644674544455644555365354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_0 : vtest56 734043200 64 8192 prec175_0=true := by decide +kernel
private theorem cert175_0 : Covers 734043200 735091776 :=
  covers_five 734043200 64 8192 prec175_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass175_0)

private def prec175_1 : ℕ := 0x4374445653464443543534535644444573455444445454454454844445449553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_1 : vtest56 735091776 64 8192 prec175_1=true := by decide +kernel
private theorem cert175_1 : Covers 735091776 736140352 :=
  covers_five 735091776 64 8192 prec175_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass175_1)

private def prec175_2 : ℕ := 0x4546544446443444445543455343446536433543343634734354334443445436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_2 : vtest56 736140352 64 8192 prec175_2=true := by decide +kernel
private theorem cert175_2 : Covers 736140352 737188928 :=
  covers_five 736140352 64 8192 prec175_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass175_2)

private def prec175_3 : ℕ := 0x4453546444446434557545454734337444343446545453744455434445643346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_3 : vtest56 737188928 64 8192 prec175_3=true := by decide +kernel
private theorem cert175_3 : Covers 737188928 738237504 :=
  covers_five 737188928 64 8192 prec175_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass175_3)

private theorem cert175 : Covers 734043200 738237504 := (covers_join cert175_0 (covers_join cert175_1 (covers_join cert175_2 cert175_3)))

private def prec176_0 : ℕ := 0x4443535543545554443555448443335483645344444434335444444543544354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_0 : vtest56 738237504 64 8192 prec176_0=true := by decide +kernel
private theorem cert176_0 : Covers 738237504 739286080 :=
  covers_five 738237504 64 8192 prec176_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass176_0)

private def prec176_1 : ℕ := 0x7354454455344554454435444346454444464345536755453454444544345464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_1 : vtest56 739286080 64 8192 prec176_1=true := by decide +kernel
private theorem cert176_1 : Covers 739286080 740334656 :=
  covers_five 739286080 64 8192 prec176_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass176_1)

private def prec176_2 : ℕ := 0x7433444344557344643545444463374434463454434533435433364654347355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_2 : vtest56 740334656 64 8192 prec176_2=true := by decide +kernel
private theorem cert176_2 : Covers 740334656 741383232 :=
  covers_five 740334656 64 8192 prec176_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass176_2)

private def prec176_3 : ℕ := 0x3555356336655434457345435354454333445353943544436355555537435473
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_3 : vtest56 741383232 64 8192 prec176_3=true := by decide +kernel
private theorem cert176_3 : Covers 741383232 742431808 :=
  covers_five 741383232 64 8192 prec176_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass176_3)

private theorem cert176 : Covers 738237504 742431808 := (covers_join cert176_0 (covers_join cert176_1 (covers_join cert176_2 cert176_3)))

private def prec177_0 : ℕ := 0x44444344444345344464464543455434464a4364574473454433345455443533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_0 : vtest56 742431808 64 8192 prec177_0=true := by decide +kernel
private theorem cert177_0 : Covers 742431808 743480384 :=
  covers_five 742431808 64 8192 prec177_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass177_0)

private def prec177_1 : ℕ := 0x4336464344336434644533455633644453544364545566453534454453365343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_1 : vtest56 743480384 64 8192 prec177_1=true := by decide +kernel
private theorem cert177_1 : Covers 743480384 744528960 :=
  covers_five 743480384 64 8192 prec177_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass177_1)

private def prec177_2 : ℕ := 0x4445574344453536534584354545344543655553434545443344543445464433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_2 : vtest56 744528960 64 8192 prec177_2=true := by decide +kernel
private theorem cert177_2 : Covers 744528960 745577536 :=
  covers_five 744528960 64 8192 prec177_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass177_2)

private def prec177_3 : ℕ := 0x5654454436444535446446435335334544334534445563534456433458466345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_3 : vtest56 745577536 64 8192 prec177_3=true := by decide +kernel
private theorem cert177_3 : Covers 745577536 746626112 :=
  covers_five 745577536 64 8192 prec177_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass177_3)

private theorem cert177 : Covers 742431808 746626112 := (covers_join cert177_0 (covers_join cert177_1 (covers_join cert177_2 cert177_3)))

private def prec178_0 : ℕ := 0x644433444444544565445664646533a445555544443354555855554443543433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_0 : vtest56 746626112 64 8192 prec178_0=true := by decide +kernel
private theorem cert178_0 : Covers 746626112 747674688 :=
  covers_five 746626112 64 8192 prec178_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass178_0)

private def prec178_1 : ℕ := 0x5485554453445634434445344435675544383544345444455444345434454439
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_1 : vtest56 747674688 64 8192 prec178_1=true := by decide +kernel
private theorem cert178_1 : Covers 747674688 748723264 :=
  covers_five 747674688 64 8192 prec178_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass178_1)

private def prec178_2 : ℕ := 0x4335443743445444345454334347544844364443454346654435754445445344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_2 : vtest56 748723264 64 8192 prec178_2=true := by decide +kernel
private theorem cert178_2 : Covers 748723264 749771840 :=
  covers_five 748723264 64 8192 prec178_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass178_2)

private def prec178_3 : ℕ := 0x4453444444434746434545634465636434535454353564473334334447453564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_3 : vtest56 749771840 64 8192 prec178_3=true := by decide +kernel
private theorem cert178_3 : Covers 749771840 750820416 :=
  covers_five 749771840 64 8192 prec178_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass178_3)

private theorem cert178 : Covers 746626112 750820416 := (covers_join cert178_0 (covers_join cert178_1 (covers_join cert178_2 cert178_3)))

private def prec179_0 : ℕ := 0x4333443333545455334345535544334335355545646634434436434354433445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_0 : vtest56 750820416 64 8192 prec179_0=true := by decide +kernel
private theorem cert179_0 : Covers 750820416 751868992 :=
  covers_five 750820416 64 8192 prec179_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass179_0)

private def prec179_1 : ℕ := 0x6683435545434454445334543463454464445435458444464454645534344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_1 : vtest56 751868992 64 8192 prec179_1=true := by decide +kernel
private theorem cert179_1 : Covers 751868992 752917568 :=
  covers_five 751868992 64 8192 prec179_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass179_1)

private def prec179_2 : ℕ := 0x4533353454455365454433654655543436454344634534544544535583444345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_2 : vtest56 752917568 64 8192 prec179_2=true := by decide +kernel
private theorem cert179_2 : Covers 752917568 753966144 :=
  covers_five 752917568 64 8192 prec179_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass179_2)

private def prec179_3 : ℕ := 0x3453444555374444663644533534344543743454444644345443464464354444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_3 : vtest56 753966144 64 8192 prec179_3=true := by decide +kernel
private theorem cert179_3 : Covers 753966144 755014720 :=
  covers_five 753966144 64 8192 prec179_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass179_3)

private theorem cert179 : Covers 750820416 755014720 := (covers_join cert179_0 (covers_join cert179_1 (covers_join cert179_2 cert179_3)))

private def prec180_0 : ℕ := 0x4334454544444543535535444436443363435454645555544434544444543344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_0 : vtest56 755014720 64 8192 prec180_0=true := by decide +kernel
private theorem cert180_0 : Covers 755014720 756063296 :=
  covers_five 755014720 64 8192 prec180_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass180_0)

private def prec180_1 : ℕ := 0x3544346343445853685534445445645545355533543554555444444533445555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_1 : vtest56 756063296 64 8192 prec180_1=true := by decide +kernel
private theorem cert180_1 : Covers 756063296 757111872 :=
  covers_five 756063296 64 8192 prec180_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass180_1)

private def prec180_2 : ℕ := 0x4343465533434553535565444545354344446353354433443456454544454544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_2 : vtest56 757111872 64 8192 prec180_2=true := by decide +kernel
private theorem cert180_2 : Covers 757111872 758160448 :=
  covers_five 757111872 64 8192 prec180_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass180_2)

private def prec180_3 : ℕ := 0x5554336555554355434344435445375454554445433453334444633564446545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_3 : vtest56 758160448 64 8192 prec180_3=true := by decide +kernel
private theorem cert180_3 : Covers 758160448 759209024 :=
  covers_five 758160448 64 8192 prec180_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass180_3)

private theorem cert180 : Covers 755014720 759209024 := (covers_join cert180_0 (covers_join cert180_1 (covers_join cert180_2 cert180_3)))

private def prec181_0 : ℕ := 0x3433446434435745454433334343444545564644434655554355444444354546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_0 : vtest56 759209024 64 8192 prec181_0=true := by decide +kernel
private theorem cert181_0 : Covers 759209024 760257600 :=
  covers_five 759209024 64 8192 prec181_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass181_0)

private def prec181_1 : ℕ := 0x5355534455554543444444435484633654444435445454464444535464344384
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_1 : vtest56 760257600 64 8192 prec181_1=true := by decide +kernel
private theorem cert181_1 : Covers 760257600 761306176 :=
  covers_five 760257600 64 8192 prec181_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass181_1)

private def prec181_2 : ℕ := 0x5444454465344555554365453663443335655454543643535356445456454554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_2 : vtest56 761306176 64 8192 prec181_2=true := by decide +kernel
private theorem cert181_2 : Covers 761306176 762354752 :=
  covers_five 761306176 64 8192 prec181_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass181_2)

private def prec181_3 : ℕ := 0x4434544553536446445444545474446344643443433353544364434544467644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_3 : vtest56 762354752 64 8192 prec181_3=true := by decide +kernel
private theorem cert181_3 : Covers 762354752 763403328 :=
  covers_five 762354752 64 8192 prec181_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass181_3)

private theorem cert181 : Covers 759209024 763403328 := (covers_join cert181_0 (covers_join cert181_1 (covers_join cert181_2 cert181_3)))

private def prec182_0 : ℕ := 0x4535537435353443553453434445464443344444453464444664354445444335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_0 : vtest56 763403328 64 8192 prec182_0=true := by decide +kernel
private theorem cert182_0 : Covers 763403328 764451904 :=
  covers_five 763403328 64 8192 prec182_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass182_0)

private def prec182_1 : ℕ := 0x4574454445475444743353444369443543553445447444346435444486434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_1 : vtest56 764451904 64 8192 prec182_1=true := by decide +kernel
private theorem cert182_1 : Covers 764451904 765500480 :=
  covers_five 764451904 64 8192 prec182_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass182_1)

private def prec182_2 : ℕ := 0x4434555655444333345443545557445444554354847545443553433744464535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_2 : vtest56 765500480 64 8192 prec182_2=true := by decide +kernel
private theorem cert182_2 : Covers 765500480 766549056 :=
  covers_five 765500480 64 8192 prec182_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass182_2)

private def prec182_3 : ℕ := 0x5335445333534345645465345654635344464455465444344434446444434454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_3 : vtest56 766549056 64 8192 prec182_3=true := by decide +kernel
private theorem cert182_3 : Covers 766549056 767597632 :=
  covers_five 766549056 64 8192 prec182_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass182_3)

private theorem cert182 : Covers 763403328 767597632 := (covers_join cert182_0 (covers_join cert182_1 (covers_join cert182_2 cert182_3)))

private def prec183_0 : ℕ := 0x3344463544534453345454454433534554535835446544463644455444643435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_0 : vtest56 767597632 64 8192 prec183_0=true := by decide +kernel
private theorem cert183_0 : Covers 767597632 768646208 :=
  covers_five 767597632 64 8192 prec183_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass183_0)

private def prec183_1 : ℕ := 0x4454345355535555446346553535434754644544455434444534543544553645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_1 : vtest56 768646208 64 8192 prec183_1=true := by decide +kernel
private theorem cert183_1 : Covers 768646208 769694784 :=
  covers_five 768646208 64 8192 prec183_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass183_1)

private def prec183_2 : ℕ := 0x3343544446443654355543443544334645454545464653333356456553475455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_2 : vtest56 769694784 64 8192 prec183_2=true := by decide +kernel
private theorem cert183_2 : Covers 769694784 770743360 :=
  covers_five 769694784 64 8192 prec183_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass183_2)

private def prec183_3 : ℕ := 0x4554543375463345435355434433544355643533433455544344436544355435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_3 : vtest56 770743360 64 8192 prec183_3=true := by decide +kernel
private theorem cert183_3 : Covers 770743360 771791936 :=
  covers_five 770743360 64 8192 prec183_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass183_3)

private theorem cert183 : Covers 767597632 771791936 := (covers_join cert183_0 (covers_join cert183_1 (covers_join cert183_2 cert183_3)))

private def prec184_0 : ℕ := 0x4445364346435434444545446345453445454436533844655354475344444554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_0 : vtest56 771791936 64 8192 prec184_0=true := by decide +kernel
private theorem cert184_0 : Covers 771791936 772840512 :=
  covers_five 771791936 64 8192 prec184_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass184_0)

private def prec184_1 : ℕ := 0x4434473363433556644444554355454444356536355564635465445435334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_1 : vtest56 772840512 64 8192 prec184_1=true := by decide +kernel
private theorem cert184_1 : Covers 772840512 773889088 :=
  covers_five 772840512 64 8192 prec184_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass184_1)

private def prec184_2 : ℕ := 0x7445333533454634434433364556364634654444344335336344537354435445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_2 : vtest56 773889088 64 8192 prec184_2=true := by decide +kernel
private theorem cert184_2 : Covers 773889088 774937664 :=
  covers_five 773889088 64 8192 prec184_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass184_2)

private def prec184_3 : ℕ := 0x4443344447346454454534455643434453454444555445534546535455444543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_3 : vtest56 774937664 64 8192 prec184_3=true := by decide +kernel
private theorem cert184_3 : Covers 774937664 775986240 :=
  covers_five 774937664 64 8192 prec184_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass184_3)

private theorem cert184 : Covers 771791936 775986240 := (covers_join cert184_0 (covers_join cert184_1 (covers_join cert184_2 cert184_3)))

private def prec185_0 : ℕ := 0x3444443686444455533446454654544564434347437333355435454464374345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_0 : vtest56 775986240 64 8192 prec185_0=true := by decide +kernel
private theorem cert185_0 : Covers 775986240 777034816 :=
  covers_five 775986240 64 8192 prec185_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass185_0)

private def prec185_1 : ℕ := 0x3544655545454534456455454445386445433435444445533463666344445343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_1 : vtest56 777034816 64 8192 prec185_1=true := by decide +kernel
private theorem cert185_1 : Covers 777034816 778083392 :=
  covers_five 777034816 64 8192 prec185_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass185_1)

private def prec185_2 : ℕ := 0x7434344466544554544543534434443354443544534533434435453544354543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_2 : vtest56 778083392 64 8192 prec185_2=true := by decide +kernel
private theorem cert185_2 : Covers 778083392 779131968 :=
  covers_five 778083392 64 8192 prec185_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass185_2)

private def prec185_3 : ℕ := 0x544444344335673433454435455644335a543443345465464544444344444356
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_3 : vtest56 779131968 64 8192 prec185_3=true := by decide +kernel
private theorem cert185_3 : Covers 779131968 780180544 :=
  covers_five 779131968 64 8192 prec185_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass185_3)

private theorem cert185 : Covers 775986240 780180544 := (covers_join cert185_0 (covers_join cert185_1 (covers_join cert185_2 cert185_3)))

private def prec186_0 : ℕ := 0x4564743534343555558434453643444744633844444643543445443455445435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_0 : vtest56 780180544 64 8192 prec186_0=true := by decide +kernel
private theorem cert186_0 : Covers 780180544 781229120 :=
  covers_five 780180544 64 8192 prec186_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass186_0)

private def prec186_1 : ℕ := 0x4444464644545444464456544546445744644344535465345456444564344435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_1 : vtest56 781229120 64 8192 prec186_1=true := by decide +kernel
private theorem cert186_1 : Covers 781229120 782277696 :=
  covers_five 781229120 64 8192 prec186_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass186_1)

private def prec186_2 : ℕ := 0x5434345635453445573345545344648534547456453444645433543434454543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_2 : vtest56 782277696 64 8192 prec186_2=true := by decide +kernel
private theorem cert186_2 : Covers 782277696 783326272 :=
  covers_five 782277696 64 8192 prec186_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass186_2)

private def prec186_3 : ℕ := 0x4444344344434335545445645433454664855754434465455534357554434744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_3 : vtest56 783326272 64 8192 prec186_3=true := by decide +kernel
private theorem cert186_3 : Covers 783326272 784374848 :=
  covers_five 783326272 64 8192 prec186_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass186_3)

private theorem cert186 : Covers 780180544 784374848 := (covers_join cert186_0 (covers_join cert186_1 (covers_join cert186_2 cert186_3)))

private def prec187_0 : ℕ := 0x5435456533444544565435333454334455554444344555533444464444454453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_0 : vtest56 784374848 64 8192 prec187_0=true := by decide +kernel
private theorem cert187_0 : Covers 784374848 785423424 :=
  covers_five 784374848 64 8192 prec187_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass187_0)

private def prec187_1 : ℕ := 0x6444344643365364544544458454644354343445456435353464456344444344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_1 : vtest56 785423424 64 8192 prec187_1=true := by decide +kernel
private theorem cert187_1 : Covers 785423424 786472000 :=
  covers_five 785423424 64 8192 prec187_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass187_1)

private def prec187_2 : ℕ := 0x4345533538344455457533564436443348654543476554454734443483454745
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_2 : vtest56 786472000 64 8192 prec187_2=true := by decide +kernel
private theorem cert187_2 : Covers 786472000 787520576 :=
  covers_five 786472000 64 8192 prec187_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass187_2)

private def prec187_3 : ℕ := 0x3693336433464644666657445334333454643433436434445435566633647353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_3 : vtest56 787520576 64 8192 prec187_3=true := by decide +kernel
private theorem cert187_3 : Covers 787520576 788569152 :=
  covers_five 787520576 64 8192 prec187_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass187_3)

private theorem cert187 : Covers 784374848 788569152 := (covers_join cert187_0 (covers_join cert187_1 (covers_join cert187_2 cert187_3)))

private def prec188_0 : ℕ := 0x6546654334345344334344554555433443654446633345456345344344343453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_0 : vtest56 788569152 64 8192 prec188_0=true := by decide +kernel
private theorem cert188_0 : Covers 788569152 789617728 :=
  covers_five 788569152 64 8192 prec188_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass188_0)

private def prec188_1 : ℕ := 0x3635654433344445557444334355464654545354446546755444336343544443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_1 : vtest56 789617728 64 8192 prec188_1=true := by decide +kernel
private theorem cert188_1 : Covers 789617728 790666304 :=
  covers_five 789617728 64 8192 prec188_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass188_1)

private def prec188_2 : ℕ := 0x5444334445576474454434454446554434655643543445534353864454444443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_2 : vtest56 790666304 64 8192 prec188_2=true := by decide +kernel
private theorem cert188_2 : Covers 790666304 791714880 :=
  covers_five 790666304 64 8192 prec188_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass188_2)

private def prec188_3 : ℕ := 0x4564444443744754444544355554564444443553455334443533444344344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_3 : vtest56 791714880 64 8192 prec188_3=true := by decide +kernel
private theorem cert188_3 : Covers 791714880 792763456 :=
  covers_five 791714880 64 8192 prec188_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass188_3)

private theorem cert188 : Covers 788569152 792763456 := (covers_join cert188_0 (covers_join cert188_1 (covers_join cert188_2 cert188_3)))

private def prec189_0 : ℕ := 0x5344463464335474444664334384834445554455454445445653643345535554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_0 : vtest56 792763456 64 8192 prec189_0=true := by decide +kernel
private theorem cert189_0 : Covers 792763456 793812032 :=
  covers_five 792763456 64 8192 prec189_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass189_0)

private def prec189_1 : ℕ := 0x3444354553554444345345653654543457645454544444444354544553443455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_1 : vtest56 793812032 64 8192 prec189_1=true := by decide +kernel
private theorem cert189_1 : Covers 793812032 794860608 :=
  covers_five 793812032 64 8192 prec189_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass189_1)

private def prec189_2 : ℕ := 0x4353435344343344345474344545557544444444453485456434344345443453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_2 : vtest56 794860608 64 8192 prec189_2=true := by decide +kernel
private theorem cert189_2 : Covers 794860608 795909184 :=
  covers_five 794860608 64 8192 prec189_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass189_2)

private def prec189_3 : ℕ := 0x4545343344434334355453443464433454434553443343454433554436444444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_3 : vtest56 795909184 64 8192 prec189_3=true := by decide +kernel
private theorem cert189_3 : Covers 795909184 796957760 :=
  covers_five 795909184 64 8192 prec189_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass189_3)

private theorem cert189 : Covers 792763456 796957760 := (covers_join cert189_0 (covers_join cert189_1 (covers_join cert189_2 cert189_3)))

private def prec190_0 : ℕ := 0x5454575454574455443344433454434434444443455435545544545354735533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_0 : vtest56 796957760 64 8192 prec190_0=true := by decide +kernel
private theorem cert190_0 : Covers 796957760 798006336 :=
  covers_five 796957760 64 8192 prec190_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass190_0)

private def prec190_1 : ℕ := 0x4453344345634535433355664436344445565333453445534534454345673345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_1 : vtest56 798006336 64 8192 prec190_1=true := by decide +kernel
private theorem cert190_1 : Covers 798006336 799054912 :=
  covers_five 798006336 64 8192 prec190_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass190_1)

private def prec190_2 : ℕ := 0x4444444346344453444435545576633455543445645554437334633465563654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_2 : vtest56 799054912 64 8192 prec190_2=true := by decide +kernel
private theorem cert190_2 : Covers 799054912 800103488 :=
  covers_five 799054912 64 8192 prec190_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass190_2)

private def prec190_3 : ℕ := 0x5556434435353334554645437543475545454644544434374446443545434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_3 : vtest56 800103488 64 8192 prec190_3=true := by decide +kernel
private theorem cert190_3 : Covers 800103488 801152064 :=
  covers_five 800103488 64 8192 prec190_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass190_3)

private theorem cert190 : Covers 796957760 801152064 := (covers_join cert190_0 (covers_join cert190_1 (covers_join cert190_2 cert190_3)))

private def prec191_0 : ℕ := 0x4545764546636665336545555343444444554444543555355546544456863535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_0 : vtest56 801152064 64 8192 prec191_0=true := by decide +kernel
private theorem cert191_0 : Covers 801152064 802200640 :=
  covers_five 801152064 64 8192 prec191_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass191_0)

private def prec191_1 : ℕ := 0x5655444446435344643335337454454453445537446444346475754535433564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_1 : vtest56 802200640 64 8192 prec191_1=true := by decide +kernel
private theorem cert191_1 : Covers 802200640 803249216 :=
  covers_five 802200640 64 8192 prec191_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass191_1)

private def prec191_2 : ℕ := 0x4353435453346464455344543634344683544655534544545545334565537443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_2 : vtest56 803249216 64 8192 prec191_2=true := by decide +kernel
private theorem cert191_2 : Covers 803249216 804297792 :=
  covers_five 803249216 64 8192 prec191_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass191_2)

private def prec191_3 : ℕ := 0x5343545445434456644534434344344354444453475444434654443644384644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_3 : vtest56 804297792 64 8192 prec191_3=true := by decide +kernel
private theorem cert191_3 : Covers 804297792 805346368 :=
  covers_five 804297792 64 8192 prec191_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass191_3)

private theorem cert191 : Covers 801152064 805346368 := (covers_join cert191_0 (covers_join cert191_1 (covers_join cert191_2 cert191_3)))

private def prec192_0 : ℕ := 0x4454344535353657435456443433434353343434355434545645444353434445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_0 : vtest56 805346368 64 8192 prec192_0=true := by decide +kernel
private theorem cert192_0 : Covers 805346368 806394944 :=
  covers_five 805346368 64 8192 prec192_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass192_0)

private def prec192_1 : ℕ := 0x3554435453445634434454334554435356353544554354446446434434347534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_1 : vtest56 806394944 64 8192 prec192_1=true := by decide +kernel
private theorem cert192_1 : Covers 806394944 807443520 :=
  covers_five 806394944 64 8192 prec192_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass192_1)

private def prec192_2 : ℕ := 0x5464444554434345544343435744534445343543454436344434434444345453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_2 : vtest56 807443520 64 8192 prec192_2=true := by decide +kernel
private theorem cert192_2 : Covers 807443520 808492096 :=
  covers_five 807443520 64 8192 prec192_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass192_2)

private def prec192_3 : ℕ := 0x5454443645544445454446454335554545334343335444443345344343344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_3 : vtest56 808492096 64 8192 prec192_3=true := by decide +kernel
private theorem cert192_3 : Covers 808492096 809540672 :=
  covers_five 808492096 64 8192 prec192_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass192_3)

private theorem cert192 : Covers 805346368 809540672 := (covers_join cert192_0 (covers_join cert192_1 (covers_join cert192_2 cert192_3)))

private def prec193_0 : ℕ := 0x5565754534434453436455644443453434343344474443355444454464545454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_0 : vtest56 809540672 64 8192 prec193_0=true := by decide +kernel
private theorem cert193_0 : Covers 809540672 810589248 :=
  covers_five 809540672 64 8192 prec193_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass193_0)

private def prec193_1 : ℕ := 0x4434533344354446545346353645645656346653346435444444365436544334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_1 : vtest56 810589248 64 8192 prec193_1=true := by decide +kernel
private theorem cert193_1 : Covers 810589248 811637824 :=
  covers_five 810589248 64 8192 prec193_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass193_1)

private def prec193_2 : ℕ := 0x4345455357353543635344546544554444744445344444443445455445633553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_2 : vtest56 811637824 64 8192 prec193_2=true := by decide +kernel
private theorem cert193_2 : Covers 811637824 812686400 :=
  covers_five 811637824 64 8192 prec193_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass193_2)

private def prec193_3 : ℕ := 0x4544555544454544443544545773645545545533533534543433343453636354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_3 : vtest56 812686400 64 8192 prec193_3=true := by decide +kernel
private theorem cert193_3 : Covers 812686400 813734976 :=
  covers_five 812686400 64 8192 prec193_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass193_3)

private theorem cert193 : Covers 809540672 813734976 := (covers_join cert193_0 (covers_join cert193_1 (covers_join cert193_2 cert193_3)))

private def prec194_0 : ℕ := 0x5433744343455344544544546333645445454534465564355556453444543534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_0 : vtest56 813734976 64 8192 prec194_0=true := by decide +kernel
private theorem cert194_0 : Covers 813734976 814783552 :=
  covers_five 813734976 64 8192 prec194_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass194_0)

private def prec194_1 : ℕ := 0x3433435554536744364544453444444434545445435355445543435464335445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_1 : vtest56 814783552 64 8192 prec194_1=true := by decide +kernel
private theorem cert194_1 : Covers 814783552 815832128 :=
  covers_five 814783552 64 8192 prec194_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass194_1)

private def prec194_2 : ℕ := 0x445a444555543634644433333555334455543346443453344474534375544433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_2 : vtest56 815832128 64 8192 prec194_2=true := by decide +kernel
private theorem cert194_2 : Covers 815832128 816880704 :=
  covers_five 815832128 64 8192 prec194_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass194_2)

private def prec194_3 : ℕ := 0x5534634454445544433554343334445453444344463445745453343434556543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_3 : vtest56 816880704 64 8192 prec194_3=true := by decide +kernel
private theorem cert194_3 : Covers 816880704 817929280 :=
  covers_five 816880704 64 8192 prec194_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass194_3)

private theorem cert194 : Covers 813734976 817929280 := (covers_join cert194_0 (covers_join cert194_1 (covers_join cert194_2 cert194_3)))

private def prec195_0 : ℕ := 0x4454843443563433473446433566646444344647436364446434473554455445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_0 : vtest56 817929280 64 8192 prec195_0=true := by decide +kernel
private theorem cert195_0 : Covers 817929280 818977856 :=
  covers_five 817929280 64 8192 prec195_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass195_0)

private def prec195_1 : ℕ := 0x4344554444444354545554433565646375465363444444344766453335444446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_1 : vtest56 818977856 64 8192 prec195_1=true := by decide +kernel
private theorem cert195_1 : Covers 818977856 820026432 :=
  covers_five 818977856 64 8192 prec195_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass195_1)

private def prec195_2 : ℕ := 0x4544438535544557534735756453445463563477545356443455464444434376
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_2 : vtest56 820026432 64 8192 prec195_2=true := by decide +kernel
private theorem cert195_2 : Covers 820026432 821075008 :=
  covers_five 820026432 64 8192 prec195_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass195_2)

private def prec195_3 : ℕ := 0x3444434364333444445443354335534435433453345334443437354345434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_3 : vtest56 821075008 64 8192 prec195_3=true := by decide +kernel
private theorem cert195_3 : Covers 821075008 822123584 :=
  covers_five 821075008 64 8192 prec195_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass195_3)

private theorem cert195 : Covers 817929280 822123584 := (covers_join cert195_0 (covers_join cert195_1 (covers_join cert195_2 cert195_3)))

private def prec196_0 : ℕ := 0x8344374353443433444554544435353344543544444544333465354745344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_0 : vtest56 822123584 64 8192 prec196_0=true := by decide +kernel
private theorem cert196_0 : Covers 822123584 823172160 :=
  covers_five 822123584 64 8192 prec196_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass196_0)

private def prec196_1 : ℕ := 0x3354434543544536374365344343445635335453353463446563346445443456
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_1 : vtest56 823172160 64 8192 prec196_1=true := by decide +kernel
private theorem cert196_1 : Covers 823172160 824220736 :=
  covers_five 823172160 64 8192 prec196_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass196_1)

private def prec196_2 : ℕ := 0x6333344354443455354454453333454554353343344435444534733433444563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_2 : vtest56 824220736 64 8192 prec196_2=true := by decide +kernel
private theorem cert196_2 : Covers 824220736 825269312 :=
  covers_five 824220736 64 8192 prec196_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass196_2)

private def prec196_3 : ℕ := 0x6543553434433544355345355553545446533433455333335454336434745743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_3 : vtest56 825269312 64 8192 prec196_3=true := by decide +kernel
private theorem cert196_3 : Covers 825269312 826317888 :=
  covers_five 825269312 64 8192 prec196_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass196_3)

private theorem cert196 : Covers 822123584 826317888 := (covers_join cert196_0 (covers_join cert196_1 (covers_join cert196_2 cert196_3)))

private def prec197_0 : ℕ := 0x4355464365343344544553455443546453343453465554446435546565444657
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_0 : vtest56 826317888 64 8192 prec197_0=true := by decide +kernel
private theorem cert197_0 : Covers 826317888 827366464 :=
  covers_five 826317888 64 8192 prec197_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass197_0)

private def prec197_1 : ℕ := 0x5633344534444554643683654443454365353445356553436434466554543644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_1 : vtest56 827366464 64 8192 prec197_1=true := by decide +kernel
private theorem cert197_1 : Covers 827366464 828415040 :=
  covers_five 827366464 64 8192 prec197_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass197_1)

private def prec197_2 : ℕ := 0x4434657447454443544443444454447346543444445443444453444563345435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_2 : vtest56 828415040 64 8192 prec197_2=true := by decide +kernel
private theorem cert197_2 : Covers 828415040 829463616 :=
  covers_five 828415040 64 8192 prec197_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass197_2)

private def prec197_3 : ℕ := 0x4436544344454564544753444635733655445454334443455443444567443544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_3 : vtest56 829463616 64 8192 prec197_3=true := by decide +kernel
private theorem cert197_3 : Covers 829463616 830512192 :=
  covers_five 829463616 64 8192 prec197_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass197_3)

private theorem cert197 : Covers 826317888 830512192 := (covers_join cert197_0 (covers_join cert197_1 (covers_join cert197_2 cert197_3)))

private def prec198_0 : ℕ := 0x4345364343365354663544335455344756435555555435333344547534534464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_0 : vtest56 830512192 64 8192 prec198_0=true := by decide +kernel
private theorem cert198_0 : Covers 830512192 831560768 :=
  covers_five 830512192 64 8192 prec198_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass198_0)

private def prec198_1 : ℕ := 0x6464344434465344443436466439453449445454463554663544463434534655
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_1 : vtest56 831560768 64 8192 prec198_1=true := by decide +kernel
private theorem cert198_1 : Covers 831560768 832609344 :=
  covers_five 831560768 64 8192 prec198_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass198_1)

private def prec198_2 : ℕ := 0x5844766334535444444544644444473565345344456544454546344434344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_2 : vtest56 832609344 64 8192 prec198_2=true := by decide +kernel
private theorem cert198_2 : Covers 832609344 833657920 :=
  covers_five 832609344 64 8192 prec198_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass198_2)

private def prec198_3 : ℕ := 0x4444534535445434535544744445434553435344444454544646665534356553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_3 : vtest56 833657920 64 8192 prec198_3=true := by decide +kernel
private theorem cert198_3 : Covers 833657920 834706496 :=
  covers_five 833657920 64 8192 prec198_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass198_3)

private theorem cert198 : Covers 830512192 834706496 := (covers_join cert198_0 (covers_join cert198_1 (covers_join cert198_2 cert198_3)))

private def prec199_0 : ℕ := 0x3545344443435664563534445363434545465334645534355445534443344554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_0 : vtest56 834706496 64 8192 prec199_0=true := by decide +kernel
private theorem cert199_0 : Covers 834706496 835755072 :=
  covers_five 834706496 64 8192 prec199_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass199_0)

private def prec199_1 : ℕ := 0x4355454443343355455354454434643553343534334354434445364336463534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_1 : vtest56 835755072 64 8192 prec199_1=true := by decide +kernel
private theorem cert199_1 : Covers 835755072 836803648 :=
  covers_five 835755072 64 8192 prec199_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass199_1)

private def prec199_2 : ℕ := 0x3565455663734446535444554445446594434356465444543644333435554344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_2 : vtest56 836803648 64 8192 prec199_2=true := by decide +kernel
private theorem cert199_2 : Covers 836803648 837852224 :=
  covers_five 836803648 64 8192 prec199_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass199_2)

private def prec199_3 : ℕ := 0x4434543434444346554554444534434754554465343353445444645444345464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_3 : vtest56 837852224 64 8192 prec199_3=true := by decide +kernel
private theorem cert199_3 : Covers 837852224 838900800 :=
  covers_five 837852224 64 8192 prec199_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass199_3)

private theorem cert199 : Covers 834706496 838900800 := (covers_join cert199_0 (covers_join cert199_1 (covers_join cert199_2 cert199_3)))

private def prec200_0 : ℕ := 0x4453544443454447535434533546644344346464534444563634453345534353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_0 : vtest56 838900800 64 8192 prec200_0=true := by decide +kernel
private theorem cert200_0 : Covers 838900800 839949376 :=
  covers_five 838900800 64 8192 prec200_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass200_0)

private def prec200_1 : ℕ := 0x3564334563454453444364444533354455343345335434345345346348344345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_1 : vtest56 839949376 64 8192 prec200_1=true := by decide +kernel
private theorem cert200_1 : Covers 839949376 840997952 :=
  covers_five 839949376 64 8192 prec200_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass200_1)

private def prec200_2 : ℕ := 0x345433544534434544464c433544836645443343564434543463533445443445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_2 : vtest56 840997952 64 8192 prec200_2=true := by decide +kernel
private theorem cert200_2 : Covers 840997952 842046528 :=
  covers_five 840997952 64 8192 prec200_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass200_2)

private def prec200_3 : ℕ := 0x5344434433534734343455346344634543334343645536444454443435353354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_3 : vtest56 842046528 64 8192 prec200_3=true := by decide +kernel
private theorem cert200_3 : Covers 842046528 843095104 :=
  covers_five 842046528 64 8192 prec200_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass200_3)

private theorem cert200 : Covers 838900800 843095104 := (covers_join cert200_0 (covers_join cert200_1 (covers_join cert200_2 cert200_3)))

private def prec201_0 : ℕ := 0x5434545344334443355546353464444353454355533446646455454445935565
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_0 : vtest56 843095104 64 8192 prec201_0=true := by decide +kernel
private theorem cert201_0 : Covers 843095104 844143680 :=
  covers_five 843095104 64 8192 prec201_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass201_0)

private def prec201_1 : ℕ := 0x4344445433453554444634654354553563433345354344545333343344355344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_1 : vtest56 844143680 64 8192 prec201_1=true := by decide +kernel
private theorem cert201_1 : Covers 844143680 845192256 :=
  covers_five 844143680 64 8192 prec201_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass201_1)

private def prec201_2 : ℕ := 0x4443335445444445446455454343454445465344334543384734454474344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_2 : vtest56 845192256 64 8192 prec201_2=true := by decide +kernel
private theorem cert201_2 : Covers 845192256 846240832 :=
  covers_five 845192256 64 8192 prec201_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass201_2)

private def prec201_3 : ℕ := 0x4446544435465344554354454434544458443633535663354645546545444445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_3 : vtest56 846240832 64 8192 prec201_3=true := by decide +kernel
private theorem cert201_3 : Covers 846240832 847289408 :=
  covers_five 846240832 64 8192 prec201_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass201_3)

private theorem cert201 : Covers 843095104 847289408 := (covers_join cert201_0 (covers_join cert201_1 (covers_join cert201_2 cert201_3)))

private def prec202_0 : ℕ := 0x7665334373445444533334755644433443455354353544555336664443544434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_0 : vtest56 847289408 64 8192 prec202_0=true := by decide +kernel
private theorem cert202_0 : Covers 847289408 848337984 :=
  covers_five 847289408 64 8192 prec202_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass202_0)

private def prec202_1 : ℕ := 0x4535633554443445745335434343533554344334455546443444333554434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_1 : vtest56 848337984 64 8192 prec202_1=true := by decide +kernel
private theorem cert202_1 : Covers 848337984 849386560 :=
  covers_five 848337984 64 8192 prec202_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass202_1)

private def prec202_2 : ℕ := 0x5664444536455343646544544455354546445444545934455453443644443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_2 : vtest56 849386560 64 8192 prec202_2=true := by decide +kernel
private theorem cert202_2 : Covers 849386560 850435136 :=
  covers_five 849386560 64 8192 prec202_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass202_2)

private def prec202_3 : ℕ := 0x6453444334456443443445533445434454444363446344744333456453434544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_3 : vtest56 850435136 64 8192 prec202_3=true := by decide +kernel
private theorem cert202_3 : Covers 850435136 851483712 :=
  covers_five 850435136 64 8192 prec202_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass202_3)

private theorem cert202 : Covers 847289408 851483712 := (covers_join cert202_0 (covers_join cert202_1 (covers_join cert202_2 cert202_3)))

private def prec203_0 : ℕ := 0x4366534563343454653354544444454556545333463674443375453444433454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_0 : vtest56 851483712 64 8192 prec203_0=true := by decide +kernel
private theorem cert203_0 : Covers 851483712 852532288 :=
  covers_five 851483712 64 8192 prec203_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass203_0)

private def prec203_1 : ℕ := 0x4335555446435544344535475454444443454453545485444353544644654365
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_1 : vtest56 852532288 64 8192 prec203_1=true := by decide +kernel
private theorem cert203_1 : Covers 852532288 853580864 :=
  covers_five 852532288 64 8192 prec203_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass203_1)

private def prec203_2 : ℕ := 0x3534455344444334645845344546446343354554644454454333354443554445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_2 : vtest56 853580864 64 8192 prec203_2=true := by decide +kernel
private theorem cert203_2 : Covers 853580864 854629440 :=
  covers_five 853580864 64 8192 prec203_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass203_2)

private def prec203_3 : ℕ := 0x4466655354553434474334445845345443475535346453754553445344435544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_3 : vtest56 854629440 64 8192 prec203_3=true := by decide +kernel
private theorem cert203_3 : Covers 854629440 855678016 :=
  covers_five 854629440 64 8192 prec203_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass203_3)

private theorem cert203 : Covers 851483712 855678016 := (covers_join cert203_0 (covers_join cert203_1 (covers_join cert203_2 cert203_3)))

private def prec204_0 : ℕ := 0x4453634545533345435446544533545444333464544654644645355434353564
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_0 : vtest56 855678016 64 8192 prec204_0=true := by decide +kernel
private theorem cert204_0 : Covers 855678016 856726592 :=
  covers_five 855678016 64 8192 prec204_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass204_0)

private def prec204_1 : ℕ := 0x4333336476443544334354334543743553453545443356444535644535455444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_1 : vtest56 856726592 64 8192 prec204_1=true := by decide +kernel
private theorem cert204_1 : Covers 856726592 857775168 :=
  covers_five 856726592 64 8192 prec204_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass204_1)

private def prec204_2 : ℕ := 0x5434555345457455547455344644345355454454333544634544347354433373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_2 : vtest56 857775168 64 8192 prec204_2=true := by decide +kernel
private theorem cert204_2 : Covers 857775168 858823744 :=
  covers_five 857775168 64 8192 prec204_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass204_2)

private def prec204_3 : ℕ := 0x4444434353434354444565444444536344434555634545445445436473453343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_3 : vtest56 858823744 64 8192 prec204_3=true := by decide +kernel
private theorem cert204_3 : Covers 858823744 859872320 :=
  covers_five 858823744 64 8192 prec204_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass204_3)

private theorem cert204 : Covers 855678016 859872320 := (covers_join cert204_0 (covers_join cert204_1 (covers_join cert204_2 cert204_3)))

private def prec205_0 : ℕ := 0x4543434544634543456343433456335437553454465355444644466543444453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_0 : vtest56 859872320 64 8192 prec205_0=true := by decide +kernel
private theorem cert205_0 : Covers 859872320 860920896 :=
  covers_five 859872320 64 8192 prec205_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass205_0)

private def prec205_1 : ℕ := 0x4546434454544434444554445537444385564344563444443445553443434446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_1 : vtest56 860920896 64 8192 prec205_1=true := by decide +kernel
private theorem cert205_1 : Covers 860920896 861969472 :=
  covers_five 860920896 64 8192 prec205_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass205_1)

private def prec205_2 : ℕ := 0x4543444444533544734455358433343444453645345444543653644445343445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_2 : vtest56 861969472 64 8192 prec205_2=true := by decide +kernel
private theorem cert205_2 : Covers 861969472 863018048 :=
  covers_five 861969472 64 8192 prec205_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass205_2)

private def prec205_3 : ℕ := 0x3636453375554463433534358344455454454354334443443563364454445354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_3 : vtest56 863018048 64 8192 prec205_3=true := by decide +kernel
private theorem cert205_3 : Covers 863018048 864066624 :=
  covers_five 863018048 64 8192 prec205_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass205_3)

private theorem cert205 : Covers 859872320 864066624 := (covers_join cert205_0 (covers_join cert205_1 (covers_join cert205_2 cert205_3)))

private def prec206_0 : ℕ := 0x4444544476554544544584475454445354345445444534333453634344445443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_0 : vtest56 864066624 64 8192 prec206_0=true := by decide +kernel
private theorem cert206_0 : Covers 864066624 865115200 :=
  covers_five 864066624 64 8192 prec206_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass206_0)

private def prec206_1 : ℕ := 0x3355535454544543565434445634444454356444448533544454643455454344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_1 : vtest56 865115200 64 8192 prec206_1=true := by decide +kernel
private theorem cert206_1 : Covers 865115200 866163776 :=
  covers_five 865115200 64 8192 prec206_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass206_1)

private def prec206_2 : ℕ := 0x3354443554534545645563443665a65534363453436454335444453345453554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_2 : vtest56 866163776 64 8192 prec206_2=true := by decide +kernel
private theorem cert206_2 : Covers 866163776 867212352 :=
  covers_five 866163776 64 8192 prec206_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass206_2)

private def prec206_3 : ℕ := 0x3533433445654445534344555744345735334443534556483334453645456364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_3 : vtest56 867212352 64 8192 prec206_3=true := by decide +kernel
private theorem cert206_3 : Covers 867212352 868260928 :=
  covers_five 867212352 64 8192 prec206_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass206_3)

private theorem cert206 : Covers 864066624 868260928 := (covers_join cert206_0 (covers_join cert206_1 (covers_join cert206_2 cert206_3)))

private def prec207_0 : ℕ := 0x4444365434557454343353433456333474474544545553464553553455635845
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_0 : vtest56 868260928 64 8192 prec207_0=true := by decide +kernel
private theorem cert207_0 : Covers 868260928 869309504 :=
  covers_five 868260928 64 8192 prec207_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass207_0)

private def prec207_1 : ℕ := 0x4554634444345345543444533364343544674444455434364435363353444545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_1 : vtest56 869309504 64 8192 prec207_1=true := by decide +kernel
private theorem cert207_1 : Covers 869309504 870358080 :=
  covers_five 869309504 64 8192 prec207_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass207_1)

private def prec207_2 : ℕ := 0x5344337353445534335365554644445533644354435454943354444434343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_2 : vtest56 870358080 64 8192 prec207_2=true := by decide +kernel
private theorem cert207_2 : Covers 870358080 871406656 :=
  covers_five 870358080 64 8192 prec207_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass207_2)

private def prec207_3 : ℕ := 0x44464346353455846a3346634443564465545754443445354446344446344543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_3 : vtest56 871406656 64 8192 prec207_3=true := by decide +kernel
private theorem cert207_3 : Covers 871406656 872455232 :=
  covers_five 871406656 64 8192 prec207_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass207_3)

private theorem cert207 : Covers 868260928 872455232 := (covers_join cert207_0 (covers_join cert207_1 (covers_join cert207_2 cert207_3)))

private def prec208_0 : ℕ := 0x4465343435346344345475443543544454453533443444745343345465434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_0 : vtest56 872455232 64 8192 prec208_0=true := by decide +kernel
private theorem cert208_0 : Covers 872455232 873503808 :=
  covers_five 872455232 64 8192 prec208_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass208_0)

private def prec208_1 : ℕ := 0x4454443334455436444465543663544443443545563444354535364443553445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_1 : vtest56 873503808 64 8192 prec208_1=true := by decide +kernel
private theorem cert208_1 : Covers 873503808 874552384 :=
  covers_five 873503808 64 8192 prec208_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass208_1)

private def prec208_2 : ℕ := 0x4444354433454543344536633533435484533445455435443444444445545444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_2 : vtest56 874552384 64 8192 prec208_2=true := by decide +kernel
private theorem cert208_2 : Covers 874552384 875600960 :=
  covers_five 874552384 64 8192 prec208_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass208_2)

private def prec208_3 : ℕ := 0x4544556536554443635456344333334364346536353463444464454564343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_3 : vtest56 875600960 64 8192 prec208_3=true := by decide +kernel
private theorem cert208_3 : Covers 875600960 876649536 :=
  covers_five 875600960 64 8192 prec208_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass208_3)

private theorem cert208 : Covers 872455232 876649536 := (covers_join cert208_0 (covers_join cert208_1 (covers_join cert208_2 cert208_3)))

private def prec209_0 : ℕ := 0x4454446534544453337543454745545455364634444334453334445444434357
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_0 : vtest56 876649536 64 8192 prec209_0=true := by decide +kernel
private theorem cert209_0 : Covers 876649536 877698112 :=
  covers_five 876649536 64 8192 prec209_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass209_0)

private def prec209_1 : ℕ := 0x5444644435436334434533433373354343444465344644334334444466433553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_1 : vtest56 877698112 64 8192 prec209_1=true := by decide +kernel
private theorem cert209_1 : Covers 877698112 878746688 :=
  covers_five 877698112 64 8192 prec209_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass209_1)

private def prec209_2 : ℕ := 0x4454344455545543343544434456333655444534564464365553446446445343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_2 : vtest56 878746688 64 8192 prec209_2=true := by decide +kernel
private theorem cert209_2 : Covers 878746688 879795264 :=
  covers_five 878746688 64 8192 prec209_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass209_2)

private def prec209_3 : ℕ := 0x4435444433445438453455355553586464444453443545635344355444634336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_3 : vtest56 879795264 64 8192 prec209_3=true := by decide +kernel
private theorem cert209_3 : Covers 879795264 880843840 :=
  covers_five 879795264 64 8192 prec209_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass209_3)

private theorem cert209 : Covers 876649536 880843840 := (covers_join cert209_0 (covers_join cert209_1 (covers_join cert209_2 cert209_3)))

private def prec210_0 : ℕ := 0x4544753944444333444469655643456546634445535443644384633443634454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_0 : vtest56 880843840 64 8192 prec210_0=true := by decide +kernel
private theorem cert210_0 : Covers 880843840 881892416 :=
  covers_five 880843840 64 8192 prec210_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass210_0)

private def prec210_1 : ℕ := 0x4335644545555343643566556454544543433843434434444483734634643444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_1 : vtest56 881892416 64 8192 prec210_1=true := by decide +kernel
private theorem cert210_1 : Covers 881892416 882940992 :=
  covers_five 881892416 64 8192 prec210_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass210_1)

private def prec210_2 : ℕ := 0x4354635445543444555353343445565343454435535533443546433543453345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_2 : vtest56 882940992 64 8192 prec210_2=true := by decide +kernel
private theorem cert210_2 : Covers 882940992 883989568 :=
  covers_five 882940992 64 8192 prec210_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass210_2)

private def prec210_3 : ℕ := 0x4545344444455445363545634454544354555354354444554443463364544453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_3 : vtest56 883989568 64 8192 prec210_3=true := by decide +kernel
private theorem cert210_3 : Covers 883989568 885038144 :=
  covers_five 883989568 64 8192 prec210_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass210_3)

private theorem cert210 : Covers 880843840 885038144 := (covers_join cert210_0 (covers_join cert210_1 (covers_join cert210_2 cert210_3)))

private def prec211_0 : ℕ := 0x5454464444753535444545454434544545444734453554553565644455433345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_0 : vtest56 885038144 64 8192 prec211_0=true := by decide +kernel
private theorem cert211_0 : Covers 885038144 886086720 :=
  covers_five 885038144 64 8192 prec211_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass211_0)

private def prec211_1 : ℕ := 0x4474434345454363343345456634544344644455544446556543755335633563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_1 : vtest56 886086720 64 8192 prec211_1=true := by decide +kernel
private theorem cert211_1 : Covers 886086720 887135296 :=
  covers_five 886086720 64 8192 prec211_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass211_1)

private def prec211_2 : ℕ := 0x6534444453643443333335544534535644445344445444554455364474363463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_2 : vtest56 887135296 64 8192 prec211_2=true := by decide +kernel
private theorem cert211_2 : Covers 887135296 888183872 :=
  covers_five 887135296 64 8192 prec211_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass211_2)

private def prec211_3 : ℕ := 0x6435434853444546434334445354364535444453353433544444744444364434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_3 : vtest56 888183872 64 8192 prec211_3=true := by decide +kernel
private theorem cert211_3 : Covers 888183872 889232448 :=
  covers_five 888183872 64 8192 prec211_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass211_3)

private theorem cert211 : Covers 885038144 889232448 := (covers_join cert211_0 (covers_join cert211_1 (covers_join cert211_2 cert211_3)))

private def prec212_0 : ℕ := 0x4444355373438353454364643434444663454343436344454445563567574446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_0 : vtest56 889232448 64 8192 prec212_0=true := by decide +kernel
private theorem cert212_0 : Covers 889232448 890281024 :=
  covers_five 889232448 64 8192 prec212_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass212_0)

private def prec212_1 : ℕ := 0x4435364564443564335645434446475334355434337354438454436554433644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_1 : vtest56 890281024 64 8192 prec212_1=true := by decide +kernel
private theorem cert212_1 : Covers 890281024 891329600 :=
  covers_five 890281024 64 8192 prec212_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass212_1)

private def prec212_2 : ℕ := 0x4374454653444454453344363434443434454444534445465453445644344544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_2 : vtest56 891329600 64 8192 prec212_2=true := by decide +kernel
private theorem cert212_2 : Covers 891329600 892378176 :=
  covers_five 891329600 64 8192 prec212_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass212_2)

private def prec212_3 : ℕ := 0x4644464754445436366344435535344433476464444533343434745476463453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_3 : vtest56 892378176 64 8192 prec212_3=true := by decide +kernel
private theorem cert212_3 : Covers 892378176 893426752 :=
  covers_five 892378176 64 8192 prec212_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass212_3)

private theorem cert212 : Covers 889232448 893426752 := (covers_join cert212_0 (covers_join cert212_1 (covers_join cert212_2 cert212_3)))

private def prec213_0 : ℕ := 0x4654554345545354465445643454744353443334354535443534455744444334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_0 : vtest56 893426752 64 8192 prec213_0=true := by decide +kernel
private theorem cert213_0 : Covers 893426752 894475328 :=
  covers_five 893426752 64 8192 prec213_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass213_0)

private def prec213_1 : ℕ := 0x4444543545743434454446643544564343443645374443534564433343434436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_1 : vtest56 894475328 64 8192 prec213_1=true := by decide +kernel
private theorem cert213_1 : Covers 894475328 895523904 :=
  covers_five 894475328 64 8192 prec213_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass213_1)

private def prec213_2 : ℕ := 0x3354454444334364434543645543453363546433454443433534445334465346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_2 : vtest56 895523904 64 8192 prec213_2=true := by decide +kernel
private theorem cert213_2 : Covers 895523904 896572480 :=
  covers_five 895523904 64 8192 prec213_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass213_2)

private def prec213_3 : ℕ := 0x4444653355443443544554543544455536434456544654443443354454445767
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_3 : vtest56 896572480 64 8192 prec213_3=true := by decide +kernel
private theorem cert213_3 : Covers 896572480 897621056 :=
  covers_five 896572480 64 8192 prec213_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass213_3)

private theorem cert213 : Covers 893426752 897621056 := (covers_join cert213_0 (covers_join cert213_1 (covers_join cert213_2 cert213_3)))

private def prec214_0 : ℕ := 0x4443543464544354444445654635434444455665333644345554544444343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_0 : vtest56 897621056 64 8192 prec214_0=true := by decide +kernel
private theorem cert214_0 : Covers 897621056 898669632 :=
  covers_five 897621056 64 8192 prec214_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass214_0)

private def prec214_1 : ℕ := 0x5443344855435453344533336454465464437354353446553456564445334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_1 : vtest56 898669632 64 8192 prec214_1=true := by decide +kernel
private theorem cert214_1 : Covers 898669632 899718208 :=
  covers_five 898669632 64 8192 prec214_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass214_1)

private def prec214_2 : ℕ := 0x6344457346733433454444544344454344463436643743443445346333445454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_2 : vtest56 899718208 64 8192 prec214_2=true := by decide +kernel
private theorem cert214_2 : Covers 899718208 900766784 :=
  covers_five 899718208 64 8192 prec214_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass214_2)

private def prec214_3 : ℕ := 0x4644436445574533556443543344444443534435355633455433443444634346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_3 : vtest56 900766784 64 8192 prec214_3=true := by decide +kernel
private theorem cert214_3 : Covers 900766784 901815360 :=
  covers_five 900766784 64 8192 prec214_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass214_3)

private theorem cert214 : Covers 897621056 901815360 := (covers_join cert214_0 (covers_join cert214_1 (covers_join cert214_2 cert214_3)))

private def prec215_0 : ℕ := 0x3344355855444434444344544455345355735433456534654853564653333454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_0 : vtest56 901815360 64 8192 prec215_0=true := by decide +kernel
private theorem cert215_0 : Covers 901815360 902863936 :=
  covers_five 901815360 64 8192 prec215_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass215_0)

private def prec215_1 : ℕ := 0x4634445354533634444653544546444454445564346343344444454464333546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_1 : vtest56 902863936 64 8192 prec215_1=true := by decide +kernel
private theorem cert215_1 : Covers 902863936 903912512 :=
  covers_five 902863936 64 8192 prec215_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass215_1)

private def prec215_2 : ℕ := 0x4333544335335734435433755335363563364643334553464545445563345674
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_2 : vtest56 903912512 64 8192 prec215_2=true := by decide +kernel
private theorem cert215_2 : Covers 903912512 904961088 :=
  covers_five 903912512 64 8192 prec215_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass215_2)

private def prec215_3 : ℕ := 0x6335353444443434458446444344445444333434544634363444645345344544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_3 : vtest56 904961088 64 8192 prec215_3=true := by decide +kernel
private theorem cert215_3 : Covers 904961088 906009664 :=
  covers_five 904961088 64 8192 prec215_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass215_3)

private theorem cert215 : Covers 901815360 906009664 := (covers_join cert215_0 (covers_join cert215_1 (covers_join cert215_2 cert215_3)))

private def prec216_0 : ℕ := 0x4453354434336644464555454436434545454355444444344345553633763343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_0 : vtest56 906009664 64 8192 prec216_0=true := by decide +kernel
private theorem cert216_0 : Covers 906009664 907058240 :=
  covers_five 906009664 64 8192 prec216_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass216_0)

private def prec216_1 : ℕ := 0x3645344535434436454474355434543636553534435546365444543444444454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_1 : vtest56 907058240 64 8192 prec216_1=true := by decide +kernel
private theorem cert216_1 : Covers 907058240 908106816 :=
  covers_five 907058240 64 8192 prec216_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass216_1)

private def prec216_2 : ℕ := 0x4344454444633554464355474434555445735443333444743345453455656454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_2 : vtest56 908106816 64 8192 prec216_2=true := by decide +kernel
private theorem cert216_2 : Covers 908106816 909155392 :=
  covers_five 908106816 64 8192 prec216_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass216_2)

private def prec216_3 : ℕ := 0x4454564455644344534453345434454364643557343553434655454538454436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_3 : vtest56 909155392 64 8192 prec216_3=true := by decide +kernel
private theorem cert216_3 : Covers 909155392 910203968 :=
  covers_five 909155392 64 8192 prec216_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass216_3)

private theorem cert216 : Covers 906009664 910203968 := (covers_join cert216_0 (covers_join cert216_1 (covers_join cert216_2 cert216_3)))

private def prec217_0 : ℕ := 0x4434344433345443745443644345643446344534353336444455344554334634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_0 : vtest56 910203968 64 8192 prec217_0=true := by decide +kernel
private theorem cert217_0 : Covers 910203968 911252544 :=
  covers_five 910203968 64 8192 prec217_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass217_0)

private def prec217_1 : ℕ := 0x6544454354454543445536443534644344473455337444374556344443534344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_1 : vtest56 911252544 64 8192 prec217_1=true := by decide +kernel
private theorem cert217_1 : Covers 911252544 912301120 :=
  covers_five 911252544 64 8192 prec217_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass217_1)

private def prec217_2 : ℕ := 0x3545464546444444353573464335354433335338355434553343744443564354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_2 : vtest56 912301120 64 8192 prec217_2=true := by decide +kernel
private theorem cert217_2 : Covers 912301120 913349696 :=
  covers_five 912301120 64 8192 prec217_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass217_2)

private def prec217_3 : ℕ := 0x4534435843446453444344354553334544444474455543453444474546445353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_3 : vtest56 913349696 64 8192 prec217_3=true := by decide +kernel
private theorem cert217_3 : Covers 913349696 914398272 :=
  covers_five 913349696 64 8192 prec217_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass217_3)

private theorem cert217 : Covers 910203968 914398272 := (covers_join cert217_0 (covers_join cert217_1 (covers_join cert217_2 cert217_3)))

private def prec218_0 : ℕ := 0x3444593463444545443354343553354437343486454444435434444444333348
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_0 : vtest56 914398272 64 8192 prec218_0=true := by decide +kernel
private theorem cert218_0 : Covers 914398272 915446848 :=
  covers_five 914398272 64 8192 prec218_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass218_0)

private def prec218_1 : ℕ := 0x3445454443455584434435336446347445456445433447645444476545576475
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_1 : vtest56 915446848 64 8192 prec218_1=true := by decide +kernel
private theorem cert218_1 : Covers 915446848 916495424 :=
  covers_five 915446848 64 8192 prec218_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass218_1)

private def prec218_2 : ℕ := 0x344543433475545344456643a544645534463443635846744535456544455345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_2 : vtest56 916495424 64 8192 prec218_2=true := by decide +kernel
private theorem cert218_2 : Covers 916495424 917544000 :=
  covers_five 916495424 64 8192 prec218_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass218_2)

private def prec218_3 : ℕ := 0x5634354455454544464334534336544544764353544444453344444444445367
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_3 : vtest56 917544000 64 8192 prec218_3=true := by decide +kernel
private theorem cert218_3 : Covers 917544000 918592576 :=
  covers_five 917544000 64 8192 prec218_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass218_3)

private theorem cert218 : Covers 914398272 918592576 := (covers_join cert218_0 (covers_join cert218_1 (covers_join cert218_2 cert218_3)))

private def prec219_0 : ℕ := 0x5433443564445443436556543434364343565535445435444444433754555345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_0 : vtest56 918592576 64 8192 prec219_0=true := by decide +kernel
private theorem cert219_0 : Covers 918592576 919641152 :=
  covers_five 918592576 64 8192 prec219_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass219_0)

private def prec219_1 : ℕ := 0x4574333356453463344445563444454335544455333443553443554334444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_1 : vtest56 919641152 64 8192 prec219_1=true := by decide +kernel
private theorem cert219_1 : Covers 919641152 920689728 :=
  covers_five 919641152 64 8192 prec219_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass219_1)

private def prec219_2 : ℕ := 0x7447454434543455554554533564555344547444434333366333843354644444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_2 : vtest56 920689728 64 8192 prec219_2=true := by decide +kernel
private theorem cert219_2 : Covers 920689728 921738304 :=
  covers_five 920689728 64 8192 prec219_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass219_2)

private def prec219_3 : ℕ := 0x5464345544733435454453644335434555354446435445335675545445446434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_3 : vtest56 921738304 64 8192 prec219_3=true := by decide +kernel
private theorem cert219_3 : Covers 921738304 922786880 :=
  covers_five 921738304 64 8192 prec219_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass219_3)

private theorem cert219 : Covers 918592576 922786880 := (covers_join cert219_0 (covers_join cert219_1 (covers_join cert219_2 cert219_3)))

private def prec220_0 : ℕ := 0x4365534353a64363443443385435444453434486573543433344343445458543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_0 : vtest56 922786880 64 8192 prec220_0=true := by decide +kernel
private theorem cert220_0 : Covers 922786880 923835456 :=
  covers_five 922786880 64 8192 prec220_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass220_0)

private def prec220_1 : ℕ := 0x4454445455457546445545433365633644534546556453544444435653455644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_1 : vtest56 923835456 64 8192 prec220_1=true := by decide +kernel
private theorem cert220_1 : Covers 923835456 924884032 :=
  covers_five 923835456 64 8192 prec220_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass220_1)

private def prec220_2 : ℕ := 0x4445545534636654434544444456434544547444554644655637366354444533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_2 : vtest56 924884032 64 8192 prec220_2=true := by decide +kernel
private theorem cert220_2 : Covers 924884032 925932608 :=
  covers_five 924884032 64 8192 prec220_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass220_2)

private def prec220_3 : ℕ := 0x3443465334446434533346465333545353455444544355563455345543544336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_3 : vtest56 925932608 64 8192 prec220_3=true := by decide +kernel
private theorem cert220_3 : Covers 925932608 926981184 :=
  covers_five 925932608 64 8192 prec220_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass220_3)

private theorem cert220 : Covers 922786880 926981184 := (covers_join cert220_0 (covers_join cert220_1 (covers_join cert220_2 cert220_3)))

private def prec221_0 : ℕ := 0x3433353533453736436444554684436446444445644454735344545465445645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_0 : vtest56 926981184 64 8192 prec221_0=true := by decide +kernel
private theorem cert221_0 : Covers 926981184 928029760 :=
  covers_five 926981184 64 8192 prec221_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass221_0)

private def prec221_1 : ℕ := 0x5335433445353545454543634453444443433534553445434633345536433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_1 : vtest56 928029760 64 8192 prec221_1=true := by decide +kernel
private theorem cert221_1 : Covers 928029760 929078336 :=
  covers_five 928029760 64 8192 prec221_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass221_1)

private def prec221_2 : ℕ := 0x4644444343595434443338633434435534343454643463444443434353333454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_2 : vtest56 929078336 64 8192 prec221_2=true := by decide +kernel
private theorem cert221_2 : Covers 929078336 930126912 :=
  covers_five 929078336 64 8192 prec221_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass221_2)

private def prec221_3 : ℕ := 0x5343544555344646436533344456655445544334656553444653534344555643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_3 : vtest56 930126912 64 8192 prec221_3=true := by decide +kernel
private theorem cert221_3 : Covers 930126912 931175488 :=
  covers_five 930126912 64 8192 prec221_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass221_3)

private theorem cert221 : Covers 926981184 931175488 := (covers_join cert221_0 (covers_join cert221_1 (covers_join cert221_2 cert221_3)))

private def prec222_0 : ℕ := 0x5334444333344443373343444444343673435353455444434436463543353344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_0 : vtest56 931175488 64 8192 prec222_0=true := by decide +kernel
private theorem cert222_0 : Covers 931175488 932224064 :=
  covers_five 931175488 64 8192 prec222_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass222_0)

private def prec222_1 : ℕ := 0x7445344554335454445543346438433434345344454444554644444633444664
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_1 : vtest56 932224064 64 8192 prec222_1=true := by decide +kernel
private theorem cert222_1 : Covers 932224064 933272640 :=
  covers_five 932224064 64 8192 prec222_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass222_1)

private def prec222_2 : ℕ := 0x5555445534444354554534574454545455454353334535445445435445543554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_2 : vtest56 933272640 64 8192 prec222_2=true := by decide +kernel
private theorem cert222_2 : Covers 933272640 934321216 :=
  covers_five 933272640 64 8192 prec222_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass222_2)

private def prec222_3 : ℕ := 0x3534643355544355634636544345535334445334434456454654534534533754
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_3 : vtest56 934321216 64 8192 prec222_3=true := by decide +kernel
private theorem cert222_3 : Covers 934321216 935369792 :=
  covers_five 934321216 64 8192 prec222_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass222_3)

private theorem cert222 : Covers 931175488 935369792 := (covers_join cert222_0 (covers_join cert222_1 (covers_join cert222_2 cert222_3)))

private def prec223_0 : ℕ := 0x5533545654435664344454444443674483563553335654433654444455534354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_0 : vtest56 935369792 64 8192 prec223_0=true := by decide +kernel
private theorem cert223_0 : Covers 935369792 936418368 :=
  covers_five 935369792 64 8192 prec223_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass223_0)

private def prec223_1 : ℕ := 0x6336354563563434545345533554433546435543446453444336443344486444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_1 : vtest56 936418368 64 8192 prec223_1=true := by decide +kernel
private theorem cert223_1 : Covers 936418368 937466944 :=
  covers_five 936418368 64 8192 prec223_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass223_1)

private def prec223_2 : ℕ := 0x5344543543355353633665465545746358445343335593445436445355535594
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_2 : vtest56 937466944 64 8192 prec223_2=true := by decide +kernel
private theorem cert223_2 : Covers 937466944 938515520 :=
  covers_five 937466944 64 8192 prec223_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass223_2)

private def prec223_3 : ℕ := 0x4343436655345354343446444454553454546343454346444355455564344448
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_3 : vtest56 938515520 64 8192 prec223_3=true := by decide +kernel
private theorem cert223_3 : Covers 938515520 939564096 :=
  covers_five 938515520 64 8192 prec223_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass223_3)

private theorem cert223 : Covers 935369792 939564096 := (covers_join cert223_0 (covers_join cert223_1 (covers_join cert223_2 cert223_3)))

private def prec224_0 : ℕ := 0x4444444334743333343353433344434654435565443354335354533334546645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_0 : vtest56 939564096 64 8192 prec224_0=true := by decide +kernel
private theorem cert224_0 : Covers 939564096 940612672 :=
  covers_five 939564096 64 8192 prec224_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass224_0)

private def prec224_1 : ℕ := 0x3535564344334435454345543535446454454643443534355345534534544847
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_1 : vtest56 940612672 64 8192 prec224_1=true := by decide +kernel
private theorem cert224_1 : Covers 940612672 941661248 :=
  covers_five 940612672 64 8192 prec224_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass224_1)

private def prec224_2 : ℕ := 0x4755454635444334355434446443344345547445536534444343475434447446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_2 : vtest56 941661248 64 8192 prec224_2=true := by decide +kernel
private theorem cert224_2 : Covers 941661248 942709824 :=
  covers_five 941661248 64 8192 prec224_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass224_2)

private def prec224_3 : ℕ := 0x5444453644454445545455354563346433483544455433634444554464447363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_3 : vtest56 942709824 64 8192 prec224_3=true := by decide +kernel
private theorem cert224_3 : Covers 942709824 943758400 :=
  covers_five 942709824 64 8192 prec224_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass224_3)

private theorem cert224 : Covers 939564096 943758400 := (covers_join cert224_0 (covers_join cert224_1 (covers_join cert224_2 cert224_3)))

private def prec225_0 : ℕ := 0x3544445454454545535446665434544334454346344653546375353446554544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_0 : vtest56 943758400 64 8192 prec225_0=true := by decide +kernel
private theorem cert225_0 : Covers 943758400 944806976 :=
  covers_five 943758400 64 8192 prec225_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass225_0)

private def prec225_1 : ℕ := 0x5444465443345544744533445334654344533356355734574463543455346334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_1 : vtest56 944806976 64 8192 prec225_1=true := by decide +kernel
private theorem cert225_1 : Covers 944806976 945855552 :=
  covers_five 944806976 64 8192 prec225_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass225_1)

private def prec225_2 : ℕ := 0x3434445333644443343744363363543534643555933635544434553533343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_2 : vtest56 945855552 64 8192 prec225_2=true := by decide +kernel
private theorem cert225_2 : Covers 945855552 946904128 :=
  covers_five 945855552 64 8192 prec225_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass225_2)

private def prec225_3 : ℕ := 0x4533446544545356646533434343554466353336553554744744345454643456
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_3 : vtest56 946904128 64 8192 prec225_3=true := by decide +kernel
private theorem cert225_3 : Covers 946904128 947952704 :=
  covers_five 946904128 64 8192 prec225_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass225_3)

private theorem cert225 : Covers 943758400 947952704 := (covers_join cert225_0 (covers_join cert225_1 (covers_join cert225_2 cert225_3)))

private def prec226_0 : ℕ := 0x4454643455444434343536345434355453645355443567654456445344444344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_0 : vtest56 947952704 64 8192 prec226_0=true := by decide +kernel
private theorem cert226_0 : Covers 947952704 949001280 :=
  covers_five 947952704 64 8192 prec226_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass226_0)

private def prec226_1 : ℕ := 0x3a43544673464443453545464653335443333464533453434834654455333554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_1 : vtest56 949001280 64 8192 prec226_1=true := by decide +kernel
private theorem cert226_1 : Covers 949001280 950049856 :=
  covers_five 949001280 64 8192 prec226_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass226_1)

private def prec226_2 : ℕ := 0x6473454353453534443554445544434433444534443735444454443565343743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_2 : vtest56 950049856 64 8192 prec226_2=true := by decide +kernel
private theorem cert226_2 : Covers 950049856 951098432 :=
  covers_five 950049856 64 8192 prec226_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass226_2)

private def prec226_3 : ℕ := 0x6456334734443455645743543433433553364453435434638454835445433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_3 : vtest56 951098432 64 8192 prec226_3=true := by decide +kernel
private theorem cert226_3 : Covers 951098432 952147008 :=
  covers_five 951098432 64 8192 prec226_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass226_3)

private theorem cert226 : Covers 947952704 952147008 := (covers_join cert226_0 (covers_join cert226_1 (covers_join cert226_2 cert226_3)))

private def prec227_0 : ℕ := 0x5534444444444433434454344334444443354344543443457844545345345346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_0 : vtest56 952147008 64 8192 prec227_0=true := by decide +kernel
private theorem cert227_0 : Covers 952147008 953195584 :=
  covers_five 952147008 64 8192 prec227_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass227_0)

private def prec227_1 : ℕ := 0x4655343556363544644444446344444434543444654355534543357453544445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_1 : vtest56 953195584 64 8192 prec227_1=true := by decide +kernel
private theorem cert227_1 : Covers 953195584 954244160 :=
  covers_five 953195584 64 8192 prec227_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass227_1)

private def prec227_2 : ℕ := 0x3336354644545464446543664354446335354643434444433464444355334554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_2 : vtest56 954244160 64 8192 prec227_2=true := by decide +kernel
private theorem cert227_2 : Covers 954244160 955292736 :=
  covers_five 954244160 64 8192 prec227_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass227_2)

private def prec227_3 : ℕ := 0x4544435443474744364334455564544644544464444336544364444464454534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_3 : vtest56 955292736 64 8192 prec227_3=true := by decide +kernel
private theorem cert227_3 : Covers 955292736 956341312 :=
  covers_five 955292736 64 8192 prec227_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass227_3)

private theorem cert227 : Covers 952147008 956341312 := (covers_join cert227_0 (covers_join cert227_1 (covers_join cert227_2 cert227_3)))

private def prec228_0 : ℕ := 0x6463534444355464534458544465533444355345545443544466635335645444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_0 : vtest56 956341312 64 8192 prec228_0=true := by decide +kernel
private theorem cert228_0 : Covers 956341312 957389888 :=
  covers_five 956341312 64 8192 prec228_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass228_0)

private def prec228_1 : ℕ := 0x7455345353335356334549433445444445343444464465334534646464336445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_1 : vtest56 957389888 64 8192 prec228_1=true := by decide +kernel
private theorem cert228_1 : Covers 957389888 958438464 :=
  covers_five 957389888 64 8192 prec228_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass228_1)

private def prec228_2 : ℕ := 0x4454354553546444434444664373553344744754448545545544543345366344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_2 : vtest56 958438464 64 8192 prec228_2=true := by decide +kernel
private theorem cert228_2 : Covers 958438464 959487040 :=
  covers_five 958438464 64 8192 prec228_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass228_2)

private def prec228_3 : ℕ := 0x4434433553756553656444344343663343434344436455355344356446334644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_3 : vtest56 959487040 64 8192 prec228_3=true := by decide +kernel
private theorem cert228_3 : Covers 959487040 960535616 :=
  covers_five 959487040 64 8192 prec228_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass228_3)

private theorem cert228 : Covers 956341312 960535616 := (covers_join cert228_0 (covers_join cert228_1 (covers_join cert228_2 cert228_3)))

private def prec229_0 : ℕ := 0x5644564344434433745445746437344433445444434344433446634544434454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_0 : vtest56 960535616 64 8192 prec229_0=true := by decide +kernel
private theorem cert229_0 : Covers 960535616 961584192 :=
  covers_five 960535616 64 8192 prec229_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass229_0)

private def prec229_1 : ℕ := 0x4443454344465554566344444653445544434434343654444545454444643355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_1 : vtest56 961584192 64 8192 prec229_1=true := by decide +kernel
private theorem cert229_1 : Covers 961584192 962632768 :=
  covers_five 961584192 64 8192 prec229_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass229_1)

private def prec229_2 : ℕ := 0x6343445457543335335444545444355336474433444443547433544545344335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_2 : vtest56 962632768 64 8192 prec229_2=true := by decide +kernel
private theorem cert229_2 : Covers 962632768 963681344 :=
  covers_five 962632768 64 8192 prec229_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass229_2)

private def prec229_3 : ℕ := 0x4544444644444554344345545745354643354444345435535573436553374346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_3 : vtest56 963681344 64 8192 prec229_3=true := by decide +kernel
private theorem cert229_3 : Covers 963681344 964729920 :=
  covers_five 963681344 64 8192 prec229_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass229_3)

private theorem cert229 : Covers 960535616 964729920 := (covers_join cert229_0 (covers_join cert229_1 (covers_join cert229_2 cert229_3)))

private def prec230_0 : ℕ := 0x4445443544333743465435453444543445334544543445355635534443335344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_0 : vtest56 964729920 64 8192 prec230_0=true := by decide +kernel
private theorem cert230_0 : Covers 964729920 965778496 :=
  covers_five 964729920 64 8192 prec230_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass230_0)

private def prec230_1 : ℕ := 0x5444333354345844454444444636554446354444453744444534536343447434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_1 : vtest56 965778496 64 8192 prec230_1=true := by decide +kernel
private theorem cert230_1 : Covers 965778496 966827072 :=
  covers_five 965778496 64 8192 prec230_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass230_1)

private def prec230_2 : ℕ := 0x4445333564493334445653545535764343453434354734446353444645346836
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_2 : vtest56 966827072 64 8192 prec230_2=true := by decide +kernel
private theorem cert230_2 : Covers 966827072 967875648 :=
  covers_five 966827072 64 8192 prec230_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass230_2)

private def prec230_3 : ℕ := 0x4556435544547654653564544734535454555434536534333544334534343536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_3 : vtest56 967875648 64 8192 prec230_3=true := by decide +kernel
private theorem cert230_3 : Covers 967875648 968924224 :=
  covers_five 967875648 64 8192 prec230_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass230_3)

private theorem cert230 : Covers 964729920 968924224 := (covers_join cert230_0 (covers_join cert230_1 (covers_join cert230_2 cert230_3)))

private def prec231_0 : ℕ := 0x8555643334543533344334674463445344345445554446464444534545334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_0 : vtest56 968924224 64 8192 prec231_0=true := by decide +kernel
private theorem cert231_0 : Covers 968924224 969972800 :=
  covers_five 968924224 64 8192 prec231_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass231_0)

private def prec231_1 : ℕ := 0x9445334443444653533354853444556334564443443344534534474544753436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_1 : vtest56 969972800 64 8192 prec231_1=true := by decide +kernel
private theorem cert231_1 : Covers 969972800 971021376 :=
  covers_five 969972800 64 8192 prec231_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass231_1)

private def prec231_2 : ℕ := 0x5435455434643354434433444433446535543464447657335538364465533443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_2 : vtest56 971021376 64 8192 prec231_2=true := by decide +kernel
private theorem cert231_2 : Covers 971021376 972069952 :=
  covers_five 971021376 64 8192 prec231_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass231_2)

private def prec231_3 : ℕ := 0x4434344355535334364545445473435443544345437554355554454544753454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_3 : vtest56 972069952 64 8192 prec231_3=true := by decide +kernel
private theorem cert231_3 : Covers 972069952 973118528 :=
  covers_five 972069952 64 8192 prec231_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass231_3)

private theorem cert231 : Covers 968924224 973118528 := (covers_join cert231_0 (covers_join cert231_1 (covers_join cert231_2 cert231_3)))

private def prec232_0 : ℕ := 0x6336334474434433344346833454445435456454444575444463453443564434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_0 : vtest56 973118528 64 8192 prec232_0=true := by decide +kernel
private theorem cert232_0 : Covers 973118528 974167104 :=
  covers_five 973118528 64 8192 prec232_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass232_0)

private def prec232_1 : ℕ := 0x4345545545445564453534543443445354454455474463335836573463644645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_1 : vtest56 974167104 64 8192 prec232_1=true := by decide +kernel
private theorem cert232_1 : Covers 974167104 975215680 :=
  covers_five 974167104 64 8192 prec232_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass232_1)

private def prec232_2 : ℕ := 0x3536446444563444464445454444464434536445334344556454334434453634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_2 : vtest56 975215680 64 8192 prec232_2=true := by decide +kernel
private theorem cert232_2 : Covers 975215680 976264256 :=
  covers_five 975215680 64 8192 prec232_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass232_2)

private def prec232_3 : ℕ := 0x3443543343445543444344746644654666534343443456445533344553543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_3 : vtest56 976264256 64 8192 prec232_3=true := by decide +kernel
private theorem cert232_3 : Covers 976264256 977312832 :=
  covers_five 976264256 64 8192 prec232_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass232_3)

private theorem cert232 : Covers 973118528 977312832 := (covers_join cert232_0 (covers_join cert232_1 (covers_join cert232_2 cert232_3)))

private def prec233_0 : ℕ := 0x4744554545646434435445344563754448347445463643576543543473543464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_0 : vtest56 977312832 64 8192 prec233_0=true := by decide +kernel
private theorem cert233_0 : Covers 977312832 978361408 :=
  covers_five 977312832 64 8192 prec233_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass233_0)

private def prec233_1 : ℕ := 0x4444534346454544344345455453344564535545444565475434534544664554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_1 : vtest56 978361408 64 8192 prec233_1=true := by decide +kernel
private theorem cert233_1 : Covers 978361408 979409984 :=
  covers_five 978361408 64 8192 prec233_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass233_1)

private def prec233_2 : ℕ := 0x4447554443354344447543476444447443444554545453544345435535355644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_2 : vtest56 979409984 64 8192 prec233_2=true := by decide +kernel
private theorem cert233_2 : Covers 979409984 980458560 :=
  covers_five 979409984 64 8192 prec233_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass233_2)

private def prec233_3 : ℕ := 0x6544345443544543444344454356343535346544354574455444544453575344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_3 : vtest56 980458560 64 8192 prec233_3=true := by decide +kernel
private theorem cert233_3 : Covers 980458560 981507136 :=
  covers_five 980458560 64 8192 prec233_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass233_3)

private theorem cert233 : Covers 977312832 981507136 := (covers_join cert233_0 (covers_join cert233_1 (covers_join cert233_2 cert233_3)))

private def prec234_0 : ℕ := 0x3353445544544444354544534484535464444534647633443445546433544335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_0 : vtest56 981507136 64 8192 prec234_0=true := by decide +kernel
private theorem cert234_0 : Covers 981507136 982555712 :=
  covers_five 981507136 64 8192 prec234_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass234_0)

private def prec234_1 : ℕ := 0x3443553455434444434733444643353356537455443443433436333344554463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_1 : vtest56 982555712 64 8192 prec234_1=true := by decide +kernel
private theorem cert234_1 : Covers 982555712 983604288 :=
  covers_five 982555712 64 8192 prec234_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass234_1)

private def prec234_2 : ℕ := 0x3354874453443534444454553544343444444444443753435433477545445436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_2 : vtest56 983604288 64 8192 prec234_2=true := by decide +kernel
private theorem cert234_2 : Covers 983604288 984652864 :=
  covers_five 983604288 64 8192 prec234_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass234_2)

private def prec234_3 : ℕ := 0x3434554563345354445344445344333353344445353443335436434443464744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_3 : vtest56 984652864 64 8192 prec234_3=true := by decide +kernel
private theorem cert234_3 : Covers 984652864 985701440 :=
  covers_five 984652864 64 8192 prec234_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass234_3)

private theorem cert234 : Covers 981507136 985701440 := (covers_join cert234_0 (covers_join cert234_1 (covers_join cert234_2 cert234_3)))

private def prec235_0 : ℕ := 0x6344553554445455543344444647433655343353333444444555456454453654
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_0 : vtest56 985701440 64 8192 prec235_0=true := by decide +kernel
private theorem cert235_0 : Covers 985701440 986750016 :=
  covers_five 985701440 64 8192 prec235_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass235_0)

private def prec235_1 : ℕ := 0x4443443744455443464434343345334445333345368434365345444534536343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_1 : vtest56 986750016 64 8192 prec235_1=true := by decide +kernel
private theorem cert235_1 : Covers 986750016 987798592 :=
  covers_five 986750016 64 8192 prec235_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass235_1)

private def prec235_2 : ℕ := 0x3544434344843553434445343445354454546535443445663444645435553443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_2 : vtest56 987798592 64 8192 prec235_2=true := by decide +kernel
private theorem cert235_2 : Covers 987798592 988847168 :=
  covers_five 987798592 64 8192 prec235_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass235_2)

private def prec235_3 : ℕ := 0x4544445746544645443336344554435433344443345834555455443434355335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_3 : vtest56 988847168 64 8192 prec235_3=true := by decide +kernel
private theorem cert235_3 : Covers 988847168 989895744 :=
  covers_five 988847168 64 8192 prec235_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass235_3)

private theorem cert235 : Covers 985701440 989895744 := (covers_join cert235_0 (covers_join cert235_1 (covers_join cert235_2 cert235_3)))

private def prec236_0 : ℕ := 0x5344644346535444344646534546533463555654443345557455447663345455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_0 : vtest56 989895744 64 8192 prec236_0=true := by decide +kernel
private theorem cert236_0 : Covers 989895744 990944320 :=
  covers_five 989895744 64 8192 prec236_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass236_0)

private def prec236_1 : ℕ := 0x5385334544534446544355353344354537536545354534474364333466443464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_1 : vtest56 990944320 64 8192 prec236_1=true := by decide +kernel
private theorem cert236_1 : Covers 990944320 991992896 :=
  covers_five 990944320 64 8192 prec236_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass236_1)

private def prec236_2 : ℕ := 0x6454353564643433365644435554335554444444455664554546334333554445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_2 : vtest56 991992896 64 8192 prec236_2=true := by decide +kernel
private theorem cert236_2 : Covers 991992896 993041472 :=
  covers_five 991992896 64 8192 prec236_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass236_2)

private def prec236_3 : ℕ := 0x3555557456546577344454333453534554444444335436644435344347533433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_3 : vtest56 993041472 64 8192 prec236_3=true := by decide +kernel
private theorem cert236_3 : Covers 993041472 994090048 :=
  covers_five 993041472 64 8192 prec236_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass236_3)

private theorem cert236 : Covers 989895744 994090048 := (covers_join cert236_0 (covers_join cert236_1 (covers_join cert236_2 cert236_3)))

private def prec237_0 : ℕ := 0x4434434444354353354444433443354444555353444345365444756434434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_0 : vtest56 994090048 64 8192 prec237_0=true := by decide +kernel
private theorem cert237_0 : Covers 994090048 995138624 :=
  covers_five 994090048 64 8192 prec237_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass237_0)

private def prec237_1 : ℕ := 0x4654643344345456444744346436455555543534645334557365543353334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_1 : vtest56 995138624 64 8192 prec237_1=true := by decide +kernel
private theorem cert237_1 : Covers 995138624 996187200 :=
  covers_five 995138624 64 8192 prec237_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass237_1)

private def prec237_2 : ℕ := 0x4534445433443453434354337753343644435545655446435354433544444443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_2 : vtest56 996187200 64 8192 prec237_2=true := by decide +kernel
private theorem cert237_2 : Covers 996187200 997235776 :=
  covers_five 996187200 64 8192 prec237_2 (by decide) (by decide) (vtest56_pass _ _ _ _ pass237_2)

private def prec237_3 : ℕ := 0x3463433456564345454443344444455474335335333357643434455447545476
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_3 : vtest56 997235776 64 8192 prec237_3=true := by decide +kernel
private theorem cert237_3 : Covers 997235776 998284352 :=
  covers_five 997235776 64 8192 prec237_3 (by decide) (by decide) (vtest56_pass _ _ _ _ pass237_3)

private theorem cert237 : Covers 994090048 998284352 := (covers_join cert237_0 (covers_join cert237_1 (covers_join cert237_2 cert237_3)))

private def prec238_0 : ℕ := 0x6563543434354644675545554444473334555364355533337755444433545434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238_0 : vtest56 998284352 64 8192 prec238_0=true := by decide +kernel
private theorem cert238_0 : Covers 998284352 999332928 :=
  covers_five 998284352 64 8192 prec238_0 (by decide) (by decide) (vtest56_pass _ _ _ _ pass238_0)

private def prec238_1 : ℕ := 0x443855534367344374333544334656445545654445464565
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238_1 : vtest56 999332928 48 8192 prec238_1=true := by decide +kernel
private theorem cert238_1 : Covers 999332928 1000119360 :=
  covers_five 999332928 48 8192 prec238_1 (by decide) (by decide) (vtest56_pass _ _ _ _ pass238_1)

private theorem cert238 : Covers 998284352 1000119360 := (covers_join cert238_0 cert238_1)

private theorem region4234304_12622912 : Covers 4234304 12622912 := covers_join cert1 cert2

private theorem region40000_12622912 : Covers 40000 12622912 := covers_join cert0 region4234304_12622912

private theorem region12622912_21011520 : Covers 12622912 21011520 := covers_join cert3 cert4

private theorem region21011520_29400128 : Covers 21011520 29400128 := covers_join cert5 cert6

private theorem region12622912_29400128 : Covers 12622912 29400128 := covers_join region12622912_21011520 region21011520_29400128

private theorem region40000_29400128 : Covers 40000 29400128 := covers_join region40000_12622912 region12622912_29400128

private theorem region33594432_41983040 : Covers 33594432 41983040 := covers_join cert8 cert9

private theorem region29400128_41983040 : Covers 29400128 41983040 := covers_join cert7 region33594432_41983040

private theorem region41983040_50371648 : Covers 41983040 50371648 := covers_join cert10 cert11

private theorem region50371648_58760256 : Covers 50371648 58760256 := covers_join cert12 cert13

private theorem region41983040_58760256 : Covers 41983040 58760256 := covers_join region41983040_50371648 region50371648_58760256

private theorem region29400128_58760256 : Covers 29400128 58760256 := covers_join region29400128_41983040 region41983040_58760256

private theorem region40000_58760256 : Covers 40000 58760256 := covers_join region40000_29400128 region29400128_58760256

private theorem region62954560_71343168 : Covers 62954560 71343168 := covers_join cert15 cert16

private theorem region58760256_71343168 : Covers 58760256 71343168 := covers_join cert14 region62954560_71343168

private theorem region71343168_79731776 : Covers 71343168 79731776 := covers_join cert17 cert18

private theorem region79731776_88120384 : Covers 79731776 88120384 := covers_join cert19 cert20

private theorem region71343168_88120384 : Covers 71343168 88120384 := covers_join region71343168_79731776 region79731776_88120384

private theorem region58760256_88120384 : Covers 58760256 88120384 := covers_join region58760256_71343168 region71343168_88120384

private theorem region88120384_96508992 : Covers 88120384 96508992 := covers_join cert21 cert22

private theorem region96508992_104897600 : Covers 96508992 104897600 := covers_join cert23 cert24

private theorem region88120384_104897600 : Covers 88120384 104897600 := covers_join region88120384_96508992 region96508992_104897600

private theorem region104897600_113286208 : Covers 104897600 113286208 := covers_join cert25 cert26

private theorem region113286208_121674816 : Covers 113286208 121674816 := covers_join cert27 cert28

private theorem region104897600_121674816 : Covers 104897600 121674816 := covers_join region104897600_113286208 region113286208_121674816

private theorem region88120384_121674816 : Covers 88120384 121674816 := covers_join region88120384_104897600 region104897600_121674816

private theorem region58760256_121674816 : Covers 58760256 121674816 := covers_join region58760256_88120384 region88120384_121674816

private theorem region40000_121674816 : Covers 40000 121674816 := covers_join region40000_58760256 region58760256_121674816

private theorem region125869120_134257728 : Covers 125869120 134257728 := covers_join cert30 cert31

private theorem region121674816_134257728 : Covers 121674816 134257728 := covers_join cert29 region125869120_134257728

private theorem region134257728_142646336 : Covers 134257728 142646336 := covers_join cert32 cert33

private theorem region142646336_151034944 : Covers 142646336 151034944 := covers_join cert34 cert35

private theorem region134257728_151034944 : Covers 134257728 151034944 := covers_join region134257728_142646336 region142646336_151034944

private theorem region121674816_151034944 : Covers 121674816 151034944 := covers_join region121674816_134257728 region134257728_151034944

private theorem region151034944_159423552 : Covers 151034944 159423552 := covers_join cert36 cert37

private theorem region159423552_167812160 : Covers 159423552 167812160 := covers_join cert38 cert39

private theorem region151034944_167812160 : Covers 151034944 167812160 := covers_join region151034944_159423552 region159423552_167812160

private theorem region167812160_176200768 : Covers 167812160 176200768 := covers_join cert40 cert41

private theorem region176200768_184589376 : Covers 176200768 184589376 := covers_join cert42 cert43

private theorem region167812160_184589376 : Covers 167812160 184589376 := covers_join region167812160_176200768 region176200768_184589376

private theorem region151034944_184589376 : Covers 151034944 184589376 := covers_join region151034944_167812160 region167812160_184589376

private theorem region121674816_184589376 : Covers 121674816 184589376 := covers_join region121674816_151034944 region151034944_184589376

private theorem region188783680_197172288 : Covers 188783680 197172288 := covers_join cert45 cert46

private theorem region184589376_197172288 : Covers 184589376 197172288 := covers_join cert44 region188783680_197172288

private theorem region197172288_205560896 : Covers 197172288 205560896 := covers_join cert47 cert48

private theorem region205560896_213949504 : Covers 205560896 213949504 := covers_join cert49 cert50

private theorem region197172288_213949504 : Covers 197172288 213949504 := covers_join region197172288_205560896 region205560896_213949504

private theorem region184589376_213949504 : Covers 184589376 213949504 := covers_join region184589376_197172288 region197172288_213949504

private theorem region213949504_222338112 : Covers 213949504 222338112 := covers_join cert51 cert52

private theorem region222338112_230726720 : Covers 222338112 230726720 := covers_join cert53 cert54

private theorem region213949504_230726720 : Covers 213949504 230726720 := covers_join region213949504_222338112 region222338112_230726720

private theorem region230726720_239115328 : Covers 230726720 239115328 := covers_join cert55 cert56

private theorem region239115328_247503936 : Covers 239115328 247503936 := covers_join cert57 cert58

private theorem region230726720_247503936 : Covers 230726720 247503936 := covers_join region230726720_239115328 region239115328_247503936

private theorem region213949504_247503936 : Covers 213949504 247503936 := covers_join region213949504_230726720 region230726720_247503936

private theorem region184589376_247503936 : Covers 184589376 247503936 := covers_join region184589376_213949504 region213949504_247503936

private theorem region121674816_247503936 : Covers 121674816 247503936 := covers_join region121674816_184589376 region184589376_247503936

private theorem region40000_247503936 : Covers 40000 247503936 := covers_join region40000_121674816 region121674816_247503936

private theorem region251698240_260086848 : Covers 251698240 260086848 := covers_join cert60 cert61

private theorem region247503936_260086848 : Covers 247503936 260086848 := covers_join cert59 region251698240_260086848

private theorem region260086848_268475456 : Covers 260086848 268475456 := covers_join cert62 cert63

private theorem region268475456_276864064 : Covers 268475456 276864064 := covers_join cert64 cert65

private theorem region260086848_276864064 : Covers 260086848 276864064 := covers_join region260086848_268475456 region268475456_276864064

private theorem region247503936_276864064 : Covers 247503936 276864064 := covers_join region247503936_260086848 region260086848_276864064

private theorem region276864064_285252672 : Covers 276864064 285252672 := covers_join cert66 cert67

private theorem region285252672_293641280 : Covers 285252672 293641280 := covers_join cert68 cert69

private theorem region276864064_293641280 : Covers 276864064 293641280 := covers_join region276864064_285252672 region285252672_293641280

private theorem region293641280_302029888 : Covers 293641280 302029888 := covers_join cert70 cert71

private theorem region302029888_310418496 : Covers 302029888 310418496 := covers_join cert72 cert73

private theorem region293641280_310418496 : Covers 293641280 310418496 := covers_join region293641280_302029888 region302029888_310418496

private theorem region276864064_310418496 : Covers 276864064 310418496 := covers_join region276864064_293641280 region293641280_310418496

private theorem region247503936_310418496 : Covers 247503936 310418496 := covers_join region247503936_276864064 region276864064_310418496

private theorem region314612800_323001408 : Covers 314612800 323001408 := covers_join cert75 cert76

private theorem region310418496_323001408 : Covers 310418496 323001408 := covers_join cert74 region314612800_323001408

private theorem region323001408_331390016 : Covers 323001408 331390016 := covers_join cert77 cert78

private theorem region331390016_339778624 : Covers 331390016 339778624 := covers_join cert79 cert80

private theorem region323001408_339778624 : Covers 323001408 339778624 := covers_join region323001408_331390016 region331390016_339778624

private theorem region310418496_339778624 : Covers 310418496 339778624 := covers_join region310418496_323001408 region323001408_339778624

private theorem region339778624_348167232 : Covers 339778624 348167232 := covers_join cert81 cert82

private theorem region348167232_356555840 : Covers 348167232 356555840 := covers_join cert83 cert84

private theorem region339778624_356555840 : Covers 339778624 356555840 := covers_join region339778624_348167232 region348167232_356555840

private theorem region356555840_364944448 : Covers 356555840 364944448 := covers_join cert85 cert86

private theorem region364944448_373333056 : Covers 364944448 373333056 := covers_join cert87 cert88

private theorem region356555840_373333056 : Covers 356555840 373333056 := covers_join region356555840_364944448 region364944448_373333056

private theorem region339778624_373333056 : Covers 339778624 373333056 := covers_join region339778624_356555840 region356555840_373333056

private theorem region310418496_373333056 : Covers 310418496 373333056 := covers_join region310418496_339778624 region339778624_373333056

private theorem region247503936_373333056 : Covers 247503936 373333056 := covers_join region247503936_310418496 region310418496_373333056

private theorem region377527360_385915968 : Covers 377527360 385915968 := covers_join cert90 cert91

private theorem region373333056_385915968 : Covers 373333056 385915968 := covers_join cert89 region377527360_385915968

private theorem region385915968_394304576 : Covers 385915968 394304576 := covers_join cert92 cert93

private theorem region394304576_402693184 : Covers 394304576 402693184 := covers_join cert94 cert95

private theorem region385915968_402693184 : Covers 385915968 402693184 := covers_join region385915968_394304576 region394304576_402693184

private theorem region373333056_402693184 : Covers 373333056 402693184 := covers_join region373333056_385915968 region385915968_402693184

private theorem region402693184_411081792 : Covers 402693184 411081792 := covers_join cert96 cert97

private theorem region411081792_419470400 : Covers 411081792 419470400 := covers_join cert98 cert99

private theorem region402693184_419470400 : Covers 402693184 419470400 := covers_join region402693184_411081792 region411081792_419470400

private theorem region419470400_427859008 : Covers 419470400 427859008 := covers_join cert100 cert101

private theorem region427859008_436247616 : Covers 427859008 436247616 := covers_join cert102 cert103

private theorem region419470400_436247616 : Covers 419470400 436247616 := covers_join region419470400_427859008 region427859008_436247616

private theorem region402693184_436247616 : Covers 402693184 436247616 := covers_join region402693184_419470400 region419470400_436247616

private theorem region373333056_436247616 : Covers 373333056 436247616 := covers_join region373333056_402693184 region402693184_436247616

private theorem region440441920_448830528 : Covers 440441920 448830528 := covers_join cert105 cert106

private theorem region436247616_448830528 : Covers 436247616 448830528 := covers_join cert104 region440441920_448830528

private theorem region448830528_457219136 : Covers 448830528 457219136 := covers_join cert107 cert108

private theorem region457219136_465607744 : Covers 457219136 465607744 := covers_join cert109 cert110

private theorem region448830528_465607744 : Covers 448830528 465607744 := covers_join region448830528_457219136 region457219136_465607744

private theorem region436247616_465607744 : Covers 436247616 465607744 := covers_join region436247616_448830528 region448830528_465607744

private theorem region465607744_473996352 : Covers 465607744 473996352 := covers_join cert111 cert112

private theorem region473996352_482384960 : Covers 473996352 482384960 := covers_join cert113 cert114

private theorem region465607744_482384960 : Covers 465607744 482384960 := covers_join region465607744_473996352 region473996352_482384960

private theorem region482384960_490773568 : Covers 482384960 490773568 := covers_join cert115 cert116

private theorem region490773568_499162176 : Covers 490773568 499162176 := covers_join cert117 cert118

private theorem region482384960_499162176 : Covers 482384960 499162176 := covers_join region482384960_490773568 region490773568_499162176

private theorem region465607744_499162176 : Covers 465607744 499162176 := covers_join region465607744_482384960 region482384960_499162176

private theorem region436247616_499162176 : Covers 436247616 499162176 := covers_join region436247616_465607744 region465607744_499162176

private theorem region373333056_499162176 : Covers 373333056 499162176 := covers_join region373333056_436247616 region436247616_499162176

private theorem region247503936_499162176 : Covers 247503936 499162176 := covers_join region247503936_373333056 region373333056_499162176

private theorem region40000_499162176 : Covers 40000 499162176 := covers_join region40000_247503936 region247503936_499162176

private theorem region503356480_511745088 : Covers 503356480 511745088 := covers_join cert120 cert121

private theorem region499162176_511745088 : Covers 499162176 511745088 := covers_join cert119 region503356480_511745088

private theorem region511745088_520133696 : Covers 511745088 520133696 := covers_join cert122 cert123

private theorem region520133696_528522304 : Covers 520133696 528522304 := covers_join cert124 cert125

private theorem region511745088_528522304 : Covers 511745088 528522304 := covers_join region511745088_520133696 region520133696_528522304

private theorem region499162176_528522304 : Covers 499162176 528522304 := covers_join region499162176_511745088 region511745088_528522304

private theorem region528522304_536910912 : Covers 528522304 536910912 := covers_join cert126 cert127

private theorem region536910912_545299520 : Covers 536910912 545299520 := covers_join cert128 cert129

private theorem region528522304_545299520 : Covers 528522304 545299520 := covers_join region528522304_536910912 region536910912_545299520

private theorem region545299520_553688128 : Covers 545299520 553688128 := covers_join cert130 cert131

private theorem region553688128_562076736 : Covers 553688128 562076736 := covers_join cert132 cert133

private theorem region545299520_562076736 : Covers 545299520 562076736 := covers_join region545299520_553688128 region553688128_562076736

private theorem region528522304_562076736 : Covers 528522304 562076736 := covers_join region528522304_545299520 region545299520_562076736

private theorem region499162176_562076736 : Covers 499162176 562076736 := covers_join region499162176_528522304 region528522304_562076736

private theorem region566271040_574659648 : Covers 566271040 574659648 := covers_join cert135 cert136

private theorem region562076736_574659648 : Covers 562076736 574659648 := covers_join cert134 region566271040_574659648

private theorem region574659648_583048256 : Covers 574659648 583048256 := covers_join cert137 cert138

private theorem region583048256_591436864 : Covers 583048256 591436864 := covers_join cert139 cert140

private theorem region574659648_591436864 : Covers 574659648 591436864 := covers_join region574659648_583048256 region583048256_591436864

private theorem region562076736_591436864 : Covers 562076736 591436864 := covers_join region562076736_574659648 region574659648_591436864

private theorem region591436864_599825472 : Covers 591436864 599825472 := covers_join cert141 cert142

private theorem region599825472_608214080 : Covers 599825472 608214080 := covers_join cert143 cert144

private theorem region591436864_608214080 : Covers 591436864 608214080 := covers_join region591436864_599825472 region599825472_608214080

private theorem region608214080_616602688 : Covers 608214080 616602688 := covers_join cert145 cert146

private theorem region616602688_624991296 : Covers 616602688 624991296 := covers_join cert147 cert148

private theorem region608214080_624991296 : Covers 608214080 624991296 := covers_join region608214080_616602688 region616602688_624991296

private theorem region591436864_624991296 : Covers 591436864 624991296 := covers_join region591436864_608214080 region608214080_624991296

private theorem region562076736_624991296 : Covers 562076736 624991296 := covers_join region562076736_591436864 region591436864_624991296

private theorem region499162176_624991296 : Covers 499162176 624991296 := covers_join region499162176_562076736 region562076736_624991296

private theorem region629185600_637574208 : Covers 629185600 637574208 := covers_join cert150 cert151

private theorem region624991296_637574208 : Covers 624991296 637574208 := covers_join cert149 region629185600_637574208

private theorem region637574208_645962816 : Covers 637574208 645962816 := covers_join cert152 cert153

private theorem region645962816_654351424 : Covers 645962816 654351424 := covers_join cert154 cert155

private theorem region637574208_654351424 : Covers 637574208 654351424 := covers_join region637574208_645962816 region645962816_654351424

private theorem region624991296_654351424 : Covers 624991296 654351424 := covers_join region624991296_637574208 region637574208_654351424

private theorem region654351424_662740032 : Covers 654351424 662740032 := covers_join cert156 cert157

private theorem region662740032_671128640 : Covers 662740032 671128640 := covers_join cert158 cert159

private theorem region654351424_671128640 : Covers 654351424 671128640 := covers_join region654351424_662740032 region662740032_671128640

private theorem region671128640_679517248 : Covers 671128640 679517248 := covers_join cert160 cert161

private theorem region679517248_687905856 : Covers 679517248 687905856 := covers_join cert162 cert163

private theorem region671128640_687905856 : Covers 671128640 687905856 := covers_join region671128640_679517248 region679517248_687905856

private theorem region654351424_687905856 : Covers 654351424 687905856 := covers_join region654351424_671128640 region671128640_687905856

private theorem region624991296_687905856 : Covers 624991296 687905856 := covers_join region624991296_654351424 region654351424_687905856

private theorem region692100160_700488768 : Covers 692100160 700488768 := covers_join cert165 cert166

private theorem region687905856_700488768 : Covers 687905856 700488768 := covers_join cert164 region692100160_700488768

private theorem region700488768_708877376 : Covers 700488768 708877376 := covers_join cert167 cert168

private theorem region708877376_717265984 : Covers 708877376 717265984 := covers_join cert169 cert170

private theorem region700488768_717265984 : Covers 700488768 717265984 := covers_join region700488768_708877376 region708877376_717265984

private theorem region687905856_717265984 : Covers 687905856 717265984 := covers_join region687905856_700488768 region700488768_717265984

private theorem region717265984_725654592 : Covers 717265984 725654592 := covers_join cert171 cert172

private theorem region725654592_734043200 : Covers 725654592 734043200 := covers_join cert173 cert174

private theorem region717265984_734043200 : Covers 717265984 734043200 := covers_join region717265984_725654592 region725654592_734043200

private theorem region734043200_742431808 : Covers 734043200 742431808 := covers_join cert175 cert176

private theorem region742431808_750820416 : Covers 742431808 750820416 := covers_join cert177 cert178

private theorem region734043200_750820416 : Covers 734043200 750820416 := covers_join region734043200_742431808 region742431808_750820416

private theorem region717265984_750820416 : Covers 717265984 750820416 := covers_join region717265984_734043200 region734043200_750820416

private theorem region687905856_750820416 : Covers 687905856 750820416 := covers_join region687905856_717265984 region717265984_750820416

private theorem region624991296_750820416 : Covers 624991296 750820416 := covers_join region624991296_687905856 region687905856_750820416

private theorem region499162176_750820416 : Covers 499162176 750820416 := covers_join region499162176_624991296 region624991296_750820416

private theorem region755014720_763403328 : Covers 755014720 763403328 := covers_join cert180 cert181

private theorem region750820416_763403328 : Covers 750820416 763403328 := covers_join cert179 region755014720_763403328

private theorem region763403328_771791936 : Covers 763403328 771791936 := covers_join cert182 cert183

private theorem region771791936_780180544 : Covers 771791936 780180544 := covers_join cert184 cert185

private theorem region763403328_780180544 : Covers 763403328 780180544 := covers_join region763403328_771791936 region771791936_780180544

private theorem region750820416_780180544 : Covers 750820416 780180544 := covers_join region750820416_763403328 region763403328_780180544

private theorem region780180544_788569152 : Covers 780180544 788569152 := covers_join cert186 cert187

private theorem region788569152_796957760 : Covers 788569152 796957760 := covers_join cert188 cert189

private theorem region780180544_796957760 : Covers 780180544 796957760 := covers_join region780180544_788569152 region788569152_796957760

private theorem region796957760_805346368 : Covers 796957760 805346368 := covers_join cert190 cert191

private theorem region805346368_813734976 : Covers 805346368 813734976 := covers_join cert192 cert193

private theorem region796957760_813734976 : Covers 796957760 813734976 := covers_join region796957760_805346368 region805346368_813734976

private theorem region780180544_813734976 : Covers 780180544 813734976 := covers_join region780180544_796957760 region796957760_813734976

private theorem region750820416_813734976 : Covers 750820416 813734976 := covers_join region750820416_780180544 region780180544_813734976

private theorem region817929280_826317888 : Covers 817929280 826317888 := covers_join cert195 cert196

private theorem region813734976_826317888 : Covers 813734976 826317888 := covers_join cert194 region817929280_826317888

private theorem region826317888_834706496 : Covers 826317888 834706496 := covers_join cert197 cert198

private theorem region834706496_843095104 : Covers 834706496 843095104 := covers_join cert199 cert200

private theorem region826317888_843095104 : Covers 826317888 843095104 := covers_join region826317888_834706496 region834706496_843095104

private theorem region813734976_843095104 : Covers 813734976 843095104 := covers_join region813734976_826317888 region826317888_843095104

private theorem region843095104_851483712 : Covers 843095104 851483712 := covers_join cert201 cert202

private theorem region851483712_859872320 : Covers 851483712 859872320 := covers_join cert203 cert204

private theorem region843095104_859872320 : Covers 843095104 859872320 := covers_join region843095104_851483712 region851483712_859872320

private theorem region859872320_868260928 : Covers 859872320 868260928 := covers_join cert205 cert206

private theorem region868260928_876649536 : Covers 868260928 876649536 := covers_join cert207 cert208

private theorem region859872320_876649536 : Covers 859872320 876649536 := covers_join region859872320_868260928 region868260928_876649536

private theorem region843095104_876649536 : Covers 843095104 876649536 := covers_join region843095104_859872320 region859872320_876649536

private theorem region813734976_876649536 : Covers 813734976 876649536 := covers_join region813734976_843095104 region843095104_876649536

private theorem region750820416_876649536 : Covers 750820416 876649536 := covers_join region750820416_813734976 region813734976_876649536

private theorem region880843840_889232448 : Covers 880843840 889232448 := covers_join cert210 cert211

private theorem region876649536_889232448 : Covers 876649536 889232448 := covers_join cert209 region880843840_889232448

private theorem region889232448_897621056 : Covers 889232448 897621056 := covers_join cert212 cert213

private theorem region897621056_906009664 : Covers 897621056 906009664 := covers_join cert214 cert215

private theorem region889232448_906009664 : Covers 889232448 906009664 := covers_join region889232448_897621056 region897621056_906009664

private theorem region876649536_906009664 : Covers 876649536 906009664 := covers_join region876649536_889232448 region889232448_906009664

private theorem region906009664_914398272 : Covers 906009664 914398272 := covers_join cert216 cert217

private theorem region914398272_922786880 : Covers 914398272 922786880 := covers_join cert218 cert219

private theorem region906009664_922786880 : Covers 906009664 922786880 := covers_join region906009664_914398272 region914398272_922786880

private theorem region922786880_931175488 : Covers 922786880 931175488 := covers_join cert220 cert221

private theorem region931175488_939564096 : Covers 931175488 939564096 := covers_join cert222 cert223

private theorem region922786880_939564096 : Covers 922786880 939564096 := covers_join region922786880_931175488 region931175488_939564096

private theorem region906009664_939564096 : Covers 906009664 939564096 := covers_join region906009664_922786880 region922786880_939564096

private theorem region876649536_939564096 : Covers 876649536 939564096 := covers_join region876649536_906009664 region906009664_939564096

private theorem region943758400_952147008 : Covers 943758400 952147008 := covers_join cert225 cert226

private theorem region939564096_952147008 : Covers 939564096 952147008 := covers_join cert224 region943758400_952147008

private theorem region952147008_960535616 : Covers 952147008 960535616 := covers_join cert227 cert228

private theorem region960535616_968924224 : Covers 960535616 968924224 := covers_join cert229 cert230

private theorem region952147008_968924224 : Covers 952147008 968924224 := covers_join region952147008_960535616 region960535616_968924224

private theorem region939564096_968924224 : Covers 939564096 968924224 := covers_join region939564096_952147008 region952147008_968924224

private theorem region968924224_977312832 : Covers 968924224 977312832 := covers_join cert231 cert232

private theorem region977312832_985701440 : Covers 977312832 985701440 := covers_join cert233 cert234

private theorem region968924224_985701440 : Covers 968924224 985701440 := covers_join region968924224_977312832 region977312832_985701440

private theorem region985701440_994090048 : Covers 985701440 994090048 := covers_join cert235 cert236

private theorem region994090048_1000119360 : Covers 994090048 1000119360 := covers_join cert237 cert238

private theorem region985701440_1000119360 : Covers 985701440 1000119360 := covers_join region985701440_994090048 region994090048_1000119360

private theorem region968924224_1000119360 : Covers 968924224 1000119360 := covers_join region968924224_985701440 region985701440_1000119360

private theorem region939564096_1000119360 : Covers 939564096 1000119360 := covers_join region939564096_968924224 region968924224_1000119360

private theorem region876649536_1000119360 : Covers 876649536 1000119360 := covers_join region876649536_939564096 region939564096_1000119360

private theorem region750820416_1000119360 : Covers 750820416 1000119360 := covers_join region750820416_876649536 region876649536_1000119360

private theorem region499162176_1000119360 : Covers 499162176 1000119360 := covers_join region499162176_750820416 region750820416_1000119360

private theorem region40000_1000119360 : Covers 40000 1000119360 := covers_join region40000_499162176 region499162176_1000119360

end PowerDigits56

theorem OMA.solution : OMA.R_oeis_a131617_R1.H1 := by
  intro k lo hi
  exact PowerDigits56.region40000_1000119360 k lo (by omega)
