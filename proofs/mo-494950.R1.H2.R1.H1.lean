import OMAReductions.R_mo_494950_R1_H2_R1

/-! Integer grid data for a serpentine scan of one square face. Edges are
compared with increasing tangential coordinate, so matching endpoints here
also give the reversal-insensitive matches used by the cube-walk reduction. -/
namespace CubeFaceScan

inductive Side where | left | right | bottom | top
  deriving DecidableEq, Repr

structure Move where
  x : ℤ
  y : ℤ
  enter : Side
  leave : Side
  deriving DecidableEq, Repr

def vertex (s : Side) (x y : ℤ) (b : Bool) : ℤ × ℤ :=
  let t : ℤ := if b then 1 else 0
  match s with
  | .left => (x,y+t)
  | .right => (x+1,y+t)
  | .bottom => (x+t,y)
  | .top => (x+t,y+1)

def Joined (a b : Move) : Prop := ∀ p : Bool, vertex a.leave a.x a.y p=vertex b.enter b.x b.y p

def forward (reversed : Bool) : Side := if reversed then .left else .right
def back (reversed : Bool) : Side := if reversed then .right else .left

def slot (m r c : ℕ) (rev : Bool) : Move :=
  let lastX : ℤ := if rev then 0 else (m:ℤ)-1
  if c < m then ⟨if rev then (m:ℤ)-1-c else c,r,back rev,forward rev⟩
  else if c=m then ⟨lastX,r,forward rev,.top⟩
  else ⟨lastX,(r:ℤ)+1,.bottom,forward rev⟩

private theorem within_row {m r c : ℕ} (hm : 0 < m) (h : c+1 < m+2) (rev : Bool) :
    Joined (slot m r c rev) (slot m r (c+1) rev) := by
  intro p
  cases rev <;> cases p <;> simp [slot,vertex,forward,back] <;>
    split_ifs <;> simp_all [vertex] <;> omega

private theorem next_row {m r : ℕ} (hm : 0 < m) (rev : Bool) :
    Joined (slot m r (m+1) rev) (slot m (r+1) 0 (!rev)) := by
  intro p
  cases rev <;> cases p <;> simp [slot,vertex,forward,back,hm]

def moveAt (m t : ℕ) : Move :=
  slot m (t/(m+2)) (t%(m+2)) (decide ((t/(m+2))%2=1))

private theorem split_index {w : ℕ} (hw : 0<w) (q j : ℕ) (hj : j<w) :
    (j+w*q)/w=q ∧ (j+w*q)%w=j := by
  simp [Nat.add_mul_div_left,hw,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]

theorem consecutive (m : ℕ) (hm : 0 < m) (t : ℕ) : Joined (moveAt m t) (moveAt m (t+1)) := by
  let w := m+2
  let q := t/w
  let j := t%w
  have pos : 0<w := by dsimp [w];omega
  have small : j<w := Nat.mod_lt t pos
  have base : j+w*q=t := Nat.mod_add_div t w
  change Joined (slot m q j (decide (q%2=1))) (slot m ((t+1)/w) ((t+1)%w) (decide (((t+1)/w)%2=1)))
  by_cases h : j+1<w
  · have eq : t+1=(j+1)+w*q := by omega
    obtain ⟨d,v⟩ := split_index pos q (j+1) h
    rw [eq,d,v]
    exact within_row hm h _
  · have edge : j+1=w := by omega
    have eq : t+1=0+w*(q+1) := by rw [Nat.mul_succ];omega
    obtain ⟨d,v⟩ := split_index pos (q+1) 0 pos
    have je : j=m+1 := by dsimp [w] at edge;omega
    have toggle : decide ((q+1)%2=1)= !(decide (q%2=1)) := by
      by_cases hq : q%2=1
      · simp [hq,show (q+1)%2≠1 by omega]
      · simp [hq,show (q+1)%2=1 by omega]
    rw [eq,d,v,je,toggle]
    exact next_row hm _

/-- Every grid square is visited by a flat tile before the final two optional turns. -/
theorem covers (m : ℕ) (hm : 0 < m) (u v : Fin m) :
    ∃ t < m*(m+2)-2, (moveAt m t).x=u.val ∧ (moveAt m t).y=v.val ∧
      ((moveAt m t).enter=.left ∧ (moveAt m t).leave=.right ∨
       (moveAt m t).enter=.right ∧ (moveAt m t).leave=.left) := by
  let rev := decide (v.val%2=1)
  let c := if rev then m-1-u.val else u.val
  have cm : c < m := by dsimp [c];split <;> omega
  let t := c+(m+2)*v.val
  have length : t < m*(m+2)-2 := by
    have step : v.val+1 ≤ m := v.isLt
    have b := Nat.mul_le_mul_left (m+2) step
    rw [Nat.mul_succ,mul_comm (m+2) m] at b
    dsimp [t];omega
  obtain ⟨d,vv⟩ := split_index (by omega : 0 < m+2) v.val c (by omega)
  refine ⟨t,length,?_⟩
  simp only [moveAt,t,d,vv,slot,if_pos cm]
  change (if rev then (m:ℤ)-1-c else c)=u.val ∧ _ ∧ _
  cases h : rev <;> simp [c,h,forward,back,rev] at * <;> omega

/-- All steps of the truncated scan take place in genuine grid squares. -/
theorem valid (m : ℕ) (hm : 0 < m) (t : ℕ) (ht : t < m*(m+2)-2) :
    let a := moveAt m t
    0 ≤ a.x ∧ a.x < m ∧ 0 ≤ a.y ∧ a.y < m ∧ a.enter≠a.leave := by
  let w := m+2
  let q := t/w
  let j := t%w
  have wpos : 0<w := by dsimp [w];omega
  have qm : q < m := (Nat.div_lt_iff_lt_mul wpos).mpr (by dsimp [w];omega)
  have split := Nat.mod_add_div t w
  change j+w*q=t at split
  have nextBound (hj : m ≤ j) : q+1 < m := by
    by_contra! hh
    have succ : q+1=m := by omega
    have eq : w*q+w=m*(m+2) := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,succ,mul_comm]
    dsimp [w] at *
    omega
  let rev := decide (q%2=1)
  have q0 : (0:ℤ) ≤ q := Int.natCast_nonneg q
  change 0 ≤ (slot m q j rev).x ∧ (slot m q j rev).x < m ∧ 0≤(slot m q j rev).y ∧
    (slot m q j rev).y < m ∧ (slot m q j rev).enter≠(slot m q j rev).leave
  cases rr : rev <;> by_cases h : j < m <;> by_cases e : j=m <;>
    simp [slot,h,e,back,forward] <;> omega

theorem first_move (m : ℕ) (hm : 0 < m) : moveAt m 0=⟨0,0,.left,.right⟩ := by
  simp [moveAt,slot,hm,back,forward]

/-- For even m the final seam is on the entry rim, at its far end. -/
theorem last_move (k : ℕ) (hk : 0 < k) :
    let m := 2*k
    moveAt m (m*(m+2)-3)=⟨0,(m:ℤ)-1,.right,.left⟩ := by
  let m := 2*k
  have hm : 0 < m := by dsimp [m];omega
  have pos : 0 < m+2 := by omega
  have edge : m-1+1=m := by omega
  have eq : m*(m+2)-3=(m-1)+(m+2)*(m-1) := by
    have h : (m+2)*(m-1)+(m+2)=m*(m+2) := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,edge,mul_comm]
    omega
  have rev : (m-1)%2=1 := by dsimp [m];omega
  obtain ⟨div,mod⟩ := split_index pos (m-1) (m-1) (by omega)
  change moveAt m _=_
  rw [eq]
  simp [moveAt,div,mod,slot,rev,show m-1 < m by omega,forward,back,Nat.cast_sub (by omega : 1 ≤ m)] <;> simp [m]

end CubeFaceScan






/-! Exact orientations of the canonical integer face scans on the six cube
faces. The checks are uniform in the side length. -/
namespace CubeFacePlacement

abbrev V := Fin 3 → ℤ
def world (f : Fin 6) (m x y : ℤ) : V := (![![0,y,x],![y,m-x,0],![m-x,m,y],![m,m-y,m-x],![m-y,x,m],![y,0,m-x]] : Fin 6 → V) f
def base (f : Fin 6) (m x y : ℤ) : ℤ × ℤ := (![(y,x),(y,m-1-x),(m-1-x,y),(m-1-y,m-1-x),(m-1-y,x),(y,m-1-x)] : Fin 6 → ℤ × ℤ) f
def normal (f : Fin 6) : Fin 3 := ![0,2,1,0,2,1] f
def high (f : Fin 6) : Bool := ![false,false,true,true,true,false] f
def side (f : Fin 6) (s : Fin 4) : Fin 4 := (![![2,3,0,1],![3,2,0,1],![1,0,2,3],![3,2,1,0],![2,3,1,0],![3,2,0,1]] : Fin 6 → Fin 4 → Fin 4) f s
def rev (f : Fin 6) (s : Fin 4) : Bool := (![![false,false,false,false],![false,false,true,true],![false,false,true,true],![true,true,true,true],![true,true,false,false],![false,false,true,true]] : Fin 6 → Fin 4 → Bool) f s
def bit (b : Bool) : ℤ := if b then 1 else 0
def endPoint (s : Fin 4) (x y : ℤ) (b : Bool) : ℤ × ℤ :=
  ![(x,y+bit b),(x+1,y+bit b),(x+bit b,y),(x+bit b,y+1)] s
theorem insert_formula (a : Fin 3) (s u v : ℤ) : a.insertNth s ![u,v] = (![![s,u,v],![u,s,v],![u,v,s]] : Fin 3 → Fin 3 → ℤ) a := by
  fin_cases a <;> funext j <;> fin_cases j <;> rfl

def actual (f : Fin 6) (m x y : ℤ) (s : Fin 4) (b : Bool) : V :=
  let q := base f m x y
  let ends := endPoint (side f s) q.1 q.2 b
  (normal f).insertNth (if high f then m else 0) ![ends.1,ends.2]

/- Mapping a canonical edge to a cube face changes its endpoint labels by
    the recorded reversal bit. -/
set_option maxHeartbeats 3000000 in
theorem transport (f : Fin 6) (m x y : ℤ) (s : Fin 4) (b : Bool) :
    actual f m x y s (b ^^ rev f s)=
      world f m (endPoint s x y b).1 (endPoint s x y b).2 := by
  funext j
  fin_cases f <;> fin_cases s <;> cases b <;> fin_cases j <;>
    simp [actual,world,base,normal,high,side,rev,endPoint,bit,insert_formula] <;>
    (first | rfl | omega)

/-- The neighboring face receives the terminal seam of an even scan. At
    transitions 0 through 3 it is the bottom edge of the first grid cell;
    the fifth transition already reaches the new scan's left edge. -/
theorem transition (i : Fin 5) (m : ℤ) (b : Bool) :
    world i.castSucc m 0 (m-1+bit b)=
      if i.val<4 then world i.succ m (bit (!b)) 0 else world i.succ m 0 (bit (!b)) := by
  funext j
  fin_cases i <;> cases b <;> fin_cases j <;> simp [world,bit] <;> ring

theorem face_labels : ∀ a : Fin 3, ∀ b : Bool, ∃ f : Fin 6, normal f=a ∧ high f=b := by decide

theorem cell_bounds (f : Fin 6) (m x y : ℤ) (hx : 0≤x ∧ x < m) (hy : 0≤y ∧ y < m) :
    let q := base f m x y
    (0≤q.1 ∧ q.1 < m) ∧ (0≤q.2 ∧ q.2 < m) := by
  fin_cases f <;> simp [base] <;> omega

theorem cell_surjective (f : Fin 6) (m u v : ℤ) (hu : 0≤u ∧ u < m) (hv : 0≤v ∧ v < m) :
    ∃ x y : ℤ, (0≤x ∧ x < m) ∧ (0≤y ∧ y < m) ∧ base f m x y=(u,v) := by
  fin_cases f
  · refine ⟨v,u,by omega,by omega,?_⟩
    simp [base] <;> omega
  · refine ⟨m-1-v,u,by omega,by omega,?_⟩
    simp [base] <;> omega
  · refine ⟨m-1-u,v,by omega,by omega,?_⟩
    simp [base] <;> omega
  · refine ⟨m-1-v,m-1-u,by omega,by omega,?_⟩
    simp [base] <;> omega
  · refine ⟨v,m-1-u,by omega,by omega,?_⟩
    simp [base] <;> omega
  · refine ⟨m-1-v,u,by omega,by omega,?_⟩
    simp [base] <;> omega

end CubeFacePlacement



namespace CubeWalkAssembly
open CubeFaceScan
namespace P
export CubeFacePlacement (world base normal high side rev bit endPoint actual)
end P

def label : Side → Fin 4
  | .left => 0 | .right => 1 | .bottom => 2 | .top => 3

private theorem same_edge (s : Side) (x y : ℤ) (b : Bool) :
    P.endPoint (label s) x y b=vertex s x y b := by cases s <;> rfl

private def firstSide (f : Fin 6) : Side := if f.val=0 ∨ f.val=5 then .left else .bottom

def item (m : ℕ) (f : Fin 6) (d : ℕ) : Move :=
  if d=0 then ⟨0,0,firstSide f,.right⟩
  else if d=1 then ⟨0,0,.right,.left⟩
  else moveAt m (d-2)

private theorem neighbor (m : ℕ) (hm : 0 < m) (f : Fin 6) (d : ℕ) :
    Joined (item m f d) (item m f (d+1)) := by
  cases d with
  | zero => intro b;simp [item,vertex]
  | succ d =>
    cases d with
    | zero => intro b;simp [item,first_move m hm,vertex]
    | succ d => simpa [item] using consecutive m hm d

private theorem item_bounds (m : ℕ) (hm : 0 < m) (f : Fin 6) (d : ℕ) (hd : d < m*(m+2)) :
    let z := item m f d
    0 ≤ z.x ∧ z.x < m ∧ 0 ≤ z.y ∧ z.y < m ∧ z.enter≠z.leave := by
  cases d with
  | zero => simp [item,firstSide];split_ifs <;> simp_all
  | succ d =>
    cases d with
    | zero => simp [item,hm]
    | succ d => simpa [item] using valid m hm d (by omega)

private theorem transport_join (m : ℤ) (f : Fin 6) (v w : Move) (h : Joined v w) :
    ∃ r : Bool, ∀ b : Bool, P.actual f m v.x v.y (label v.leave) b=
      P.actual f m w.x w.y (label w.enter) (b ^^ r) := by
  let p := P.rev f (label v.leave)
  let q := P.rev f (label w.enter)
  refine ⟨p ^^ q,?_⟩
  intro b
  have a := CubeFacePlacement.transport f m v.x v.y (label v.leave) (b ^^ p)
  have c := CubeFacePlacement.transport f m w.x w.y (label w.enter) (b ^^ p)
  change P.actual f m v.x v.y (label v.leave) ((b ^^ p) ^^ p)=_ at a
  change P.actual f m w.x w.y (label w.enter) ((b ^^ p) ^^ q)=_ at c
  have xor0 : ((b ^^ p) ^^ p)=b := by cases p <;> cases b <;> rfl
  rw [xor0,same_edge] at a
  rw [same_edge] at c
  rw [h (b ^^ p)] at a
  rw [← Bool.xor_assoc]
  exact a.trans c.symm

private theorem crossing (i : Fin 5) (m : ℤ) :
    ∃ r : Bool, ∀ b : Bool, P.actual i.castSucc m 0 (m-1) 0 b =
       P.actual i.succ m 0 0 (label (firstSide i.succ)) (b ^^ r) := by
  fin_cases i <;> first
  | (refine ⟨true,?_⟩;intro b;cases b <;> funext j <;> fin_cases j <;>
      simp [P.actual,P.base,P.normal,P.high,P.side,P.endPoint,P.bit,firstSide,label,CubeFacePlacement.insert_formula] <;> omega)
  | (refine ⟨false,?_⟩;intro b;cases b <;> funext j <;> fin_cases j <;>
      simp [P.actual,P.base,P.normal,P.high,P.side,P.endPoint,P.bit,firstSide,label,CubeFacePlacement.insert_formula] <;> omega)

private theorem dir_ok (f : Fin 6) :
    Function.Injective (P.side f) ∧ ∀ x : Fin 4, P.side f (![1,0,3,2] x)=![1,0,3,2] (P.side f x) := by
  fin_cases f <;> decide

private theorem label_inj : Function.Injective label := by
  intro a b h;cases a <;> cases b <;> simp_all [label]

theorem walk_for_every_even_mesh : OMA.R_mo_494950_R1_H2_R1.H1 := by
  intro k hk
  let m := 2*k
  let L := m*(m+2)
  have hm : 0 < m := by dsimp [m];omega
  have long : 3 ≤ L := by
    dsimp [L]
    nlinarith
  have pos : 0 < L := by omega
  let N := 6*L
  let f (t : Fin N) : Fin 6 := ⟨t.val/L,(Nat.div_lt_iff_lt_mul pos).mpr t.isLt⟩
  let off (t : Fin N) := t.val%L
  let z (t : Fin N) := item m (f t) (off t)
  have zbd (t : Fin N) := item_bounds m hm (f t) (off t) (Nat.mod_lt t.val pos)
  let uv (t : Fin N) := P.base (f t) m (z t).x (z t).y
  have bd (t : Fin N) := CubeFacePlacement.cell_bounds (f t) m (z t).x (z t).y
    ⟨(zbd t).1,(zbd t).2.1⟩ ⟨(zbd t).2.2.1,(zbd t).2.2.2.1⟩
  let cell (t : Fin N) : Fin 3 × Bool × Fin m × Fin m :=
    (P.normal (f t),P.high (f t),⟨(uv t).1.toNat,by have h : 0 ≤ (uv t).1 ∧ (uv t).1 < m := (bd t).1;omega⟩,
     ⟨(uv t).2.toNat,by have h : 0 ≤ (uv t).2 ∧ (uv t).2 < m := (bd t).2;omega⟩)
  let ent (t : Fin N) := P.side (f t) (label (z t).enter)
  let out (t : Fin N) := P.side (f t) (label (z t).leave)
  have ix (t : Fin N) : ((cell t).2.2.1.val:ℤ)=(uv t).1 := Int.toNat_of_nonneg (bd t).1.1
  have iy (t : Fin N) : ((cell t).2.2.2.val:ℤ)=(uv t).2 := Int.toNat_of_nonneg (bd t).2.1
  refine ⟨N,by dsimp [N];omega,by dsimp [N,L,m];nlinarith,cell,ent,out,?_,?_,?_⟩
  · intro t h
    exact (zbd t).2.2.2.2 (label_inj ((dir_ok _).1 h))
  · intro i j adj
    let d := off i
    have small : d<L := Nat.mod_lt _ pos
    have identity := Nat.mod_add_div i.val L
    change d+L*(f i).val=i.val at identity
    have actual_match : ∃ r : Bool, ∀ b : Bool,
        P.actual (f i) m (z i).x (z i).y (label (z i).leave) b=
        P.actual (f j) m (z j).x (z j).y (label (z j).enter) (b ^^ r) := by
      by_cases h : d+1<L
      · have eq : j.val=(d+1)+L*(f i).val := by omega
        have nextF : f j=f i := by apply Fin.ext;change j.val/L=_;rw [eq];simp [Nat.add_mul_div_left,pos,Nat.div_eq_of_lt h]
        have nextD : off j=d+1 := by dsimp [off];rw [eq];simp [Nat.mod_eq_of_lt h]
        dsimp only [z]
        rw [nextF,nextD]
        exact transport_join _ _ _ _ (neighbor m hm _ d)
      · have endD : d=L-1 := by omega
        have eq : j.val=L*((f i).val+1) := by rw [Nat.mul_succ];omega
        have nd : off j=0 := by dsimp [off];simp [eq]
        have nf : (f j).val=(f i).val+1 := by change j.val/L=_;rw [eq];simp [pos]
        let s : Fin 5 := ⟨(f i).val,by have := (f j).isLt;omega⟩
        have fi : f i=s.castSucc := Fin.ext rfl
        have fj : f j=s.succ := Fin.ext nf
        have last : z i=⟨0,(m:ℤ)-1,.right,.left⟩ := by
          change item m (f i) d=_
          rw [endD]
          simp only [item,if_neg (by omega : ¬ L-1=0),if_neg (by omega : ¬ L-1=1)]
          convert! last_move k hk using 1
        have firstJ : z j=⟨0,0,firstSide (f j),.right⟩ := by simp [z,nd,item]
        rw [last,firstJ,fi,fj]
        exact crossing s m
    obtain ⟨r,hr⟩ := actual_match
    refine ⟨r,?_⟩
    intro b
    have convertEdge (w : Fin N) (s : Side) (p : Bool) :
        (cell w).1.insertNth (if (cell w).2.1 then (m:ℤ) else 0)
          ![((cell w).2.2.1.val:ℤ)+ (if ((![(false,p),(true,p),(p,false),(p,true)] : Fin 4 → Bool × Bool) (P.side (f w) (label s))).1 then 1 else 0),
            ((cell w).2.2.2.val:ℤ)+ (if ((![(false,p),(true,p),(p,false),(p,true)] : Fin 4 → Bool × Bool) (P.side (f w) (label s))).2 then 1 else 0)] =
        P.actual (f w) m (z w).x (z w).y (label s) p := by
      rw [ix,iy]
      unfold CubeFacePlacement.actual
      generalize P.side (f w) (label s)=q
      fin_cases q <;> cases p <;> simp [P.endPoint,P.bit,cell,uv]
    exact (convertEdge i (z i).leave b).trans ((hr b).trans (convertEdge j (z j).enter _).symm)
  · rintro ⟨a,b,i,j⟩
    obtain ⟨face,fa,fb⟩ := CubeFacePlacement.face_labels a b
    obtain ⟨x,y,hx,hy,xy⟩ := CubeFacePlacement.cell_surjective face m i.val j.val
      ⟨by positivity,by exact_mod_cast i.isLt⟩ ⟨by positivity,by exact_mod_cast j.isLt⟩
    let u : Fin m := ⟨x.toNat,by omega⟩
    let v : Fin m := ⟨y.toNat,by omega⟩
    obtain ⟨s,limit,X,Y,flat⟩ := covers m hm u v
    have dlim : s+2<L := by dsimp [L];omega
    let ti := (s+2)+L*face.val
    have tlim : ti<N := by
      have bound := Nat.mul_le_mul_left L (show face.val+1≤6 from face.isLt)
      rw [Nat.mul_succ,mul_comm L 6] at bound
      dsimp [ti,N];omega
    let t : Fin N := ⟨ti,tlim⟩
    have ft : f t=face := by apply Fin.ext;change ((s+2)+L*face.val)/L=_;simp [Nat.add_mul_div_left,pos,Nat.div_eq_of_lt dlim]
    have ot : off t=s+2 := by change ((s+2)+L*face.val)%L=_;simp [Nat.mod_eq_of_lt dlim]
    have zt : z t=moveAt m s := by simp [z,ot,item]
    have X' : (z t).x=x := by rw [zt,X];exact Int.toNat_of_nonneg hx.1
    have Y' : (z t).y=y := by rw [zt,Y];exact Int.toNat_of_nonneg hy.1
    have eqUV : uv t=((i.val:ℤ),(j.val:ℤ)) := by dsimp [uv];rw [ft,X',Y',xy]
    have iEq : (cell t).2.2.1=i := by apply Fin.ext;change (uv t).1.toNat=_;rw [eqUV];simp
    have jEq : (cell t).2.2.2=j := by apply Fin.ext;change (uv t).2.toNat=_;rw [eqUV];simp
    refine ⟨t,?_,?_⟩
    · change (P.normal (f t),P.high (f t),(cell t).2.2.1,(cell t).2.2.2)=_
      rw [ft,fa,fb,iEq,jEq]
    · obtain ⟨inj,opp⟩ := dir_ok (f t)
      change P.side (f t) (label (z t).leave)=![1,0,3,2] (P.side (f t) (label (z t).enter))
      rw [← opp,zt]
      rcases flat with ⟨en,ex⟩|⟨en,ex⟩ <;> rw [en,ex] <;> rfl

end CubeWalkAssembly

theorem OMA.solution : OMA.R_mo_494950_R1_H2_R1.H1 := CubeWalkAssembly.walk_for_every_even_mesh



