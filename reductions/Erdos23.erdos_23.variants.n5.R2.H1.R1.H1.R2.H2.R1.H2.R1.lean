import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Exceptional anchors on a dominating pentagon

Separate the distance-two support case from the residual family with at least
three occupied anchors for every dominating pentagon. Once the regular vertices
have their canonical pentagon colors, each exceptional vertex has two choices.
Diagonal exceptional edges force individual signs. Consecutive exceptional
edges give directed implications. The extension to an induced vertex subset is
possible exactly when no directed path leads from a forced positive sign to a
forced negative sign. The five cyclic cuts also give a quantitative bound on
the number of unsatisfied constraints, including multiplicity from distinct
neighbors.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H2_R1
open Finset SimpleGraph

open scoped Classical in
/-- Every nonempty independent pentagon-neighbor set is a singleton or the two
neighbors of a unique regular color. The singleton is labeled by its sole root. -/
theorem anchor_labels {V : Type*} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : Fin 5 → V) (cyc : ∀ i, G.Adj (v i) (v (i+1)))
    (dom : ∀ x, ∃ i, G.Adj x (v i)) :
    ∃ a : V → Fin 5, ∀ x j, G.Adj x (v j) ↔
      if ∃! i, G.Adj x (v i) then j=a x else j=a x+1 ∨ a x=j+1 := by
  classical
  let N (x : V) := univ.filter fun j => G.Adj x (v j)
  have tab : ∀ S : Finset (Fin 5), S.Nonempty → (∀ i∈S, i+1∉S) →
    ∃ a, ∀ j, j∈S ↔ if S.card=1 then j=a else j=a+1 ∨ a=j+1 := by decide +kernel
  have mem (x : V) (j : Fin 5) : j∈N x ↔ G.Adj x (v j) := by simp [N]
  have pick (x : V) : ∃ a : Fin 5, ∀ j, G.Adj x (v j) ↔
      if ∃! i, G.Adj x (v i) then j=a else j=a+1 ∨ a=j+1 := by
    obtain ⟨j,hj⟩ := dom x
    obtain ⟨a,ha⟩ := tab (N x) ⟨j,(mem x j).2 hj⟩ (fun i hi hk =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem x i).1 hi,(mem x (i+1)).1 hk,cyc i⟩))
    exact ⟨a,fun j => by simpa only [Finset.card_eq_one_iff_existsUnique,mem] using ha j⟩
  choose a ha using pick
  exact ⟨a,ha⟩

/-- Only three kinds of constraints occur: a forced sign at either endpoint,
or a positive sign propagated one step backwards around the pentagon. -/
private theorem phase_table :
    let atRoot (e : Bool) (a j : Fin 5) : Prop := if e then j=a else j=a+1 ∨ a=j+1
    let paint (e : Bool) (a : Fin 5) (s : Bool) := if e then a+(if s then 1 else -1) else a
    let force (e f : Bool) (a b : Fin 5) (s : Bool) : Prop :=
      e=true ∧ b=a+(if f=s then -2 else 2)
    let arrow (e f : Bool) (a b : Fin 5) : Prop := e=true ∧ f=true ∧ a=b+1
    ∀ (e f s t : Bool) (a b : Fin 5),
      (∀ j, ¬(atRoot e a j ∧ atRoot f b j)) →
      ((paint f b t=paint e a s+1 ∨ paint e a s=paint f b t+1) ↔
      (force e f a b true → s=true) ∧ (force e f a b false → s=false) ∧
      (force f e b a true → t=true) ∧ (force f e b a false → t=false) ∧
      (arrow e f a b → s=true → t=true) ∧ (arrow f e b a → t=true → s=true)) := by
  intro atRoot paint force arrow e f s t
  cases e <;> cases f <;> cases s <;> cases t <;> simp [atRoot,paint,force,arrow] <;> decide +kernel

/-- The implication closure of the forced positive vertices is the least
assignment of positive signs satisfying the arrows. -/
private theorem sign_assignment {V : Type*} (P M : V → Prop) (A : V → V → Prop) :
    (∃ f : V → Bool, (∀ x, P x → f x=true) ∧ (∀ x, M x → f x=false) ∧
      ∀ x y, A x y → f x=true → f y=true) ↔
      ¬ ∃ x y, P x ∧ Relation.ReflTransGen A x y ∧ M y := by
  classical
  constructor
  · rintro ⟨f,hp,hm,ha⟩ ⟨x,y,hx,path,hy⟩
    have positive : f y=true := by
      clear hy
      induction path with
      | refl => exact hp x hx
      | tail _ last ih => exact ha _ _ last ih
    simp_all
  · intro safe
    let plus (y : V) : Prop := ∃ x, P x ∧ Relation.ReflTransGen A x y
    refine ⟨fun y => decide (plus y),?_,?_,?_⟩
    · intro x hx
      exact decide_eq_true ⟨x,hx,.refl⟩
    · intro y hy
      apply decide_eq_false
      rintro ⟨x,hx,hxy⟩
      exact safe ⟨x,y,hx,hxy,hy⟩
    · intro x y xy hx
      obtain ⟨z,hz,hzx⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨z,hz,hzx.tail xy⟩

/-- A vertex is forced positive by a regular neighbor two roots forward, or
by an exceptional neighbor two roots back. Negative forces reverse these directions.
A diagonal exceptional edge forces both of its endpoints. -/
theorem extension_criterion {V : Type*} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (v : Fin 5 → V) (a : V → Fin 5) (e : V → Bool)
    (label : ∀ x j, G.Adj x (v j) ↔ if e x then j=a x else j=a x+1 ∨ a x=j+1)
    (keep : V → Prop) :
    let paint (x : V) (s : Bool) := if e x then a x+(if s then 1 else -1) else a x
    let force (x y : V) (s : Bool) : Prop := e x=true ∧ a y=a x+(if e y=s then -2 else 2)
    let pin (s : Bool) (x : V) := keep x ∧ ∃ y, keep y ∧ G.Adj x y ∧ force x y s
    let step (x y : V) := keep x ∧ keep y ∧ G.Adj x y ∧ e x=true ∧ e y=true ∧ a x=a y+1
    (∃ s : V → Bool, ∀ x y, keep x → keep y → G.Adj x y →
      paint y (s y)=paint x (s x)+1 ∨ paint x (s x)=paint y (s y)+1) ↔
      ¬∃ x y, pin true x ∧ Relation.ReflTransGen step x y ∧ pin false y := by
  classical
  intro paint force pin step
  have sep (x y : V) (xy : G.Adj x y) (i : Fin 5) :
      ¬((if e x then i=a x else i=a x+1 ∨ a x=i+1) ∧
        (if e y then i=a y else i=a y+1 ∨ a y=i+1)) :=
    fun h => tri _ (is3Clique_triple_iff.mpr ⟨xy,(label x i).2 h.1,(label y i).2 h.2⟩)
  have rule (x y : V) (s t : Bool) (xy : G.Adj x y) :=
    phase_table (e x) (e y) s t (a x) (a y) (sep x y xy)
  rw [← sign_assignment (pin true) (pin false) step]
  constructor
  · rintro ⟨s,valid⟩
    refine ⟨s,?_,?_,?_⟩
    · rintro x ⟨hx,y,hy,xy,fr⟩
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).1 fr
    · rintro x ⟨hx,y,hy,xy,fr⟩
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).2.1 fr
    · rintro x y ⟨hx,hy,xy,ex,ey,ar⟩ hs
      exact ((rule x y _ _ xy).mp (valid _ _ hx hy xy)).2.2.2.2.1 ⟨ex,ey,ar⟩ hs
  · rintro ⟨s,pos,neg,ar⟩
    refine ⟨s,fun x y hx hy xy => (rule x y _ _ xy).mpr ?_⟩
    exact ⟨fun h => pos _ ⟨hx,y,hy,xy,h⟩, fun h => neg _ ⟨hx,y,hy,xy,h⟩,
      fun h => pos _ ⟨hy,x,hx,xy.symm,h⟩, fun h => neg _ ⟨hy,x,hx,xy.symm,h⟩,
      fun h => ar _ _ ⟨hx,hy,xy,h⟩, fun h => ar _ _ ⟨hy,hx,xy.symm,h⟩⟩

private theorem cost_table :
    let atRoot (e : Bool) (a j : Fin 5) : Prop := if e then j=a else j=a+1 ∨ a=j+1
    let paint (e : Bool) (a : Fin 5) (s : Bool) := if e then a+(if s then 1 else -1) else a
    let side (k z : Fin 5) := decide (z-k=1 ∨ z-k=3)
    let fee (e f : Bool) (a b : Fin 5) (s t : Bool) : ℕ :=
      (if e=true ∧ b=a+(if f=(!s) then -2 else 2) then 1 else 0) +
      (if e=true ∧ f=true ∧ a=b+1 ∧ s=true ∧ t=false then 1 else 0)
    ∀ (e f s t : Bool) (a b : Fin 5),
      (∀ j, ¬(atRoot e a j ∧ atRoot f b j)) →
      (∑ k, if side k (paint e a s) = side k (paint f b t) then (1:ℕ) else 0) =
        1+2*(fee e f a b s t+fee f e b a t s) := by
  intro atRoot paint side fee e f s t
  cases e <;> cases f <;> cases s <;> cases t <;> dsimp [atRoot,paint,side,fee] <;> decide +kernel

open scoped Classical in
theorem cut_capacity (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (a : Fin 25 → Fin 5) (e : Fin 25 → Bool)
    (label : ∀ x j, G.Adj x (v j) ↔ if e x then j=a x else j=a x+1 ∨ a x=j+1)
    (bad : ∀ f : Fin 25 → Bool, 50 < ∑ x,∑ y,if G.Adj x y ∧ f x=f y then (1:ℕ) else 0)
    (s : Fin 25 → Bool) :
    let fee (x y : Fin 25) := if G.Adj x y then
      (if e x=true ∧ a y=a x+(if e y=(!s x) then -2 else 2) then (1:ℕ) else 0) +
      (if e x=true ∧ e y=true ∧ a x=a y+1 ∧ s x=true ∧ s y=false then 1 else 0) else 0
    260 ≤ (∑ x,∑ y, if G.Adj x y then 1 else 0) + 4*(∑ x,∑ y,fee x y) := by
  classical
  intro fee
  let w (x y : Fin 25) : ℕ := if G.Adj x y then 1 else 0
  let g (x : Fin 25) := if e x then a x+(if s x then 1 else -1) else a x
  let side (k : Fin 5) (x : Fin 25) := decide (g x-k=1 ∨ g x-k=3)
  let mono (k : Fin 5) (x y : Fin 25) : ℕ := if G.Adj x y ∧ side k x=side k y then 1 else 0
  have point (x y : Fin 25) : (∑ k,mono k x y)=w x y+2*(fee x y+fee y x) := by
    by_cases xy : G.Adj x y
    · have sep (i : Fin 5) :
        ¬((if e x then i=a x else i=a x+1 ∨ a x=i+1) ∧
          (if e y then i=a y else i=a y+1 ∨ a y=i+1)) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨xy,(label x i).2 h.1,(label y i).2 h.2⟩)
      simpa only [mono,w,fee,side,g,xy,xy.symm,true_and,if_true] using
        cost_table (e x) (e y) (s x) (s y) (a x) (a y) sep
    · have yx : ¬G.Adj y x := fun h => xy h.symm
      simp [mono,w,fee,xy,yx]
  have each (k : Fin 5) : 52 ≤ ∑ x,∑ y,mono k x y := by
    have h := bad (side k)
    have even := OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2.even_cost G (side k)
    change 50 < ∑ x,∑ y,mono k x y at h
    change 2 ∣ ∑ x,∑ y,mono k x y at even
    omega
  have h : 260 ≤ ∑ k,∑ x,∑ y,mono k x y := by
    simpa using (sum_le_sum (s:=univ) fun k _ => each k)
  have sw : (∑ k,∑ x,∑ y,mono k x y) = ∑ x,∑ y,∑ k,mono k x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [sw] at h
  simp_rw [point,mul_add,sum_add_distrib,←Finset.mul_sum] at h
  have rev : (∑ x,∑ y,fee y x) = ∑ x,∑ y,fee x y := sum_comm
  rw [rev] at h
  change 260 ≤ (∑ x,∑ y,w x y)+4*(∑ x,∑ y,fee x y)
  omega

open scoped Classical

theorem two_or_three {V : Type*} (G : SimpleGraph V) (v : Fin 5 → V)
    (cyc : ∀ i, G.Adj (v i) (v (i+1))) (dom : ∀ x, ∃ i, G.Adj x (v i)) :
    let S : Finset (Fin 5) := univ.filter fun i =>
      ∃ x : V, (∃! j, G.Adj x (v j)) ∧ G.Adj x (v i)
    3 ≤ S.card ∨ ∃ (w : Fin 5 → V) (k : Fin 5), (k=1 ∨ k=2) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧ (∀ x, ∃ i, G.Adj x (w i)) ∧
      ∀ x, (∃! j, G.Adj x (w j)) → G.Adj x (w 0) ∨ G.Adj x (w k) := by
  classical
  intro S
  by_cases many : 3 ≤ S.card
  · exact Or.inl many
  have cover : ∀ T : Finset (Fin 5), T.card ≤ 2 → ∃ b k : Fin 5,
      (k=1 ∨ k=2) ∧ ∀ j∈T, j=b ∨ j=b+k := by decide +kernel
  obtain ⟨b,k,hk,supp⟩ := cover S (by omega)
  let w (j : Fin 5) := v (b+j)
  refine Or.inr ⟨w,k,hk,?_,?_,?_⟩
  · intro i
    simpa only [w,← add_assoc] using cyc (b+i)
  · intro x
    obtain ⟨j,hj⟩ := dom x
    exact ⟨j-b,by simpa only [w,add_sub_cancel] using hj⟩
  · rintro x ⟨j,hj,uniq⟩
    have shift (i : Fin 5) : b + (i-b) = i := by abel
    have ux : ∃! i, G.Adj x (v i) := by
      refine ⟨b+j,hj,fun i hi => ?_⟩
      have h : i-b=j := uniq _ (by simpa [w,shift] using hi)
      rw [←h,shift]
    have mem : b+j ∈ S := mem_filter.mpr ⟨mem_univ _,x,ux,hj⟩
    rcases supp _ mem with z|z
    · left
      simpa only [w,add_zero, z] using (show G.Adj x (v (b+j)) from hj)
    · right
      simpa only [w,z] using (show G.Adj x (v (b+j)) from hj)

open scoped Classical

/-- A dominating pentagon whose exceptional vertices attach to two roots at
distance two. The number of exceptions is unrestricted. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i : Fin 5, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 2)) →
    ∃ f : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ)

/-- Every dominating pentagon has at least three exceptional anchors. Its
canonical phase assignment has a forced conflict after every adjacent-pair
deletion, and every sign assignment obeys the five-cut capacity inequality. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    (∀ u : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (u i) (u (i+1))) → (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (u i)) →
      3 ≤ (univ.filter fun j : Fin 5 => ∃ x : Fin 25, (∃! i : Fin 5, G.Adj x (u i)) ∧ G.Adj x (u j)).card) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (v i)) →
    let exc (x : Fin 25) := decide (∃! i : Fin 5, G.Adj x (v i))
    (∃ p q : Fin 25, exc p=true ∧ exc q=true ∧ G.Adj p q) →
    ∀ a : Fin 25 → Fin 5,
    (∀ x j, G.Adj x (v j) ↔ if exc x then j=a x else j=a x+1 ∨ a x=j+1) →
    (∀ p q : Fin 25, G.Adj p q →
      let keep (x : Fin 25) := x≠p ∧ x≠q
      let pin (sign : Bool) (x : Fin 25) := keep x ∧ ∃ y,
        keep y ∧ G.Adj x y ∧ exc x=true ∧ a y=a x+(if exc y=sign then -2 else 2)
      let step (x y : Fin 25) := keep x ∧ keep y ∧ G.Adj x y ∧
        exc x=true ∧ exc y=true ∧ a x=a y+1
      ∃ x y, pin true x ∧ Relation.ReflTransGen step x y ∧ pin false y) →
    (∀ sign : Fin 25 → Bool,
      let fee (x y : Fin 25) := if G.Adj x y then
        (if exc x=true ∧ a y=a x+(if exc y=(!sign x) then -2 else 2) then (1:ℕ) else 0) +
        (if exc x=true ∧ exc y=true ∧ a x=a y+1 ∧ sign x=true ∧ sign y=false then 1 else 0)
        else 0
      260 ≤ S+4*(∑ x,∑ y,fee x y)) →
    ∃ f : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro nonconsecutive distributed G tri w d S low high rooted bip deleted noPair v cyc dom X edge
  by_cases has : ∃ u : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (u i) (u (i+1))) ∧ (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (u i)) ∧ (∀ x : Fin 25, (∃! i : Fin 5, G.Adj x (u i)) → G.Adj x (u 0) ∨ G.Adj x (u 2))
  · obtain ⟨u,cu,du,anch⟩ := has
    exact nonconsecutive G tri low high rooted bip u cu du anch
  have widespread (u : Fin 5 → Fin 25) (cu : (∀ i : Fin 5, G.Adj (u i) (u (i+1)))) (du : (∀ x : Fin 25, ∃ i : Fin 5, G.Adj x (u i))) :
      3 ≤ (univ.filter fun j : Fin 5 => ∃ x : Fin 25, (∃! i : Fin 5, G.Adj x (u i)) ∧ G.Adj x (u j)).card := by
    rcases two_or_three G u cu du with many|⟨z,k,hk,cz,dz,az⟩
    · convert many using 1
      congr 1
      ext j
      simp
    · rcases hk with rfl|rfl
      · exact (noPair ⟨z,cz,dz,az⟩).elim
      · exact (has ⟨z,cz,dz,az⟩).elim
  let exc (x : Fin 25) := decide (∃! i, G.Adj x (v i))
  obtain ⟨a,ha⟩ := anchor_labels G tri v cyc dom
  have label (x : Fin 25) (j : Fin 5) : G.Adj x (v j) ↔ if exc x then j=a x else j=a x+1 ∨ a x=j+1 := by
    simpa only [exc,decide_eq_true_eq] using ha x j
  by_contra none
  have bad (f : Fin 25 → Bool) : 50 < ∑ x,∑ y,if G.Adj x y ∧ f x=f y then (1:ℕ) else 0 :=
    lt_of_not_ge (fun h => none ⟨f,h⟩)
  apply none
  have exceptionalEdge : ∃ p q, exc p=true ∧ exc q=true ∧ G.Adj p q := by
    obtain ⟨p,hp,q,hq,pq,_⟩ := edge
    refine ⟨p,q,?_,?_,pq⟩
    · exact decide_eq_true ((mem_filter.mp hp).2)
    · exact decide_eq_true ((mem_filter.mp hq).2)
  apply distributed G tri low high rooted bip deleted widespread v cyc dom exceptionalEdge a label
  · intro p q pq keep pin step
    by_contra absent
    obtain ⟨sign,maps⟩ := (extension_criterion G tri v a exc label keep).2 absent
    apply deleted p q pq
    refine ⟨fun x => if exc x then a x+(if sign x then 1 else -1) else a x,?_⟩
    intro x xp xq y yp yq xy
    exact maps x y ⟨xp,xq⟩ ⟨yp,yq⟩ xy
  · exact cut_capacity G tri v a exc label bad

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H2_R1
