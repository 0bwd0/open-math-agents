import OMAStatements.S_mo_234514
import Mathlib
open OMA.S_mo_234514
private noncomputable def coeff (K P D : Pt) : Pt := (K.1/(P.1*D.1),K.2.1/(P.2.1*D.2.1),K.2.2/(P.2.2*D.2.2))
private theorem nz {K P D O E : Pt} (h : side K P D O E) (hb : K.2.1 ≠ 0) (pp : plane P) (hq : P.2.1 = 0) : False := by
  obtain ⟨t,w,v,u,s,ht,hQ,_,hw,hv,_,_,hwt,_,_⟩ := h
  simp [val,along,hq,hb,ht] at hQ hw
  unfold plane at pp
  rcases hQ with hz | hz
  · have e : P.1 = 1 := by linarith
    simp [e] at hw
  · have e : (w-t)*(P.1-1) = 0 := by linear_combination hw-hz
    rcases mul_eq_zero.mp e with e|e
    · exact hwt (sub_eq_zero.mp e)
    · simp [e] at hw
private theorem dn {K P D O E : Pt} (h : side K P D O E) : D.1 ≠ 0 := by
  obtain ⟨t,w,v,u,s,_,_,_,hw,hv,hv0,_⟩ := h
  simp [along] at hw hv
  intro hh
  rw [hh,zero_add] at hv
  have := (mul_eq_zero.mp hv).resolve_left hv0
  simp [this] at hw
private theorem cycleLin (L X : Pt) : lin (rot L) (rot X) = lin L X := by unfold lin rot; ring
private theorem lp' {K P D : Pt} (hp : P.1 ≠ 0) (hq : P.2.1 ≠ 0) (hr : P.2.2 ≠ 0) (hx : D.1 ≠ 0) (hy : D.2.1 ≠ 0) (hz : D.2.2 ≠ 0) (hd : val K D = 0) : lin (coeff K P D) P = 0 := by
 dsimp [coeff,lin]; field_simp; unfold val at hd; linear_combination hd
private theorem localSide {K P D O E : Pt} (h : side K P D O E) (hp : P.1 ≠ 0) (hq : P.2.1 ≠ 0) (hr : P.2.2 ≠ 0) (hx : D.1 ≠ 0) (hy : D.2.1 ≠ 0) (hz : D.2.2 ≠ 0) (hD : val K D = 0) : lin (coeff K P D) O = 0 ∧ lin (coeff K P D) E = 0 := by
  obtain ⟨t,w,v,u,s,ht,hQ,_,hw,hv,_,_,hwt,_,hu,rfl,ho,rfl⟩ := h
  dsimp [along,mix,val] at hQ hw hv ho
  let L := coeff K P D
  have lp : lin L P = 0 := lp' hp hq hr hx hy hz hD
  let X := 1+t*(P.1-1)
  have wx : w*(1-P.1)=1 := by linarith only [hw]
  have hX : X ≠ 0 := by
    intro hh
    change 1+t*(P.1-1)=0 at hh
    have e : (w-t)*(P.1-1)=0 := by linear_combination hw-hh
    rcases mul_eq_zero.mp e with e|e
    · exact hwt (sub_eq_zero.mp e)
    · simp [e] at hw
  have ld : lin L D = K.1/P.1 + K.2.1/P.2.1 + K.2.2/P.2.2 := by dsimp [L,coeff,lin]; field_simp
  have la : D.1*L.1 = K.1/P.1 := by dsimp [L,coeff]; field_simp
  have red : K.1*t*P.2.1*P.2.2 + K.2.1*P.2.2*X + K.2.2*X*P.2.1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left ht
    dsimp [X]; linear_combination hQ
  have he : X * lin L D = D.1*(1-t)*L.1 := by
    rw [ld,show D.1*(1-t)*L.1=(1-t)*(D.1*L.1) by ring,la]
    field_simp
    dsimp [X] at *
    linear_combination P.1*red
  have uu : X*u = D.1*(1-t) := by dsimp [X]; linear_combination u*hw + (1-P.1)*hu - (1-t)*hv
  have addlin (Z : Pt) (k : ℝ) : lin L (along Z P k) = lin L Z-k*L.1 := by dsimp [lin,along]; unfold lin at lp; linear_combination k*lp
  have lq : lin L (along (1,0,0) P t) = (1-t)*L.1 := by rw [addlin]; simp [lin]; ring
  have hh : ∀ Z Q : Pt, ∀ k : ℝ, lin L (mix Z Q k) = (1-k)*lin L Z+k*lin L Q := by intros; unfold lin mix; ring
  constructor
  · rw [hh,lq]; change D.1+s*(X-D.1)=0 at ho
    apply (mul_eq_zero.mp _).resolve_left hX
    linear_combination (1-s)*he + (1-t)*L.1*ho
  · rw [addlin]; apply (mul_eq_zero.mp _).resolve_left hX
    linear_combination he - L.1*uu
private theorem cv (K D : Pt) : val (rot K) (rot D) = val K D := by unfold val rot; ring
private theorem cp {P : Pt} (h : plane P) : plane (rot P) := by unfold plane rot at *; linarith

theorem OMA.solution : type_of% @OMA.S_mo_234514.main := by
 intro K P D A B C E F G ha hb hc p d hd h i j
 have hx := dn h
 have hy := dn i
 have hz := dn j
 have hq := nz h hb p
 have hr := nz i hc (cp p)
 have hp := nz j ha (cp (cp p))
 let L := coeff K P D
 refine ⟨L, ?_, lp' hp hq hr hx hy hz hd, ?_⟩
 · intro z
   have := congrArg Prod.fst z
   exact (div_ne_zero ha (mul_ne_zero hp hx)) this
 · obtain ⟨a,e⟩ := localSide h hp hq hr hx hy hz hd
   obtain ⟨b,f⟩ := localSide i hq hr hp hy hz hx ((cv K D).trans hd)
   obtain ⟨c,g⟩ := localSide j hr hp hq hz hx hy ((cv _ _).trans ((cv K D).trans hd))
   change lin (rot L) (rot B) = 0 at b
   change lin (rot L) (rot F) = 0 at f
   change lin (rot (rot L)) (rot (rot C)) = 0 at c
   change lin (rot (rot L)) (rot (rot G)) = 0 at g
   simp only [cycleLin] at b c f g
   exact ⟨a,b,c,e,f,g⟩
