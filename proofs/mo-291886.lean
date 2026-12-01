import OMAStatements.S_mo_291886
import Mathlib
open OMA.S_mo_291886
private theorem allmaps {n k} (f : Fin k → Fin n) : f ∈ maps n k := by
 induction k with
 | zero => simp [maps, Subsingleton.elim f default]
 | succ k ih =>
   simp only [maps,List.mem_flatMap,List.mem_map]
   exact ⟨f 0, List.mem_finRange _, Fin.tail f, ih _, Fin.cons_self_tail f⟩
private theorem sound {n} {G : SimpleGraph (V n)} {f} (h : Good G f) : Cover G (base G f) (label f) := by
 obtain ⟨⟨u,v,hu,hv⟩,he,hl⟩ := h
 refine ⟨?_, fun hi => hu (hi (Subtype.ext hv)),fun x y h => ⟨he x y h,x,y,h,rfl,rfl⟩,?_⟩
 · rintro ⟨b,x,rfl⟩; exact ⟨x,rfl⟩
 · rintro x b ⟨_,u,v,h,hu,hv⟩
   obtain ⟨y,⟨hy,hy'⟩,uniq⟩ := hl x u v h hu
   exact ⟨y,⟨hy,Subtype.ext (hy'.trans hv)⟩,fun z hz => uniq z ⟨hz.1,(congrArg Subtype.val hz.2).trans hv.symm⟩⟩
private theorem complete {n B} {G : SimpleGraph (V n)} {C : SimpleGraph B} {p} (h : Cover G C p) : ∃ f, Good G f := by
 classical
 obtain ⟨hs,hn,he,hl⟩ := h
 let s := Function.surjInv hs
 have hi := Function.injective_surjInv hs
 change Function.Injective s at hi
 refine ⟨s ∘ p,?_,?_,?_⟩
 · unfold Function.Injective at hn
   push Not at hn
   obtain ⟨x,y,hp,hxy⟩ := hn
   exact ⟨x,y,hxy,congrArg s hp⟩
 · intro x y h eq
   exact (he x y h).ne (hi eq)
 · intro x u v h eq
   have e : p u = p x := hi eq
   have ha := he u v h
   rw [e] at ha
   obtain ⟨y,⟨hy,hy'⟩,uniq⟩ := hl x _ ha
   exact ⟨y,⟨hy,congrArg s hy'⟩,fun z hz => uniq z ⟨hz.1,hi hz.2⟩⟩
theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
 intro n G inst
 constructor
 · intro f h
   apply sound
   exact of_decide_eq_true (List.find?_some (p := fun t => decide (Good G t)) h)
 · constructor
   · rintro hn ⟨B,C,p,h⟩
     obtain ⟨f,hf⟩ := complete h
     exact List.find?_eq_none.mp hn f (allmaps f) (decide_eq_true hf)
   · intro h
     apply List.find?_eq_none.mpr
     intro f _ hf
     exact h ⟨_,_,_,sound (of_decide_eq_true hf)⟩
