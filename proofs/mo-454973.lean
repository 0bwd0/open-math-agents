import OMAStatements.S_mo_454973
import Mathlib
open OMA.S_mo_454973
private theorem singleClass {n} (ex : ∃ T : P n, good T) (h : ∀ T S : P n, good T → good S → iso T S) : (classes n).card = 1 := by
 classical
 apply Finset.card_eq_one.mpr
 refine ⟨{S | good S}, ?_⟩
 unfold classes
 obtain ⟨T,hT⟩ := ex
 have he : (Finset.univ.filter (good (n := n))).Nonempty := ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩
 rw [← Finset.image_const he ({S : P n | good S})]
 apply Finset.image_congr
 intro U hu
 ext S
 change (good S ∧ iso U S) ↔ good S
 exact ⟨And.left, fun hs => ⟨hs,h U S (Finset.mem_filter.mp hu).2 hs⟩⟩
private theorem nodiag : ∀ f : X 2 → X 2 → X 2, Latin f → f 0 0 = f 1 1 := by unfold Latin; decide +kernel
private def coeff (s : Bool) (x y : X 3) := if s then y+x else y-x
private theorem table : ∀ a b c d e f : X 3, let g : X 3 → X 3 → X 3 := ![![0,1,2], ![a,b,c], ![d,e,f]]; ((∀ x, Function.Injective (g x)) ∧ (∀ y, Function.Injective (fun x => g x y))) → ∃ s, ∀ x y, g x y = coeff s x y := by decide +kernel
private theorem factorRow (f : X 3 → X 3 → X 3) (hf : Latin f) : ∃ (c : Equiv.Perm (X 3)) (s : Bool), ∀ x y, f x y = c (coeff s x y) := by
 let c := Equiv.ofBijective (f 0) (hf.1 0)
 let g (x y : X 3) := c.symm (f x y)
 have hz (y) : g 0 y = y := c.symm_apply_apply y
 have hg : g = ![![0,1,2], ![g 1 0,g 1 1,g 1 2], ![g 2 0,g 2 1,g 2 2]] := by
  funext x y; fin_cases x <;> fin_cases y <;> first | rfl | apply hz
 have ht := table (g 1 0) (g 1 1) (g 1 2) (g 2 0) (g 2 1) (g 2 2)
 dsimp only at ht
 rw [← hg] at ht
 obtain ⟨s,hs⟩ := ht ⟨fun x => c.symm.injective.comp (hf.1 x).1, fun y => c.symm.injective.comp (hf.2 y).1⟩
 exact ⟨c,s,fun x y => c.symm_apply_eq.mp (hs x y)⟩
private theorem rep3 (T : P 3) (hT : good T) : ∃ a c d : Equiv.Perm (X 3), ∀ x y, T (x,y) = (c (y+a x), d (y-a x)) := by
 have hl := hT T (by simp)
 obtain ⟨c,s,hs⟩ := factorRow _ hl.1
 obtain ⟨d,t,ht⟩ := factorRow _ hl.2
 have h (x y) : T (x,y) = (c (coeff s x y),d (coeff t x y)) := Prod.ext (hs x y) (ht x y)
 cases s <;> cases t
 · have e := T.injective (show T (0,0) = T (1,1) by rw [h,h]; rfl)
   exact False.elim ((by decide : ((0,0) : X 3 × X 3) ≠ (1,1)) e)
 · refine ⟨Equiv.neg _,c,d,fun x y => ?_⟩
   simpa [coeff,sub_eq_add_neg] using h x y
 · exact ⟨Equiv.refl _,c,d,h⟩
 · have e := T.injective (show T (0,1) = T (1,0) by rw [h,h]; rfl)
   exact False.elim ((by decide : ((0,1) : X 3 × X 3) ≠ (1,0)) e)
private def canon : P 3 where
 toFun p := (p.2 + p.1,p.2 - p.1)
 invFun p := ((p.1-p.2)*2,(p.1+p.2)*2)
 left_inv := by decide +kernel
 right_inv := by decide +kernel
private theorem hc : good canon := by
 intro U hu
 simp at hu
 rcases hu with rfl | rfl <;> unfold Latin <;> decide +kernel
theorem OMA.solution : type_of% @OMA.S_mo_454973.main := by
 classical
 refine ⟨?_,?_,?_⟩
 · apply singleClass
   · refine ⟨Equiv.refl _,fun U hu => ?_⟩
     constructor <;> constructor <;> intro x <;> exact Function.bijective_of_subsingleton _
   · intro T S _ _
     exact ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,Equiv.refl _,false,false,Subsingleton.elim _ _⟩
 · have bad (T : P 2) (h : good T) : False := by
    have hl := h T (by simp)
    have e := T.injective (Prod.ext (nodiag _ hl.1) (nodiag _ hl.2))
    exact (by decide : ((0,0) : X 2 × X 2) ≠ (1,1)) e
   simp [classes,show ∀ T : P 2, ¬good T from bad]
 · apply singleClass ⟨canon,hc⟩
   intro T S hT hS
   obtain ⟨a,c,d,h⟩ := rep3 T hT
   obtain ⟨b,e,f,k⟩ := rep3 S hS
   refine ⟨b.trans a.symm,Equiv.refl _,c.symm.trans e,d.symm.trans f,false,false,?_⟩
   ext1 p
   rcases p with ⟨x,y⟩
   simp [OMA.S_mo_454973.flip,Equiv.prodCongr_apply,k,h]
