import OMAStatements.S_mo_482889
import Mathlib
open OMA.S_mo_482889
open scoped InnerProductSpace
namespace TensorProof
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private def Test {D : Submodule ℂ E} (A : D →ₗ[ℂ] E) (a p : E) := ∀ i : D, ⟪a,A i⟫_ℂ = ⟪p,(i:E)⟫_ℂ
private theorem extendTest [CompleteSpace E] {D : Submodule ℂ E} {A : D →ₗ[ℂ] E} (hc : Closable A) (f : E →L[ℂ] ℂ) (hf : ∀ a p, Test A a p → f a = 0) (i : E) : f i = 0 := by
 classical
 let z := (InnerProductSpace.toDual ℂ E).symm f
 have hz (i : E) : ⟪z,i⟫_ℂ = f i := InnerProductSpace.toDual_symm_apply
 suffices z = 0 by rw [← hz, this, inner_zero_left]
 by_contra h
 let s : Set (E × E) := {p | ∃ a : D, p = (a.val,A a)}
 let G := hull s
 haveI : IsClosed (G : Set (E × E)) := (Submodule.span ℂ s).isClosed_topologicalClosure
 have hn : G.mkQL (0,z) ≠ 0 := fun hh => h (hc z ((Submodule.Quotient.mk_eq_zero G).mp hh))
 obtain ⟨g,hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
 let L := g.comp G.mkQL
 let U := L.comp (ContinuousLinearMap.inl ℂ E E)
 let V := L.comp (ContinuousLinearMap.inr ℂ E E)
 let a := (InnerProductSpace.toDual ℂ E).symm V
 let p := (InnerProductSpace.toDual ℂ E).symm (-U)
 have ha (x : E) : ⟪a,x⟫_ℂ = V x := InnerProductSpace.toDual_symm_apply
 have hp (x : E) : ⟪p,x⟫_ℂ = -U x := InnerProductSpace.toDual_symm_apply
 have ht : Test A a p := by
  intro j
  rw [ha,hp]
  have hj : ((j:E),A j) ∈ G := (Submodule.span ℂ s).le_topologicalClosure (Submodule.subset_span (show ((j:E),A j) ∈ s from ⟨j,rfl⟩))
  have hq := (Submodule.Quotient.mk_eq_zero G).mpr hj
  have hL : L ((j:E),A j) = 0 := by change g (Submodule.Quotient.mk _) = 0; rw [hq,map_zero]
  have hs := L.map_add ((j:E),0) (0,A j)
  change L (0,A j) = -L ((j:E),0)
  simpa [eq_neg_iff_add_eq_zero, add_comm] using (show L ((j:E),0) + L (0,A j) = 0 by rw [← hs]; simpa using hL)
 have hz' : ⟪z,a⟫_ℂ = 0 := (hz a).trans (hf a p ht)
 exact hg (show V z = 0 from (ha z).symm.trans (inner_eq_zero_symm.mp hz'))
private theorem transfer {s : Set (H × H)} {a p x y : H} (h : (x,y) ∈ hull s) (hs : ∀ q ∈ s, ⟪a,q.2⟫_ℂ = ⟪p,q.1⟫_ℂ) : ⟪a,y⟫_ℂ = ⟪p,x⟫_ℂ := by
 let L := (-(innerSL ℂ p)).coprod (innerSL ℂ a)
 have hle : hull s ≤ L.toLinearMap.ker := (Submodule.span ℂ s).topologicalClosure_minimal (Submodule.span_le.mpr (by
  intro q hq
  change -⟪p,q.1⟫_ℂ + ⟪a,q.2⟫_ℂ = 0
  rw [hs q hq,neg_add_cancel])) L.isClosed_ker
 have hh := hle h
 change -⟪p,x⟫_ℂ + ⟪a,y⟫_ℂ = 0 at hh
 linear_combination hh
private theorem leftTest (T : TensorModel E F H) {D : Submodule ℂ E} {A : D →ₗ[ℂ] E} {a p : E} (ht : Test A a p) (b : F) {x y : H} (h : (x,y) ∈ leftG T A) : ⟪T.t a b,y⟫_ℂ = ⟪T.t p b,x⟫_ℂ := by
 apply transfer h
 rintro _ ⟨i,j,rfl⟩
 simp only [T.gram,ht i]
private theorem rightTest (T : TensorModel E F H) {K : Submodule ℂ F} {B : K →ₗ[ℂ] F} {b q : F} (ht : Test B b q) (a : E) {x y : H} (h : (x,y) ∈ rightG T B) : ⟪T.t a b,y⟫_ℂ = ⟪T.t a q,x⟫_ℂ := by
 apply transfer h
 rintro _ ⟨i,j,rfl⟩
 simp only [T.gram,ht j]
end TensorProof
open TensorProof
theorem OMA.solution : type_of% @OMA.S_mo_482889.main := by
 intro E _ _ _ F _ _ _ H _ _ _ T D K A B _ _ hc hd x l r u v hl hu hr hv
 apply sub_eq_zero.mp
 apply T.total
 intro a b
 apply inner_eq_zero_symm.mp
 apply extendTest hc ((innerSL ℂ (u-v)).comp (T.t.flip b)) _ a
 intro c p hp
 apply extendTest hd ((innerSL ℂ (u-v)).comp (T.t c)) _ b
 intro d q hq
 apply inner_eq_zero_symm.mp
 have h₁ := rightTest T hq c hu
 have h₂ := leftTest T hp q hl
 have h₃ := leftTest T hp d hv
 have h₄ := rightTest T hq p hr
 calc
  ⟪T.t c d, u-v⟫_ℂ = ⟪T.t c q, l⟫_ℂ - ⟪T.t p d, r⟫_ℂ := by rw [inner_sub_right, h₁, h₃]
  _ = ⟪T.t p q, x⟫_ℂ - ⟪T.t p q, x⟫_ℂ := by rw [h₂, h₄]
  _ = 0 := sub_self _
