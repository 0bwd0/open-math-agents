import OMAStatements.S_mo_299134
import Mathlib

namespace OMA.P299134
open OMA.S_mo_299134 Set

lemma key {X : Type} [TopologicalSpace X] [DiscreteTopology X] (D : Set X) (y : X)
    (hy : stoneCechUnit y ∈ closure (stoneCechUnit '' D)) : y ∈ D := by
  classical
  let g : X → Bool := fun s => decide (s ∈ D)
  have hg : Continuous g := continuous_of_discreteTopology
  have hext : ∀ s, stoneCechExtend hg (stoneCechUnit s) = g s := fun s =>
    congrFun (stoneCechExtend_extends hg) s
  have hmap : MapsTo (stoneCechExtend hg) (stoneCechUnit '' D) {true} := by
    rintro _ ⟨d, hd, rfl⟩
    rw [hext]; simp [g, hd]
  have h := map_mem_closure (continuous_stoneCechExtend hg) hy hmap
  rw [closure_singleton, mem_singleton_iff, hext] at h
  simpa [g] using h

def mulB : Bool → Bool → Option Bool := fun a b =>
  if a = false then some b else if b = false then some a else none

lemma assocB : associative mulB := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

lemma adeqB (J : Set (Fin 1 → Bool)) (hJ : J = univ) :
    adequate (productRelation mulB 1) J := by
  intro F _
  refine ⟨fun _ => false, by rw [hJ]; trivial, fun x _ => ⟨x, fun i => ?_⟩⟩
  cases h : x i <;> simp [mulB, h]

lemma cofB (J E : Set (Fin 1 → Bool)) (hJ : J = univ) :
    cofinalDomains (productRelation mulB 1) J E := by
  intro F _
  exact ⟨F, by rw [hJ]; exact subset_univ _, fun y _ hy x hx => hy x hx⟩

theorem sol : type_of% @OMA.S_mo_299134.main := by
  refine ⟨?_, ?_⟩
  · intro H
    have h := H Bool 1 mulB assocB univ univ (fun _ _ _ _ _ _ => trivial)
      (adeqB univ rfl) (cofB univ univ rfl) (fun _ => trivial)
      ⟨subset_rfl, fun _ _ _ _ _ _ => trivial⟩ (adeqB univ rfl) (cofB univ univ rfl)
      (mem_image_of_mem _ (mem_univ (fun _ => true)))
    have h2 := key _ _ (h (fun _ => true) (mem_univ _))
    obtain ⟨c, hc⟩ := h2
    have := hc 0
    simp [mulB] at this
  · intro S _ _ mul _ y
    constructor
    · intro h x
      obtain ⟨c, hc⟩ := key _ _ (h x (mem_univ _))
      rw [hc]; rfl
    · intro h x _
      apply subset_closure
      refine mem_image_of_mem _ ?_
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h x)
      exact ⟨c, hc⟩

end OMA.P299134

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := OMA.P299134.sol
