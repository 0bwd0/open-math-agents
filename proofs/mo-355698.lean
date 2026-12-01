import OMAStatements.S_mo_355698
import Mathlib

namespace Counter355698
open OMA.S_mo_355698
private def f : Fin 12 → Fin 12 := ![0,0,0,1,1,2,2,2,4,4,5,6]
private def g : Fin 12 → Fin 12 := ![0,0,0,2,2,1,1,2,4,4,5,6]
private def deg (h : Fin 12 → Fin 12) (x : Fin 12) := (Finset.univ.filter (fun i => h i = x)).card
private theorem deg_eq (e : Equiv.Perm (Fin 12)) (he : ∀ x, e (f x) = g (e x)) (x : Fin 12) : deg f x = deg g (e x) := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← he, hi]
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    apply e.injective
    simpa [he] using hj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem sig : sigma f = sigma g := by
  funext i j
  have h : ∀ i j, sigma f i j = sigma g i j := by decide +kernel
  exact h i j

theorem witness : Connected f ∧ Connected g := by
  have hf : ∀ x, f^[3] x = 0 := by decide
  have hg : ∀ x, g^[3] x = 0 := by decide
  exact ⟨fun x y => ⟨3,3,(hf x).trans (hf y).symm⟩, fun x y => ⟨3,3,(hg x).trans (hg y).symm⟩⟩

theorem result : type_of% @OMA.S_mo_355698.main := by
  refine ⟨12, by decide, f, g, sig, witness.1, witness.2, ⟨0,rfl⟩, ⟨0,rfl⟩, ?_⟩
  rintro ⟨e,he⟩
  have h : ∀ x, deg g x = 2 → deg g (g x) ≠ 2 := by decide
  have h₁ : deg f 4 = 2 := by decide
  have h₂ : deg f (f 4) = 2 := by decide
  rw [deg_eq e he] at h₁ h₂
  rw [he] at h₂
  exact h (e 4) h₁ h₂
end Counter355698

theorem OMA.solution : type_of% @OMA.S_mo_355698.main := Counter355698.result
