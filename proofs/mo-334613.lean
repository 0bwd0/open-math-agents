import OMAStatements.S_mo_334613
import Mathlib
namespace OMA.S_mo_334613
open Finset
private def P : Finset (Fin 6 × Fin 6) := {(0,1),(1,2),(2,3),(3,4),(4,5)}
private def A : Finset (Fin 6) := {0,1,2}
private def x (i : Fin 6) := if i.val < 3 then i.val else i.val + 3
private def W (i j : Fin 6) := Nat.dist (x i) (x j)
private theorem pt : Tree P := by unfold Tree; decide
private theorem wbase : ∀ e : Fin 6 × Fin 6, e.1 < e.2 → 1 ≤ W e.1 e.2 := by decide
private theorem wnon : ∀ e : Fin 6 × Fin 6, e.1 < e.2 → e ∉ P → 2 ≤ W e.1 e.2 := by decide
private theorem wcross : ∀ e : Fin 6 × Fin 6, ¬ (e.1 ∈ A ↔ e.2 ∈ A) → 4 ≤ W e.1 e.2 := by decide
private theorem wcross_non : ∀ e : Fin 6 × Fin 6, e.1 < e.2 → ¬ (e.1 ∈ A ↔ e.2 ∈ A) → e ∉ P → 5 ≤ W e.1 e.2 := by decide
private theorem cost (F : Finset (Fin 6 × Fin 6)) (h : Tree F) : 8 ≤ ∑ e ∈ F, W e.1 e.2 := by
 obtain ⟨c,hc,hcross⟩ := h.2.2 A (by decide) (by decide)
 have lower : ∀ e ∈ F, 1 + (if e = c then 3 else 0) ≤ W e.1 e.2 := by
  intro e he
  by_cases ec : e = c
  · simpa [ec] using wcross c hcross
  · simpa [ec] using wbase e (h.1 e he)
 have hs := sum_le_sum lower
 simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq',if_pos hc] at hs
 have hf := h.2.1
 omega
private theorem pm : MST W P := ⟨pt, fun F h => (show (∑ e ∈ P, W e.1 e.2) = 8 by decide) ▸ cost F h⟩
private theorem uniq (F : Finset (Fin 6 × Fin 6)) (h : MST W F) : F = P := by
 have hsub : F ⊆ P := by
  by_contra hn
  obtain ⟨b,hb,hbP⟩ := not_subset.mp hn
  obtain ⟨c,hc,hcross⟩ := h.1.2.2 A (by decide) (by decide)
  have lower : ∀ e ∈ F, 1 + (if e = c then 3 else 0) + (if e = b then 1 else 0) ≤ W e.1 e.2 := by
   intro e he
   by_cases ec : e = c
   · subst e
     by_cases eb : c = b
     · have hcnot : c ∉ P := by intro hcp; apply hbP; simpa [eb] using hcp
       rw [if_pos rfl,if_pos eb]
       exact wcross_non c (h.1.1 c hc) hcross hcnot
     · rw [if_pos rfl,if_neg eb]
       exact wcross c hcross
   · rw [if_neg ec]
     by_cases eb : e = b
     · rw [if_pos eb,eb]; exact wnon b (h.1.1 b hb) hbP
     · rw [if_neg eb]; exact wbase e (h.1.1 e he)
  have hs := sum_le_sum lower
  have hcard := h.1.2.1
  have hsum := h.2 P pt
  have hp : (∑ e ∈ P, W e.1 e.2) = 8 := by decide
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_eq', if_pos hb, if_pos hc] at hs
  omega
 apply eq_of_subset_of_card_le hsub
 have hf := h.1.2.1
 have hp : P.card = 5 := by decide
 omega
end OMA.S_mo_334613
open OMA.S_mo_334613 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334613.main) := by
 intro H
 obtain ⟨E,hm,hn⟩ := H 6 2 (by decide) (by decide) (by decide) W (by decide) (by decide) ⟨P,pm⟩ (fun F h => uniq F h ▸ (by unfold Bounded; decide))
 have heq : E = P := uniq E hm
 subst E
 exact (show ¬ (Near W 2 2 3 ∨ Near W 2 3 2) by unfold Near; decide) (hn (2,3) (by decide))
