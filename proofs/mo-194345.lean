import OMAStatements.S_mo_194345
import Mathlib

namespace OMA.W194345
open OMA.S_mo_194345

theorem inner_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    OMA.S_mo_194345.inner Gᶜ s + OMA.S_mo_194345.inner G s = s.card.choose 2 := by
  classical
  unfold OMA.S_mo_194345.inner
  have key := Finset.card_filter_add_card_filter_not (s := s.powersetCard 2)
      (fun e : Finset (Fin n) => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)
  rw [Finset.card_powersetCard] at key
  rw [← key, add_comm]
  congr 2
  ext e
  simp only [Finset.mem_filter]
  refine and_congr_right ?_
  intro he
  rw [Finset.mem_powersetCard] at he
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he.2
  simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.compl_adj]
  constructor
  · intro h h2
    exact (h x (Or.inl rfl) y (Or.inr rfl) hxy).2 (h2 x (Or.inl rfl) y (Or.inr rfl) hxy)
  · intro h a ha b hb hab
    refine ⟨hab, fun hadj => h ?_⟩
    intro c hc d hd hcd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;> first | exact absurd rfl hab | exact absurd rfl hcd | exact hadj | exact hadj.symm

theorem numEdges_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges Gᶜ + numEdges G = n.choose 2 := by
  unfold numEdges
  rw [inner_compl]; simp

theorem oddTriples_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples Gᶜ + oddTriples G = n.choose 3 := by
  classical
  unfold oddTriples
  have hc : n.choose 3 = ((Finset.univ : Finset (Fin n)).powersetCard 3).card := by
    rw [Finset.card_powersetCard]; simp
  have key := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)).powersetCard 3)
      (fun s : Finset (Fin n) => Odd (OMA.S_mo_194345.inner G s))
  rw [hc, ← key, add_comm]
  congr 2
  ext s
  simp only [Finset.mem_filter]
  refine and_congr_right ?_
  intro hs
  rw [Finset.mem_powersetCard] at hs
  have h := inner_compl G s
  rw [hs.2] at h
  have h3 : Nat.choose 3 2 = 3 := by decide
  rw [h3] at h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

end OMA.W194345

open OMA.S_mo_194345 OMA.W194345 in
theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  classical
  intro n e t he ht
  unfold count
  apply Finset.card_nbij' (fun G => Gᶜ) (fun G => Gᶜ)
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
    have h1 := numEdges_compl G
    have h2 := oddTriples_compl G
    omega
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
    have h1 := numEdges_compl G
    have h2 := oddTriples_compl G
    omega
  · intro G _; exact compl_compl G
  · intro G _; exact compl_compl G
