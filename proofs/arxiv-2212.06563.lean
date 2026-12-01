import OMAStatements.S_arxiv_2212_06563

-- Problem: Cranston's odd-coloring conjecture fails for c = 4
-- Upstream: statements/arxiv-2212.06563.lean (declaration OMA.S_arxiv_2212_06563.main)
-- Credit: @KoteevichBro

namespace Arxiv221206563Proof

open OMA.S_arxiv_2212_06563

/-- Adjacency on the 5-cycle C_5. -/
def c5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance : DecidableRel c5Adj := fun u v => by
  unfold c5Adj
  infer_instance

/-- The 5-cycle graph on Fin 5. -/
def c5 : SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> omega⟩

instance : DecidableRel c5.Adj := fun u v => by
  change Decidable (c5Adj u v)
  infer_instance

lemma c5_deg (u : Fin 5) :
    (Finset.univ.filter (fun v : Fin 5 => c5.Adj u v)).card = 2 := by
  fin_cases u <;> decide

lemma c5_common_neighbor : ∀ u v : Fin 5, u ≠ v → ¬ c5.Adj u v →
    ∃ w : Fin 5, Finset.univ.filter (fun x : Fin 5 => c5.Adj w x) = {u, v} := by
  decide

lemma c5_mad_lt : MadLt c5 (4 * (4 : ℚ) / ((4 : ℚ) + 2)) := by
  intro S hS
  unfold avgDegOn
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by
    exact_mod_cast hS.card_pos
  have hcard : ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card ≤ 2 * S.card := by
    calc ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card
        = ∑ u ∈ S, (S.filter (fun v => c5.Adj u v)).card := by
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ u ∈ S, (Finset.univ.filter (fun v : Fin 5 => c5.Adj u v)).card := by
            refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv.2
      _ = ∑ _u ∈ S, 2 := Finset.sum_congr rfl fun u _ => c5_deg u
      _ = 2 * S.card := by simp [mul_comm]
  have hcardQ : (((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card : ℚ) ≤ 2 * (S.card : ℚ) := by
    exact_mod_cast hcard
  have hdiv : (((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card : ℚ) / (S.card : ℚ) ≤ 2 := by
    rw [div_le_iff₀ hSpos]
    exact hcardQ
  linarith

lemma c5_no_odd_four_coloring : ¬ ∃ f : Fin 5 → Fin 4, IsOddColoring c5 4 f := by
  rintro ⟨f, hprop, hodd⟩
  have hinj : Function.Injective f := by
    intro u v hfeq
    by_contra huv
    by_cases hadj : c5.Adj u v
    · exact hprop u v hadj hfeq
    · obtain ⟨w, hw⟩ := c5_common_neighbor u v huv hadj
      have hne_w : ∃ x : Fin 5, c5.Adj w x := by
        refine ⟨u, ?_⟩
        have hu : u ∈ Finset.univ.filter (fun x : Fin 5 => c5.Adj w x) := by rw [hw]; simp
        exact (Finset.mem_filter.mp hu).2
      obtain ⟨a, ha⟩ := hodd w hne_w
      have hsub : Finset.univ.filter (fun x : Fin 5 => c5.Adj w x ∧ f x = a) =
          ({u, v} : Finset (Fin 5)).filter (fun x => f x = a) := by
        rw [← hw, Finset.filter_filter]
      have hfilt : (Finset.univ.filter (fun x : Fin 5 => c5.Adj w x ∧ f x = a)).card = 0 ∨
          (Finset.univ.filter (fun x : Fin 5 => c5.Adj w x ∧ f x = a)).card = 2 := by
        rw [hsub]
        by_cases hfa : f u = a
        · right
          have hfv : f v = a := hfeq.symm.trans hfa
          have heq : ({u, v} : Finset (Fin 5)).filter (fun x => f x = a) = {u, v} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hfa⟩
              · exact ⟨Or.inr rfl, hfv⟩
          rw [heq, Finset.card_pair huv]
        · left
          have hfv : f v ≠ a := fun h => hfa (hfeq.trans h)
          have heq : ({u, v} : Finset (Fin 5)).filter (fun x => f x = a) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl)
            · exact hfa
            · exact hfv
          rw [heq, Finset.card_empty]
      rcases hfilt with h0 | h2
      · rw [h0] at ha
        exact (by decide : ¬ Odd 0) ha
      · rw [h2] at ha
        exact (by decide : ¬ Odd 2) ha
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

end Arxiv221206563Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro hcran
  exact Arxiv221206563Proof.c5_no_odd_four_coloring
    (hcran (Fin 5) Arxiv221206563Proof.c5 Arxiv221206563Proof.c5_mad_lt)
