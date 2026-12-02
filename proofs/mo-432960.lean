import OMAStatements.S_mo_432960
import Mathlib

namespace OMA.W246U

open OMA.S_mo_432960 Topology Filter TopologicalSpace

lemma not_countable : ¬ Countable Index := by
  intro h
  have h1 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [Cardinal.mk_toType, Cardinal.card_ord] at h1
  have h2 : Cardinal.aleph0 < Cardinal.aleph.{0} 1 := by simp
  exact absurd h1 (not_le.mpr h2)

lemma exists_acc (f : Index → ℕ → ℝ) : ∃ a : Index, f a ∈ closure (f '' Set.Iio a) := by
  by_contra hcon
  push Not at hcon
  have hB := isBasis_countableBasis (ℕ → ℝ)
  have hex : ∀ a : Index, ∃ O ∈ countableBasis (ℕ → ℝ), f a ∈ O ∧ O ∩ f '' Set.Iio a = ∅ := by
    intro a
    have h := hcon a
    rw [mem_closure_iff_nhds] at h
    push Not at h
    obtain ⟨t, ht, hte⟩ := h
    obtain ⟨O, hO, hfa, hOt⟩ := hB.mem_nhds_iff.mp ht
    refine ⟨O, hO, hfa, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have : y ∈ t ∩ f '' Set.Iio a := ⟨hOt hy.1, hy.2⟩
    rw [hte] at this
    exact this
  choose c hc using hex
  have hinj : Function.Injective (fun a => (⟨c a, (hc a).1⟩ : countableBasis (ℕ → ℝ))) := by
    intro a b hab
    simp only [Subtype.mk.injEq] at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : f a ∈ c b ∩ f '' Set.Iio b := ⟨hab ▸ (hc a).2.1, ⟨a, h, rfl⟩⟩
      rw [(hc b).2.2] at h1
      exact h1
    · have h1 : f b ∈ c a ∩ f '' Set.Iio a := ⟨hab ▸ (hc b).2.1, ⟨b, h, rfl⟩⟩
      rw [(hc a).2.2] at h1
      exact h1
  have : Countable (countableBasis (ℕ → ℝ)) := (countable_countableBasis (ℕ → ℝ)).to_subtype
  exact not_countable hinj.countable

end OMA.W246U

open Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_432960.main := by
  intro U f hf
  obtain ⟨s, hs⟩ := OMA.W246U.exists_acc f
  set G : Filter OMA.S_mo_432960.Index := comap f (𝓝 (f s)) ⊓ 𝓟 (Set.Iio s) with hG
  have hne : G.NeBot := by
    rw [hG, inf_principal_neBot_iff]
    intro W hW
    obtain ⟨V, hV, hVW⟩ := mem_comap.mp hW
    obtain ⟨y, hyV, b, hb, rfl⟩ := mem_closure_iff_nhds.mp hs V hV
    exact ⟨b, hVW hyV, hb⟩
  let F := @Ultrafilter.of _ G hne
  have hFG : (F : Filter _) ≤ G := Ultrafilter.of_le G
  refine ⟨F, ?_⟩
  have hIio : Set.Iio s ∈ F := hFG (mem_inf_of_right (mem_principal_self _))
  refine Filter.mem_of_superset hIio ?_
  intro η hη
  refine U.toFilter.mem_of_superset (hf η s hη) ?_
  intro n hn
  apply hFG
  apply mem_inf_of_left
  refine ⟨{x : ℕ → ℝ | f η n < x n}, ?_, fun a ha => ha⟩
  exact (isOpen_lt continuous_const (continuous_apply n)).mem_nhds hn

