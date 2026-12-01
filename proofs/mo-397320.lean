import OMAStatements.S_mo_397320
import Mathlib

open Finset OMA.S_mo_397320

private theorem countFormula {n k : ℕ} (G : SimpleGraph (Fin n)) (a : Fin k → ℕ) :
    (∑ t : Finset (Fin n), (-1 : ℤ)^t.card * ∏ i, (available G (a i) t : ℤ)) =
    ∑ f : (i : Fin k) → ↥(pieces G (a i)),
      if univ.biUnion (fun i => (f i).val) = univ then (1 : ℤ) else 0 := by
  classical
  let F := (i : Fin k) → ↥(pieces G (a i))
  let U (f : F) := univ.biUnion fun i => (f i).val
  have expand (t : Finset (Fin n)) : (∏ i, (available G (a i) t : ℤ)) =
      ∑ f : F, if Disjoint (U f) t then (1 : ℤ) else 0 := by
    have hi (i : Fin k) : (available G (a i) t : ℤ) = ∑ s : ↥(pieces G (a i)), if Disjoint s.val t then 1 else 0 := by
      simp [available, Finset.sum_boole, Finset.filter_attach (fun s => Disjoint s t)]
    simp_rw [hi]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : Disjoint (U f) t
    · have ha : ∀ i, Disjoint (f i).val t := by simpa [U, Finset.disjoint_biUnion_left] using h
      simp [ha, h]
    · have ha : ¬ ∀ i, Disjoint (f i).val t := by simpa [U, Finset.disjoint_biUnion_left] using h
      obtain ⟨i, hi⟩ := not_forall.mp ha
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [hi]
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have he (t : Finset (Fin n)) : Disjoint (U f) t ↔ t ⊆ (U f)ᶜ := by
    rw [Finset.subset_compl_iff_disjoint_left, disjoint_comm]
  simp_rw [mul_ite, mul_one, mul_zero, he]
  rw [← Finset.sum_filter]
  have hs : univ.filter (fun t : Finset (Fin n) => t ⊆ (U f)ᶜ) = ((U f)ᶜ).powerset := by ext; simp
  rw [hs, Finset.sum_powerset_neg_one_pow_card]
  simp [U]

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  classical
  intro n _ G _
  constructor
  · intro H k a hp hs
    obtain ⟨b, hb, hu⟩ := H k a hp hs
    rw [countFormula]
    let f (i : Fin k) : ↥(pieces G (a i)) := ⟨b i, hb i⟩
    apply Finset.sum_pos'
    · intro i _; positivity
    · exact ⟨f, mem_univ _, by simp [f, hu]⟩
  · intro H k a hp hs
    have h := H k a hp hs
    rw [countFormula, Finset.sum_boole] at h
    norm_cast at h
    obtain ⟨f, hf⟩ := Finset.card_pos.mp h
    exact ⟨fun i => (f i).val, fun i => (f i).property, (Finset.mem_filter.mp hf).2⟩
