import OMAStatements.S_mo_91373
import Mathlib

open OMA.S_mo_91373 Finset

private theorem hitting {V I : Type*} (G : I → SimpleGraph V) :
    Represents G ↔ ∃ M, Matching M ∧ ∀ i, ∃ e ∈ M, e ∈ (G i).edgeSet := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨Set.range f, ⟨?_, ?_⟩, fun i => ⟨f i, ⟨i, rfl⟩, hf i⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact (G i).not_isDiag_of_mem_edgeSet (hf i)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact h i j
  · rintro ⟨M, hM, hit⟩
    choose f hf hg using hit
    exact ⟨f, hg, fun i j => hM.2 _ (hf i) _ (hf j)⟩

theorem OMA.solution : type_of% @OMA.S_mo_91373.main := by
  classical
  refine ⟨fun _ _ => hitting, ?_⟩
  intro V I _ _ G
  let miss := fun (M : Finset (Sym2 V)) (i : I) => ∀ e ∈ M, e ∉ (G i).edgeSet
  let good := (pool V).filter fun M => ∀ i, ¬ miss M i
  have hex : Represents G ↔ good.Nonempty := by
    rw [hitting]
    constructor
    · rintro ⟨M, hm, hh⟩
      refine ⟨M.toFinset, mem_filter.mpr ⟨?_, ?_⟩⟩
      · simpa [pool] using hm
      · intro i hi
        obtain ⟨e, he, hg⟩ := hh i
        exact hi e (Set.mem_toFinset.mpr he) hg
    · rintro ⟨M, hM⟩
      obtain ⟨hm, hh⟩ := mem_filter.mp hM
      refine ⟨M, ?_, ?_⟩
      · simpa [pool] using hm
      · intro i
        simpa [miss, not_forall] using hh i
  let b := fun M i => if miss M i then (1 : ℤ) else 0
  have hp (M : Finset (Sym2 V)) : (∏ i, (1 - b M i)) = if ∀ i, ¬ miss M i then 1 else 0 := by
    have he (i : I) : 1 - b M i = if ¬ miss M i then 1 else 0 := by by_cases h : miss M i <;> simp [b,h]
    simp only [he]
    simpa only [mem_univ, forall_const] using (prod_boole (M₀ := ℤ) (s := univ) (p := fun i => ¬ miss M i))
  have hs (s : Finset I) : (∑ M ∈ pool V, ∏ i ∈ s, b M i) = (avoiding G s : ℤ) := by
    have hprod (M) : (∏ i ∈ s, b M i) = if ∀ i ∈ s, miss M i then 1 else 0 := by
      by_cases h : ∀ i ∈ s, miss M i
      · simp only [if_pos h]
        apply prod_eq_one
        intro i hi
        simp [b, h i hi]
      · simp only [if_neg h]
        push_neg at h
        obtain ⟨i, hi, hn⟩ := h
        apply prod_eq_zero hi
        simp [b, hn]
    simp only [hprod]
    unfold avoiding
    convert sum_boole (R := ℤ) (fun M => ∀ i ∈ s, miss M i) (pool V) using 1 <;> congr!
  have count : (good.card : ℤ) = ∑ s ∈ (univ : Finset I).powerset, (-1 : ℤ)^s.card * (avoiding G s : ℤ) := by
    calc
      _ = ∑ M ∈ pool V, ∏ i, (1 - b M i) := by
        simp only [hp]
        exact (sum_boole (R := ℤ) (fun M => ∀ i, ¬ miss M i) (pool V)).symm
      _ = ∑ M ∈ pool V, ∑ s ∈ (univ : Finset I).powerset, (-1 : ℤ)^s.card * ∏ i ∈ s, b M i := by
        apply sum_congr rfl
        intro M _
        simpa using prod_sub (fun _ : I => (1 : ℤ)) (b M) univ
      _ = _ := by rw [sum_comm]; simp_rw [← mul_sum, hs]
  rw [← count, hex, ← card_pos]
  exact_mod_cast Iff.rfl
