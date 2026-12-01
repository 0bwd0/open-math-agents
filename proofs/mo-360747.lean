import OMAStatements.S_mo_360747
import Mathlib
open OMA.S_mo_360747

private lemma expandScore {m n} {G M : Finset (Edge m n)} (h : M ⊆ G)
    (c : Edge m n → ℝ) (w : Edge m n → Edge m n → ℝ) :
    score M c w = (∑ a ∈ G, c a * (if a ∈ M then 1 else 0)) +
      ∑ a ∈ G, ∑ b ∈ G, if a = b then 0 else w a b * (if a ∈ M ∧ b ∈ M then 1 else 0) := by
  classical
  have hf : G.filter (· ∈ M) = M := by ext a; simp only [Finset.mem_filter]; exact ⟨And.right, fun ha => ⟨h ha, ha⟩⟩
  unfold score
  conv_lhs => rw [← hf]
  simp only [Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ M
    · simp only [ha, if_true, true_and]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp_all
    · simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  classical
  intro m n G c w hw t
  constructor
  · rintro ⟨M, ⟨hs, hm⟩, ht⟩
    refine ⟨fun a => if a ∈ M then 1 else 0, fun a b => if a ∈ M ∧ b ∈ M then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro a _; by_cases ha : a ∈ M <;> simp [ha]
    · intro a _ b _ hab hc
      by_cases ha : a ∈ M
      · by_cases hb : b ∈ M
        · have hfalse : False := hm a ha b hb hab hc
          exact hfalse.elim
        · simp [ha, hb]
      · by_cases hb : b ∈ M <;> simp [ha, hb]
    · intro a _ b _ _
      by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> norm_num [ha,hb]
    · rwa [← expandScore hs]
  · rintro ⟨x,y,hx,hc,hy,ht⟩
    let M := G.filter (fun a => x a = 1)
    have hs : M ⊆ G := Finset.filter_subset _ _
    have hi (a) (ha : a ∈ G) : x a = if a ∈ M then 1 else 0 := by
      rcases hx a ha with h | h <;> simp [M,ha,h]
    refine ⟨M, ⟨hs, ?_⟩, ht.trans ?_⟩
    · intro a ha b hb hn hc'
      have h := hc a (hs ha) b (hs hb) hn hc'
      rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2] at h
      norm_num at h
    · rw [expandScore hs]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro a ha
        rw [hi a ha]
      · apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        split_ifs with hab hm
        · rfl
        · apply mul_le_mul_of_nonpos_left _ (hw a ha b hb hab)
          have h := (hy a ha b hb hab).2
          rw [(Finset.mem_filter.mp hm.1).2,(Finset.mem_filter.mp hm.2).2] at h
          linarith
        · exact mul_le_mul_of_nonpos_left (hy a ha b hb hab).1 (hw a ha b hb hab)
