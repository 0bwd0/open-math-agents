import OMAStatements.S_mo_469808
import Mathlib
open OMA.S_mo_469808
private def b (x : ℕ) := x^2+x+1
private lemma splitA (x : ℕ) (hx : 0 < x) : angle (x+1) + angle (b x) = angle x := by
  have h : 0 < (x : ℝ) := by exact_mod_cast hx
  unfold angle b
  push_cast
  have hh : 1/((x:ℝ)+1) * (1/((x:ℝ)^2+x+1)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [show 0 < (x:ℝ)^3 by positivity]
  rw [Real.arctan_add hh]
  congr 1
  apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hh))).mpr
  field_simp
  <;> ring
private lemma grow (k r x : ℕ) (hr : r ≤ 1) (hx : 2 ≤ x) : ∃ s : Finset (List ℕ), s.card = 2^k ∧ ∀ l ∈ s, l.length = 2*k+r+1 ∧ l.Pairwise (· < ·) ∧ (∀ y ∈ l, x ≤ y) ∧ (l.map angle).sum = angle x := by
  classical
  induction k generalizing x with
  | zero =>
    interval_cases r
    · exact ⟨{[x]}, by simp, by simp⟩
    · refine ⟨{[x+1,b x]}, by simp, ?_⟩
      have hb : x+1 < b x := by unfold b; nlinarith
      simpa [hb, Nat.le_of_lt (by omega : x < b x), splitA x (by omega)]
  | succ k ih =>
    have h1 : x+2 < b x := by unfold b; nlinarith
    have h2 : b x < b (x+1) := by unfold b; nlinarith
    have h3 : b x+1 < b (b x) := by unfold b at *; nlinarith [sq_pos_of_pos (show 0 < x^2+x+1 by omega)]
    obtain ⟨s,hs,H⟩ := ih (b (b x)) (by omega)
    obtain ⟨t,ht,J⟩ := ih (b (x+1)) (by omega)
    let f := fun l : List ℕ => (x+1)::(b x+1)::l
    let g := fun l : List ℕ => (x+2)::b x::l
    refine ⟨s.image f ∪ t.image g, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (show Function.Injective f by intro a b h; simpa [f] using h), Finset.card_image_of_injective _ (show Function.Injective g by intro a b h; simpa [g] using h), hs, ht, pow_succ]; ring
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hl'
      simp [f,g] at hc
    · intro l hl
      rcases Finset.mem_union.mp hl with hl|hl
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hlen,hp,hm,hv⟩ := H a ha
        simp only [f,List.length_cons,List.pairwise_cons,List.mem_cons,List.map_cons,List.sum_cons]
        constructor
        · omega
        refine ⟨⟨?_,⟨?_,hp⟩⟩,?_,?_⟩
        · intro y hy; rcases hy with rfl|hy; · omega
          have := hm y hy; omega
        · intro y hy; have := hm y hy; omega
        · intro y hy; rcases hy with rfl|rfl|hy <;> first | omega | exact le_trans (by omega) (hm y hy)
        · rw [hv,splitA _ (by omega),splitA _ (by omega)]
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hlen,hp,hm,hv⟩ := J a ha
        simp only [g,List.length_cons,List.pairwise_cons,List.mem_cons,List.map_cons,List.sum_cons]
        constructor
        · omega
        refine ⟨⟨?_,⟨?_,hp⟩⟩,?_,?_⟩
        · intro y hy; rcases hy with rfl|hy; · omega
          have := hm y hy; omega
        · intro y hy; have := hm y hy; omega
        · intro y hy; rcases hy with rfl|rfl|hy <;> first | omega | exact le_trans (by omega) (hm y hy)
        · rw [hv]; linarith [splitA (x+1) (by omega),splitA x (by omega)]
theorem OMA.solution : type_of% @OMA.S_mo_469808.main := by
  classical
  intro n hn
  obtain ⟨s,hs,H⟩ := grow ((n-2)/2) ((n-2)%2) 3 (by omega) (by decide)
  refine ⟨s.image (List.cons 2), ?_, ?_⟩
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hlen,hp,hm,hv⟩ := H a ha
    refine ⟨by simp; omega,List.Pairwise.cons (fun y hy => by have := hm y hy; omega) hp,?_,?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl|hy; · decide
      have := hm y hy; omega
    · simp only [List.map_cons,List.sum_cons,hv]
      have h := splitA 1 (by decide)
      simpa [angle,b,Real.arctan_one] using h
  · rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h),hs]
