import OMAStatements.S_oeis_a234316
import Mathlib
open OMA.S_oeis_a234316
private theorem rowmem {n q : ℕ} : q ∈ row n ↔ (n ≤ q ∧ q ≤ 2*n) ∧ q.Prime ∧ (2*n-q).Prime := by simp [row,large]
private theorem memberMax {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : p+q=2*n) : max p q ∈ row n := by
  rw [rowmem]
  rcases le_total p q with h|h
  · rw [max_eq_right h, show 2*n-q=p by omega]; exact ⟨⟨by omega,by omega⟩,hq,hp⟩
  · rw [max_eq_left h, show 2*n-p=q by omega]; exact ⟨⟨by omega,by omega⟩,hp,hq⟩
private theorem headBound {l : List ℕ} (h : l ≠ []) (hs : l.Pairwise (· ≥ ·)) {x : ℕ} (hx : x ∈ l) : x ≤ l.head h := by
  cases l with
  | nil => contradiction
  | cons a t =>
    rcases List.mem_cons.mp hx with he | ht
    · exact le_of_eq he
    · exact (List.pairwise_cons.mp hs).1 _ ht

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  constructor
  · intro n hn
    constructor
    · intro h
      obtain ⟨⟨_,hb⟩,hp,hq⟩ := rowmem.mp (List.head_mem h)
      refine ⟨⟨hp,2*n-(row n).head h,hq,by omega⟩, ?_⟩
      intro r hr
      obtain ⟨hr,p,hp,hs⟩ := hr
      exact le_trans (le_max_left r p) (headBound h (Finset.pairwise_sort (large n) (· ≥ ·)) (memberMax hr hp hs))
    · unfold row A045917
      rw [Finset.length_sort]
      apply Finset.card_bij (fun q _ => 2*n-q)
      · intro q h
        simp [large] at h
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega,h.2.2,by rw [show 2*n-(2*n-q)=q by omega]; exact h.2.1⟩
      · intro a ha b hb he
        simp [large] at ha hb
        omega
      · intro p hp
        simp at hp
        refine ⟨2*n-p, ?_, by omega⟩
        simp only [large, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega,by omega⟩,hp.2.2,by rw [show 2*n-(2*n-p)=p by omega]; exact hp.2.1⟩
  · intro g n hn
    obtain ⟨p,q,hp,hq,hs⟩ := g n hn
    exact List.length_pos_of_mem (memberMax hp hq hs)
