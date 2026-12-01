import OMAStatements.S_mo_90540
import Mathlib
namespace OMA.S_mo_90540
private def A : List (List ℕ) → ℕ → ℕ → Prop
  | [], n, _ => n = 0
  | r :: t, n, k => A t n k ∨ ∃ z ∈ r, k ≤ z ∧ ∃ m, n = m+1 ∧ A t m (z+1)
private def Good : List (List ℕ) → ℕ → Prop
  | [], _ => True
  | r :: t, k => ∃ a l, r = a :: l ∧ k ≤ a ∧ r.Pairwise (· ≤ ·) ∧ Good t (a+1)
private theorem weakenG {t k j} (h : Good t k) (hj : j ≤ k) : Good t j := by
  cases t with
  | nil => trivial
  | cons r t => obtain ⟨a,l,e,u,v,w⟩ := h; exact ⟨a,l,e,hj.trans u,v,w⟩
private theorem full {t k} (h : Good t k) : A t t.length k := by
  induction t generalizing k with
  | nil => rfl
  | cons r t ih => obtain ⟨a,l,rfl,u,v,w⟩ := h; exact Or.inr ⟨a,by simp,u,_,rfl,ih w⟩
private theorem bumpFacts (r : List ℕ) (x : ℕ) (hr : r.Pairwise (· ≤ ·)) :
    (bump x r).1.Pairwise (· ≤ ·) ∧
    (∀ z ∈ (bump x r).1, z = x ∨ z ∈ r) ∧
    (∀ y, (bump x r).2 = some y → x < y ∧ y ∈ r ∧ ∀ z ∈ (bump x r).1, z ≤ x ∨ y ≤ z) := by
  induction r with
  | nil => simp [bump]
  | cons a r ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hr
    obtain ⟨hs,hm,hb⟩ := ih ht
    by_cases h : x < a
    · simp only [bump, if_pos h, List.pairwise_cons, List.mem_cons, Option.some.injEq]
      exact ⟨⟨fun z hz => (le_of_lt h).trans (ha z hz),ht⟩,fun z hz => hz.imp_right Or.inr,
        fun y hy => by subst y; exact ⟨h,Or.inl rfl,fun z hz => hz.elim (fun e => Or.inl e.le) (fun e => Or.inr (ha z e))⟩⟩
    · simp only [bump, if_neg h, List.pairwise_cons, List.mem_cons]
      refine ⟨⟨?_,hs⟩,?_,?_⟩
      · intro z hz; rcases hm z hz with rfl | hz; exact le_of_not_gt h; exact ha z hz
      · intro z hz; rcases hz with rfl | hz; exact Or.inr (Or.inl rfl); exact (hm z hz).imp_right Or.inr
      · intro y hy; obtain ⟨u,v,w⟩ := hb y hy; exact ⟨u,Or.inr v,fun z hz => hz.elim (fun e => Or.inl (e ▸ le_of_not_gt h)) (w z)⟩
private theorem goodIns {t k x} (h : Good t k) (hx : k ≤ x) : Good (insertRow t x) k := by
  induction t generalizing k x with
  | nil => exact ⟨x,[],rfl,hx,by simp,trivial⟩
  | cons r t ih =>
    obtain ⟨a,l,rfl,ha,hs,hg⟩ := h
    by_cases u : x < a
    · have hb := (bumpFacts (a::l) x hs).1
      simp only [insertRow,bump,if_pos u]
      exact ⟨x,l,rfl,hx,(by simpa [bump,u] using hb),ih (weakenG hg (by omega)) (by omega)⟩
    · cases e : bump x l with | mk s b =>
       have hs' := (bumpFacts (a::l) x hs).1
       simp only [bump,if_neg u,e] at hs' ⊢
       cases b with
       | none => simpa [insertRow,bump,u,e,Good] using (show Good ((a::s)::t) k from ⟨a,s,rfl,ha,hs',hg⟩)
       | some y =>
         have hy := ((bumpFacts l x (List.pairwise_cons.mp hs).2).2.2 y (by simp [e])).1
         simpa [insertRow,bump,u,e,Good] using (show Good ((a::s)::insertRow t y) k from ⟨a,s,rfl,ha,hs',ih hg (by omega)⟩)
private theorem liftA {t k x n} (g : Good t 0) (h : A (insertRow t x) n k) :
    A t n k ∨ k ≤ x ∧ ∃ m, n = m+1 ∧ A t m (x+1) := by
  induction t generalizing k x n with
  | nil => simpa [insertRow,A] using h
  | cons r t ih =>
    obtain ⟨a,l,he,ha,hs,hg⟩ := g
    have gt := weakenG hg (Nat.zero_le _)
    obtain ⟨_,hm,hb⟩ := bumpFacts r x hs
    cases e : bump x r with | mk s b =>
      simp only [e] at hm hb
      cases b with
      | none =>
        simp only [insertRow,e,A] at h
        rcases h with h | ⟨z,hz,kz,m,rfl,ht⟩
        · exact Or.inl (Or.inl h)
        · rcases hm z hz with rfl | hz
          · exact Or.inr ⟨kz,m,rfl,Or.inl ht⟩
          · exact Or.inl (Or.inr ⟨z,hz,kz,m,rfl,ht⟩)
      | some y =>
        obtain ⟨xy,yr,gap⟩ := hb y rfl
        simp only [insertRow,e,A] at h
        rcases h with h | ⟨z,hz,kz,m,rfl,ht⟩
        · rcases ih gt h with h | ⟨ky,m,rfl,ht⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨y,yr,ky,m,rfl,ht⟩)
        · rcases ih gt ht with ht | ⟨zy,j,rfl,hj⟩
          · rcases hm z hz with rfl | hz
            · exact Or.inr ⟨kz,m,rfl,Or.inl ht⟩
            · exact Or.inl (Or.inr ⟨z,hz,kz,m,rfl,ht⟩)
          · have hz' := gap z hz
            exact Or.inr ⟨by omega,_,rfl,Or.inr ⟨y,yr,by omega,j,rfl,hj⟩⟩
private theorem invariant (w : List ℕ) : let t := w.foldl insertRow []; Good t 0 ∧ ∀ n k, A t n k → ∃ d : List ℕ, d.Sublist w ∧ d.Pairwise (· > ·) ∧ d.length = n ∧ ∀ z ∈ d, k ≤ z := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨trivial,fun n k h => ⟨[],.refl _,.nil,Eq.symm h,by simp⟩⟩
  | append_singleton w x ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨g,f⟩ := ih
    refine ⟨goodIns g (Nat.zero_le _),?_⟩
    intro n k h
    rcases liftA g h with h | ⟨kx,m,rfl,hm⟩
    · obtain ⟨d,hd,p,len,b⟩ := f n k h; exact ⟨d,hd.trans (List.sublist_append_left ..),p,len,b⟩
    · obtain ⟨d,hd,p,len,b⟩ := f m (x+1) hm
      refine ⟨d++[x],hd.append (.refl _),List.pairwise_append.mpr ⟨p,by simp,?_⟩,by simp [len],?_⟩
      · simpa using b
      · intro z hz; simp only [List.mem_append,List.mem_singleton] at hz; rcases hz with hz | rfl; have := b z hz; omega; exact kx
end OMA.S_mo_90540
open OMA.S_mo_90540 in
theorem OMA.solution : type_of% @OMA.S_mo_90540.main := by
  intro w
  obtain ⟨g,f⟩ := invariant w
  obtain ⟨d,hd,p,h,_⟩ := f _ _ (full g)
  exact ⟨d,hd,p,h⟩
