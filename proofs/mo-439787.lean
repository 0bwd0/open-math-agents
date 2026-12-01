import OMAStatements.S_mo_439787
import Mathlib
open OMA.S_mo_439787
namespace CExample
private def z : Fin 10 → Fin 4 → ℤ := ![![1,1,1,1], ![1,-1,-1,-1], ![-1,1,1,1], ![-1,-1,-1,-1], ![0,4,0,0], ![0,-4,0,0], ![0,0,4,0], ![0,0,-4,0], ![0,0,0,4], ![0,0,0,-4]]
private def p (i : Fin 10) (k : Fin 4) : ℝ := z i k
private def w : Fin 10 → Fin 4 → ℤ := ![![10,1,1,1], ![10,-1,-1,-1], ![-10,1,1,1], ![-10,-1,-1,-1], ![0,1,0,0], ![0,-1,0,0], ![0,0,1,0], ![0,0,-1,0], ![0,0,0,1], ![0,0,0,-1]]
private def s (v : Fin 4 → ℤ) (i : Fin 10) := ∑ k, v k * z i k
private theorem sc (v : Fin 4 → ℤ) (i : Fin 10) : score (fun k => (v k : ℝ)) (p i) = (s v i : ℝ) := by simp [score,p,s]
private theorem verts : Vertices p := by
  have h : ∀ i j : Fin 10, j ≠ i → s (w i) j < s (w i) i := by decide
  have hr (i j : Fin 10) (hn : j ≠ i) : score (fun k => (w i k : ℝ)) (p j) < score (fun k => (w i k : ℝ)) (p i) := by simpa only [sc, Int.cast_lt] using h i j hn
  refine ⟨?_, fun i => ⟨_,hr i⟩⟩
  intro i j hij
  by_contra hn
  have hh := hr j i hn
  rw [hij] at hh
  exact lt_irrefl _ hh
private theorem negPair (i j : Fin 10) (h : ∀ k, z j k = - z i k) : p j = -p i := by
  funext k; change (z j k : ℝ) = -(z i k : ℝ); exact_mod_cast h k
private theorem cent : Centered p := by
  have h : ∀ i, ∃ j, ∀ k, z j k = - z i k := by decide
  intro i; obtain ⟨j,hj⟩ := h i; exact ⟨j,negPair i j hj⟩
private def fw : Fin 10 → Fin 4 → ℤ := ![![1,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![9,3,0,0],![11,-3,2,2],![9,0,3,0],![11,2,-3,2],![9,0,0,3],![11,2,2,-3]]
private def bw : Fin 10 → Fin 4 → ℤ := ![![1,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![11,3,-2,-2],![9,-3,0,0],![11,-2,3,-2],![9,0,-3,0],![11,-2,-2,3],![9,0,0,-3]]
private def wit (i j : Fin 10) := if i = 0 then fw j else bw j
private def calc4 (v : Fin 4 → ℝ) (a b c d : ℤ) := v 0 * a + (v 1 * b + (v 2 * c + (v 3 * d + 0)))
private theorem calcscore (v : Fin 4 → ℝ) (i : Fin 10) : score v (p i) = calc4 v (z i 0) (z i 1) (z i 2) (z i 3) := by simp only [score,Fin.sum_univ_succ]; rfl
private theorem notEdge (i j : Fin 10) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) : ¬ Edge p i j := by
  rintro ⟨_,v,he,h⟩
  have h0 : score v (p 0) = calc4 v 1 1 1 1 := calcscore v 0
  have h1 : score v (p 1) = calc4 v 1 (-1) (-1) (-1) := calcscore v 1
  have h2 : score v (p 2) = calc4 v (-1) 1 1 1 := calcscore v 2
  have h3 : score v (p 3) = calc4 v (-1) (-1) (-1) (-1) := calcscore v 3
  have a : score v (p 4) = calc4 v 0 4 0 0 := calcscore v 4
  have b : score v (p 5) = calc4 v 0 (-4) 0 0 := calcscore v 5
  have c : score v (p 6) = calc4 v 0 0 4 0 := calcscore v 6
  have d : score v (p 7) = calc4 v 0 0 (-4) 0 := calcscore v 7
  have e : score v (p 8) = calc4 v 0 0 0 4 := calcscore v 8
  have g : score v (p 9) = calc4 v 0 0 0 (-4) := calcscore v 9
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    have h4 := h 4 (by decide) (by decide) <;> have h5 := h 5 (by decide) (by decide) <;>
    have h6 := h 6 (by decide) (by decide) <;> have h7 := h 7 (by decide) (by decide) <;>
    have h8 := h 8 (by decide) (by decide) <;> have h9 := h 9 (by decide) (by decide) <;>
    norm_num [h0,h1,h2,h3,a,b,c,d,e,g,calc4] at he h4 h5 h6 h7 h8 h9 <;> linarith
private theorem row (i j : Fin 10) (hi : i = 0 ∨ i = 1) : Edge p i j ↔ i ≠ j ∧ j ≠ 2 ∧ j ≠ 3 := by
  constructor
  · intro h; exact ⟨h.1,fun e => notEdge i j hi (.inl e) h,fun e => notEdge i j hi (.inr e) h⟩
  · rintro ⟨hn,h2,h3⟩
    have cert : ∀ a b, (a = 0 ∨ a = 1) → a ≠ b → b ≠ 2 → b ≠ 3 → s (wit a b) a = s (wit a b) b ∧ ∀ k, k ≠ a → k ≠ b → s (wit a b) k < s (wit a b) a := by decide
    obtain ⟨he,h⟩ := cert i j hi hn h2 h3
    refine ⟨hn, fun k => (wit i j k : ℝ),?_,?_⟩
    · simpa only [sc,Int.cast_inj] using he
    · intro k hk hl; simpa only [sc,Int.cast_lt] using h k hk hl
private theorem symmE (i j : Fin 10) : Edge p i j ↔ Edge p j i := by
  suffices h : ∀ a b, Edge p a b → Edge p b a from ⟨h i j,h j i⟩
  rintro a b ⟨hn,v,he,h⟩
  exact ⟨Ne.symm hn,v,he.symm,fun k ha hb => he ▸ h k hb ha⟩
private def f := Equiv.swap (0 : Fin 10) 1
private theorem aut (i j : Fin 10) : Edge p i j ↔ Edge p (f i) (f j) := by
  have first (a b : Fin 10) (ha : a = 0 ∨ a = 1) : Edge p a b ↔ Edge p (f a) (f b) := by
    rcases ha with rfl|rfl <;> fin_cases b <;> rw [row _ _ (by decide), row _ _ (by decide)] <;> decide
  by_cases hi : i = 0 ∨ i = 1
  · exact first i j hi
  by_cases hj : j = 0 ∨ j = 1
  · exact (symmE i j).trans ((first j i hj).trans (symmE _ _))
  push_neg at hi hj
  simp [f,Equiv.swap_apply_of_ne_of_ne,hi.1,hi.2,hj.1,hj.2]
end CExample
open CExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439787.main) := by
  intro h
  have hh := h 10 4 4 (by decide) (by decide) (by decide) p p verts verts cent cent f aut 0 3 (negPair 0 3 (by decide))
  have hz := congrFun hh 1
  change ((-1 : ℤ) : ℝ) = -((-1 : ℤ) : ℝ) at hz
  norm_num at hz
