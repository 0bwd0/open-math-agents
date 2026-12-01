import OMAStatements.S_mo_360297
import Mathlib
open OMA.S_mo_360297
namespace LocalWalsh
private def f (x : Cube 4) : Bool := decide (x.val = 0)
private def g (x : Cube 4) : Bool := decide (x.val < 3)
private def flip (a x : Cube 4) : Bool := if x = a then !(f x) else f x
private theorem wf : W f = 44/16 := by
  have e : (∑ x, |walshSum f x|) = 44 := by decide
  norm_num [W, e]
private theorem wg : W g = 52/16 := by
  have e : (∑ x, |walshSum g x|) = 52 := by decide
  norm_num [W, e]
private theorem localBound (h : Cube 4 → Bool) (d : (differences f h).card ≤ 1) : W h ≤ W f := by
  obtain ⟨a,ha⟩ := Finset.card_le_one_iff_subset_singleton.mp d
  by_cases he : f a = h a
  · have eq : f = h := by
      funext x
      by_contra hn
      have hx : x ∈ differences f h := by simpa [differences] using hn
      have := Finset.mem_singleton.mp (ha hx)
      subst x
      contradiction
    rw [eq]
  · have eq : h = flip a := by
      funext x
      by_cases hx : x = a
      · subst x
        simp only [flip, if_pos rfl]
        cases e : f a <;> cases k : h a <;> simp_all
      · simp only [flip, if_neg hx]
        by_contra hn
        have hm : x ∈ differences f h := by simpa [differences] using Ne.symm hn
        exact hx (Finset.mem_singleton.mp (ha hm))
    have bound : ∀ b : Cube 4, (∑ x, |walshSum (flip b) x|) ≤ 44 := by decide
    rw [eq,wf,W]
    have hb : ((∑ x, |walshSum (flip a) x| : ℤ) : ℝ) ≤ 44 := by exact_mod_cast bound a
    norm_num at * <;> linarith
end LocalWalsh
open LocalWalsh
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  rintro ⟨c,hc,h⟩
  have better : ∃ k : Cube 4 → Bool, W f < W k := ⟨g, by rw [wf,wg]; norm_num⟩
  have root : Real.sqrt ((2:ℝ)^4) = 4 := by norm_num
  obtain ⟨k,hd,hk⟩ := h 4 (by decide) f better (11/16) (1/16) (by rw [wf,root]; norm_num) (by norm_num) (by norm_num)
  norm_num at hd
  have d : (differences f k).card ≤ 1 := by exact_mod_cast hd
  have := localBound k d
  rw [root] at hk
  linarith
