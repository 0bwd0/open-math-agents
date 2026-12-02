import OMAStatements.S_mo_134092
import Mathlib

namespace OMA.S_mo_134092

lemma bit_not (x : Bool) : bit (!x) = 1 - bit x := by
  cases x <;> simp [bit]

lemma key_eq {r : ℕ} (c : Fin r → ℝ) (bb yy : Bool) (aa : Fin r → Bool) :
    (bit yy = bit bb + ∑ j, c j * (bit (aa j) - bit bb)) ↔
      (bit (flip bb yy) = ∑ j, c j * bit (flip bb (aa j))) := by
  cases bb
  · simp [flip, bit]
  · have hs : ∑ j, c j * bit (flip true (aa j)) = - ∑ j, c j * (bit (aa j) - bit true) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : flip true (aa j) = !(aa j) := by simp [flip]
      rw [this, bit_not]; simp [bit]; ring
    have hy : bit (flip true yy) = 1 - bit yy := by
      have : flip true yy = !yy := by simp [flip]
      rw [this, bit_not]
    rw [hs, hy]
    have h1 : bit true = 1 := by simp [bit]
    rw [h1]
    constructor <;> intro h <;> linarith

lemma bit_cases (x : Bool) : bit x = 0 ∨ bit x = 1 := by
  cases x <;> simp [bit]

end OMA.S_mo_134092

open OMA.S_mo_134092 in
theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  intro D r b a y
  constructor
  · rintro ⟨c, hc⟩
    have hc' : ∀ i, bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) := by
      intro i
      exact (key_eq c (b i) (y i) (fun j => a j i)).mp (hc i)
    refine ⟨fun p => decide (∑ j, c j * bit (p j) = 1), c, ?_, ?_⟩
    · intro i
      show decide (∑ j, c j * bit (profile b a i j) = 1) = _
      have h := hc' i
      generalize ∑ j, c j * bit (profile b a i j) = S at h ⊢
      subst h
      cases flip (b i) (y i) <;> simp [bit]
    · rintro p ⟨i, rfl⟩
      show bit (decide (∑ j, c j * bit (profile b a i j) = 1)) = _
      have h := hc' i
      generalize ∑ j, c j * bit (profile b a i j) = S at h ⊢
      subst h
      cases flip (b i) (y i) <;> simp [bit]
  · rintro ⟨t, c, ht, hc⟩
    refine ⟨c, fun i => ?_⟩
    rw [key_eq c (b i) (y i) (fun j => a j i)]
    rw [← ht i]
    exact hc _ ⟨i, rfl⟩
