import OMAStatements.S_mo_473109
import Mathlib

open MvPolynomial

private theorem buildForm {k σ : Type*} [Field k] [Fintype k] (s : Finset σ) :
    ∃ (d : ℕ) (F : MvPolynomial σ k), 0 < d ∧ F.IsHomogeneous d ∧
      ∀ x : σ → k, eval x F = 0 ↔ ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by decide, isHomogeneous_zero σ k 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, F, hd, hF, hv⟩ := ih
    let e := Fintype.card k - 1
    have he : 0 < e := Nat.sub_pos_of_lt Fintype.one_lt_card
    let A := F ^ e
    let B := ((X i : MvPolynomial σ k) ^ d) ^ e
    have hA : A.IsHomogeneous (d*e) := hF.pow e
    have hB : B.IsHomogeneous (d*e) := by simpa [B] using (((isHomogeneous_X k i).pow d).pow e)
    refine ⟨d*e+d*e, A*A+B*B-A*B, by positivity, ((hA.mul hA).add (hB.mul hB)).sub (hA.mul hB), ?_⟩
    intro x
    rw [Finset.forall_mem_insert, ← hv x]
    by_cases h : eval x F = 0 <;> by_cases t : x i = 0
    · simp [A, B, h, t, hd.ne', he.ne']
    · have u := FiniteField.pow_card_sub_one_eq_one ((x i)^d) (pow_ne_zero d t)
      simp [A, B, h, e, he.ne', u, t]
    · have u := FiniteField.pow_card_sub_one_eq_one (eval x F) h
      simp [A, B, h, e, he.ne', u, t, hd.ne']
    · have u := FiniteField.pow_card_sub_one_eq_one (eval x F) h
      have v := FiniteField.pow_card_sub_one_eq_one ((x i)^d) (pow_ne_zero d t)
      simp [A, B, e, u, v, t]

theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  intro k _ _ n hn
  obtain ⟨d, F, hd, hF, h⟩ := buildForm (k := k) (Finset.univ : Finset (Fin (n+1)))
  have hv : ∀ x : Fin (n+1) → k, x ≠ 0 → eval x F ≠ 0 := by
    intro x hx hz
    exact hx (funext fun i => (h x).mp hz i (Finset.mem_univ i))
  refine ⟨d, F, hd, ?_, hF, hv, ?_⟩
  · intro hz
    have h1 : (fun _ : Fin (n+1) => (1:k)) ≠ 0 := fun h' => one_ne_zero (congrFun h' 0)
    exact hv _ h1 (hz ▸ map_zero _)
  · intro L hL
    have hne : L ≠ ⊥ := by
      intro hh
      have hz := (Submodule.finrank_eq_zero.mpr hh)
      omega
    obtain ⟨x, hx, hx'⟩ := L.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx, hv x hx'⟩
