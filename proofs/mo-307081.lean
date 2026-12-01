import OMAStatements.S_mo_307081
import Mathlib
open OMA.S_mo_307081
open Polynomial hiding coeff

theorem OMA.solution : type_of% @OMA.S_mo_307081.main := by
  classical
  intro p n hp ho X Y hX hY cX cY hne
  have logs {x y : ℂ} (hx : x ^ p = 1) (hy : y ^ p = 1) (h : Complex.log x = Complex.log y) : x = y := by
    have nz {z : ℂ} (hz : z ^ p = 1) : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hp.ne_zero] at hz
    simpa [Complex.exp_log (nz hx), Complex.exp_log (nz hy)] using congrArg Complex.exp h
  have ex : ∃ j, j < 2*n ∧ coeff X Y j ≠ 0 := by
    by_contra! h
    have hm (j : ℕ) (hj : j < 2*n) : ∑ x ∈ X, Complex.log x ^ j = ∑ y ∈ Y, Complex.log y ^ j := by
      have hh := h j hj
      simpa [coeff, div_eq_zero_iff, sub_eq_zero, Nat.factorial_ne_zero] using hh
    obtain ⟨a, ha, hay⟩ : ∃ a ∈ X, a ∉ Y := by
      by_contra! hs
      exact hne (Finset.eq_of_subset_of_card_le hs (by omega))
    let S := (X ∪ Y).erase a
    let Q : ℂ[X] := ∏ b ∈ S, (Polynomial.X - C (Complex.log b))
    have hd : Q.natDegree < 2*n := by
      have hle : Q.natDegree ≤ S.card := by
        calc Q.natDegree ≤ ∑ b ∈ S, (Polynomial.X - C (Complex.log b)).natDegree := Polynomial.natDegree_prod_le ..
             _ = S.card := by simp
      have hu := Finset.card_union_le X Y
      have ham : a ∈ X ∪ Y := Finset.mem_union_left _ ha
      have he := Finset.card_erase_add_one ham
      dsimp [S] at hle
      omega
    have heval (z : ℂ) : Q.eval z = ∑ j ∈ Finset.range (Q.natDegree+1), Q.coeff j * z ^ j := by
      rw [Polynomial.eval_eq_sum_range]
    have eqs : ∑ x ∈ X, Q.eval (Complex.log x) = ∑ y ∈ Y, Q.eval (Complex.log y) := by
      simp_rw [heval]
      rw [Finset.sum_comm, Finset.sum_comm (s := Y)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [← Finset.mul_sum, ← Finset.mul_sum, hm j (by omega)]
    have hzero (b : ℂ) (hb : b ∈ S) : Q.eval (Complex.log b) = 0 := by
      simp [Q, Polynomial.eval_prod, Finset.prod_eq_zero hb]
    have haQ : Q.eval (Complex.log a) ≠ 0 := by
      simp only [Q, Polynomial.eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
      intro b hb
      obtain ⟨hba, hu⟩ := Finset.mem_erase.mp hb
      have hbp := (Finset.mem_union.mp hu).elim (hX b) (hY b)
      exact sub_ne_zero.mpr (fun hh => hba (logs hbp (hX a ha) hh.symm))
    rw [Finset.sum_eq_single a, Finset.sum_eq_zero (fun b hb => hzero b (Finset.mem_erase.mpr ⟨fun e => hay (e ▸ hb), Finset.mem_union_right _ hb⟩))] at eqs
    · exact haQ eqs
    · intro b hb hba
      exact hzero b (Finset.mem_erase.mpr ⟨hba, Finset.mem_union_left _ hb⟩)
    · simp [ha]
  let k := Nat.find ex
  have hk := Nat.find_spec ex
  refine ⟨k, ?_, hk.1, hk.2, ?_⟩
  · have h0 : coeff X Y 0 = 0 := by simp [coeff, cX, cY]
    exact Nat.pos_of_ne_zero (fun he => hk.2 (show coeff X Y k = 0 by rw [he, h0]))
  · intro j hj
    by_contra hn
    exact Nat.find_min ex hj ⟨lt_trans hj hk.1, hn⟩
