import OMAStatements.S_oeis_a108764
import Mathlib

open OMA.S_oeis_a108764 in
theorem OMA.S_oeis_a108764.enc_aux (r : ℕ × ℕ) (p : ℕ) (hv : validNumerator r p)
    (hmin : ∀ m < p, ¬ validNumerator r m) : encode r = p * partner r p := by
  have hs : sInf {p : ℕ | validNumerator r p} = p := by
    apply le_antisymm (Nat.sInf_le hv)
    exact le_csInf ⟨p, hv⟩ (fun m hm => not_lt.1 fun h => hmin m h hm)
  have hp0 : p ≠ 0 := by
    intro h; subst h; exact Nat.not_prime_zero hv.1
  unfold encode
  simp only [hs, hp0, if_false]

open OMA.S_oeis_a108764 in
theorem OMA.S_oeis_a108764.hP : positivePairs = [(1, 1), (2, 1), (3, 2), (3, 1), (4, 3), (5, 2), (5, 3), (4, 1), (5, 4), (7, 3), (8, 5), (7, 2), (7, 5), (8, 3), (7, 4), (5, 1)] := by decide

open OMA.S_oeis_a108764 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro h
  have hall : ∀ r ∈ positivePairs, (decide (encode r ∈ semiprimes)) = true := by
    intro r hr
    rw [OMA.S_oeis_a108764.hP] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [OMA.S_oeis_a108764.enc_aux _ 2 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(2, 2), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 5 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(5, 2), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 5 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(5, 3), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 11 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(11, 3), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 3 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(3, 2), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 19 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(19, 7), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 19 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(19, 11), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 11 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(11, 2), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 29 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(29, 23), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 13 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(13, 5), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 31 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(31, 19), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 13 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(13, 3), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 41 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(41, 29), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 7 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(7, 2), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 13 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(13, 7), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
    · rw [OMA.S_oeis_a108764.enc_aux _ 19 (by decide) (by decide), decide_eq_true_eq]
      exact Finset.mem_image.2 ⟨(19, 3), Finset.mem_product.2 ⟨by simp [supersingularPrimes], by simp [supersingularPrimes]⟩, by decide⟩
  rw [List.filter_eq_self.2 hall, OMA.S_oeis_a108764.hP] at h
  simp at h
