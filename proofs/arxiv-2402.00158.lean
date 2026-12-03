import OMAStatements.S_arxiv_2402_00158
import Mathlib

open OMA.S_arxiv_2402_00158 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro heven
    have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hf1 : φ₃ ^ 2 ∈ Ieven n := Ideal.subset_span (by simp)
    have hf2 : φ₂ n ^ 2 ∈ Ieven n := Ideal.subset_span (by simp)
    have hf3 : φ₁ n * φ₂ n * φ₃ ∈ Ieven n := Ideal.subset_span (by simp)
    constructor
    · have heq : y ^ (2 * n + 2) =
          y ^ 2 * φ₂ n ^ 2 - (x ^ (2 * n - 2) - 2 * x ^ (n - 2) * y ^ n) * φ₃ ^ 2 := by
        unfold φ₂ φ₃
        have h1 : x ^ (2 * n - 2) * x ^ 2 = x ^ (2 * n) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h2 : x ^ (n - 2) * x ^ 2 = x ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hn2]
        have h3 : y ^ (2 * n + 2) = y ^ 2 * y ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        have h4 : y ^ n * y ^ n = y ^ (2 * n) := by rw [← pow_add, two_mul]
        have h5 : x ^ n * x ^ n = x ^ (2 * n) := by rw [← pow_add, two_mul]
        rw [h3]
        calc y ^ 2 * y ^ (2 * n)
            = y ^ 2 * (x ^ n - y ^ n) ^ 2 - (x ^ (2 * n) - 2 * x ^ n * y ^ n) * y ^ 2 := by
              rw [sub_sq, h5, h4]; ring
          _ = y ^ 2 * (x ^ n - y ^ n) ^ 2 -
              (x ^ (2 * n - 2) * x ^ 2 - 2 * (x ^ (n - 2) * x ^ 2) * y ^ n) * y ^ 2 := by
              rw [h1, h2]
          _ = y ^ 2 * (x ^ n - y ^ n) ^ 2 -
              (x ^ (2 * n - 2) - 2 * x ^ (n - 2) * y ^ n) * (x * y) ^ 2 := by ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf2) (Ideal.mul_mem_left _ _ hf1)
    · have heq : x * y ^ (2 * n + 1) =
          C (1 / 2 : ℂ) * (x * y * φ₂ n ^ 2 - (φ₁ n * φ₂ n * φ₃) +
            2 * x ^ (n - 1) * y ^ (n - 1) * φ₃ ^ 2) := by
        unfold φ₁ φ₂ φ₃
        have hx1 : x ^ (n - 1) * x = x ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have hy1 : y ^ (n - 1) * y = y ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have hy2 : y ^ (2 * n + 1) = y * (y ^ n) ^ 2 := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
        have hC2 : C (1 / 2 : ℂ) * 2 = 1 := by
          rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 by simp, ← map_mul]; norm_num
        rw [hy2]
        calc x * (y * (y ^ n) ^ 2)
            = C (1 / 2 : ℂ) * (2 * (x * y * (y ^ n) ^ 2)) := by
              rw [← mul_assoc, hC2, one_mul]
          _ = C (1 / 2 : ℂ) * (x * y * (x ^ n - y ^ n) ^ 2 - (x ^ n + y ^ n) * (x ^ n - y ^ n) * (x * y) +
              2 * ((x ^ (n - 1) * x) * (y ^ (n - 1) * y) * (x * y))) := by
              rw [hx1, hy1]; ring
          _ = C (1 / 2 : ℂ) * (x * y * (x ^ n - y ^ n) ^ 2 - (x ^ n + y ^ n) * (x ^ n - y ^ n) * (x * y) +
              2 * x ^ (n - 1) * y ^ (n - 1) * (x * y) ^ 2) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ hf2) hf3) (Ideal.mul_mem_left _ _ hf1))
  · intro _
    have hg1 : φ₃ ^ 2 ∈ Iodd n := Ideal.subset_span (by simp)
    have hg2 : φ₁ n * φ₂ n ∈ Iodd n := Ideal.subset_span (by simp)
    have hg3 : φ₂ n ^ 2 * φ₃ ∈ Iodd n := Ideal.subset_span (by simp)
    constructor
    · have heq : y ^ (2 * n + 2) = x ^ (2 * n - 2) * φ₃ ^ 2 - y ^ 2 * (φ₁ n * φ₂ n) := by
        unfold φ₁ φ₂ φ₃
        have h1 : x ^ (2 * n - 2) * x ^ 2 = x ^ (2 * n) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h3 : y ^ (2 * n + 2) = y ^ 2 * y ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        have h4 : y ^ n * y ^ n = y ^ (2 * n) := by rw [← pow_add, two_mul]
        have h5 : x ^ n * x ^ n = x ^ (2 * n) := by rw [← pow_add, two_mul]
        rw [h3]
        calc y ^ 2 * y ^ (2 * n)
            = x ^ (2 * n) * y ^ 2 - y ^ 2 * ((x ^ n + y ^ n) * (x ^ n - y ^ n)) := by
              rw [← h5, ← h4]; ring
          _ = (x ^ (2 * n - 2) * x ^ 2) * y ^ 2 - y ^ 2 * ((x ^ n + y ^ n) * (x ^ n - y ^ n)) := by
              rw [h1]
          _ = x ^ (2 * n - 2) * (x * y) ^ 2 - y ^ 2 * ((x ^ n + y ^ n) * (x ^ n - y ^ n)) := by
              ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg1) (Ideal.mul_mem_left _ _ hg2)
    · have heq : x * y ^ (2 * n + 1) =
          C (1 / 2 : ℂ) * ((φ₂ n ^ 2 * φ₃) + 2 * x ^ (n - 1) * y ^ (n - 1) * φ₃ ^ 2 -
            x * y * (φ₁ n * φ₂ n)) := by
        unfold φ₁ φ₂ φ₃
        have hx1 : x ^ (n - 1) * x = x ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have hy1 : y ^ (n - 1) * y = y ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have hy2 : y ^ (2 * n + 1) = y * (y ^ n) ^ 2 := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
        have hC2 : C (1 / 2 : ℂ) * 2 = 1 := by
          rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 by simp, ← map_mul]; norm_num
        rw [hy2]
        calc x * (y * (y ^ n) ^ 2)
            = C (1 / 2 : ℂ) * (2 * (x * y * (y ^ n) ^ 2)) := by
              rw [← mul_assoc, hC2, one_mul]
          _ = C (1 / 2 : ℂ) * ((x ^ n - y ^ n) ^ 2 * (x * y) +
              2 * ((x ^ (n - 1) * x) * (y ^ (n - 1) * y) * (x * y)) -
              x * y * ((x ^ n + y ^ n) * (x ^ n - y ^ n))) := by
              rw [hx1, hy1]; ring
          _ = C (1 / 2 : ℂ) * ((x ^ n - y ^ n) ^ 2 * (x * y) +
              2 * x ^ (n - 1) * y ^ (n - 1) * (x * y) ^ 2 -
              x * y * ((x ^ n + y ^ n) * (x ^ n - y ^ n))) := by ring
      rw [heq]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.add_mem _ hg3
        (Ideal.mul_mem_left _ _ hg1)) (Ideal.mul_mem_left _ _ hg2))
  · let A : Finset (ℕ × ℕ) := ({0} : Finset ℕ) ×ˢ Finset.range (2 * n + 2)
    let B : Finset (ℕ × ℕ) := ({1} : Finset ℕ) ×ˢ Finset.range (2 * n + 1)
    let D : Finset (ℕ × ℕ) := Finset.Ico 2 (2 * n) ×ˢ Finset.range 2
    have hset : standardMonomials n = ((A ∪ B ∪ D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      ext ⟨a, b⟩
      simp only [standardMonomials, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
        A, B, D, Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Set.ncard_coe_finset]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_product, Finset.mem_singleton] at hpA hpB
      omega
    have hABD : Disjoint (A ∪ B) D := by
      rw [Finset.disjoint_left]
      intro p hpAB hpD
      simp only [A, B, D, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_Ico] at hpAB hpD
      omega
    rw [Finset.card_union_of_disjoint hABD, Finset.card_union_of_disjoint hAB]
    simp only [A, B, D, Finset.card_product, Finset.card_singleton, Finset.card_range,
      Nat.card_Ico]
    omega
