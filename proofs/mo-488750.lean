import OMAStatements.S_mo_488750
import Mathlib
open Finset

private lemma pow_le_card (n : ℕ) (hn : n ≠ 0) : 2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have h : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
  omega

private lemma avg (N : ℕ) : (∑ k ∈ range N, ((k+1).divisors.card : ℝ)) ≤ N * (1 + Real.log N) := by
  have h (k : ℕ) : (k+1).divisors = ((range (k+1)).filter (fun j => j+1 ∣ k+1)).image (fun j => j+1) := by
    ext d
    simp only [Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true, mem_image, mem_filter, mem_range]
    constructor
    · intro hd
      have hpos := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos k)
      have hle := Nat.le_of_dvd (Nat.succ_pos k) hd
      refine ⟨d-1, ⟨by omega, ?_⟩, by omega⟩
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hd
    · rintro ⟨j, ⟨_, hd⟩, rfl⟩
      exact hd
  have cnt (k : ℕ) (hk : k ∈ range N) : (k+1).divisors.card = ((range N).filter (fun j => j+1 ∣ k+1)).card := by
    rw [h, card_image_of_injective _ (fun a b he => by simpa using he)]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    have hk' := mem_range.mp hk
    constructor
    · rintro ⟨a,b⟩; exact ⟨by omega,b⟩
    · rintro ⟨_,b⟩; have := Nat.le_of_dvd (Nat.succ_pos k) b; exact ⟨by omega,b⟩
  have eqn : (∑ k ∈ range N, (k+1).divisors.card) = ∑ j ∈ range N, N / (j+1) := by
    calc
      _ = ∑ k ∈ range N, ∑ j ∈ (range N).filter (fun j => j+1 ∣ k+1), 1 := by apply sum_congr rfl; intro k hk; simpa using cnt k hk
      _ = ∑ j ∈ range N, ∑ k ∈ (range N).filter (fun k => j+1 ∣ k+1), 1 := by
        apply sum_comm'; intro k j; simp only [mem_filter]; tauto
      _ = _ := by simp [Nat.card_multiples]
  calc
    _ = ∑ j ∈ range N, ((N / (j+1) : ℕ) : ℝ) := by exact_mod_cast eqn
    _ ≤ ∑ j ∈ range N, (N : ℝ) * ((j+1 : ℝ)⁻¹) := by
      apply sum_le_sum; intro j _; rw [← div_eq_mul_inv]; simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := j+1))
    _ = N * (harmonic N : ℝ) := by simp [harmonic, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  let s := (Icc 2 x).filter Nat.Prime
  have hb : (∑ p ∈ s, (2:ℝ)^(p+2).primeFactors.card) ≤ (x+2)*(1+Real.log (x+2)) := by
    calc
      _ ≤ ∑ p ∈ s, ((p+2).divisors.card : ℝ) := by apply sum_le_sum; intro p _; exact_mod_cast pow_le_card (p+2) (by omega)
      _ = ∑ k ∈ s.image (fun p => p+1), ((k+1).divisors.card : ℝ) := by rw [sum_image]; intro a _ b _ he; simpa using he
      _ ≤ ∑ k ∈ range (x+2), ((k+1).divisors.card : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk; obtain ⟨p,hp,rfl⟩ := mem_image.mp hk; have := (mem_Icc.mp (mem_filter.mp hp).1).2; simp only [mem_range]; omega
        · intros; positivity
      _ ≤ _ := by simpa using avg (x+2)
  calc
    _ ≤ ∑ p ∈ s, (2:ℝ)^(p+2).primeFactors.card * Real.sqrt (x+2) * Real.log x := by
      apply sum_le_sum; intro p hp
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.sqrt_le_sqrt; exact_mod_cast Nat.add_le_add_right h2 2
      · apply Real.log_le_log (by exact_mod_cast (by omega : 0 < p)); exact_mod_cast h2
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      · positivity
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
      exact mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
