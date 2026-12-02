import OMAStatements.S_mo_412168
import Mathlib
namespace OMA.P412168

noncomputable def T (w : ℂ) (k : ℕ) (E : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range 3, w ^ (2 * j * k) * E j) / 3

lemma alg (w : ℂ) (h : w ^ 2 + w + 1 = 0) (A B : ℕ → ℂ) :
    T w 0 (fun j => A j * B j) = T w 0 A * T w 0 B + T w 2 A * T w 1 B + T w 1 A * T w 2 B ∧
    T w 1 (fun j => A j * B j) = T w 1 A * T w 0 B + T w 0 A * T w 1 B + T w 2 A * T w 2 B ∧
    T w 2 (fun j => A j * B j) = T w 2 A * T w 0 B + T w 1 A * T w 1 B + T w 0 A * T w 2 B := by
  simp only [T, Finset.sum_range_succ, Finset.sum_range_zero]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-A 0*B 1/9 - A 0*B 2/9 - A 1*B 0/9 + 2*A 1*B 1/9 - A 1*B 2/9 - A 2*B 0/9 - A 2*B 1/9 - 2*A 2*B 2*w^10/9 + 2*A 2*B 2*w^9/9 + 2*A 2*B 2/9 + w^8*(-A 1*B 2/9 - A 2*B 1/9) + w^7*(A 1*B 2/9 + A 2*B 1/9 - 2*A 2*B 2/9) + w^6*(-A 0*B 2/9 - A 1*B 2/9 - A 2*B 0/9 - A 2*B 1/9 + 2*A 2*B 2/9) + w^5*(A 0*B 2/9 + A 2*B 0/9) + w^4*(-2*A 1*B 1/9 + A 1*B 2/9 + A 2*B 1/9 - 2*A 2*B 2/9) + w^3*(-A 0*B 2/9 + 2*A 1*B 1/9 - A 1*B 2/9 - A 2*B 0/9 - A 2*B 1/9 + 2*A 2*B 2/9) + w^2*(-A 0*B 1/9 - A 1*B 0/9) + w*(A 0*B 1/9 + A 0*B 2/9 + A 1*B 0/9 - 2*A 1*B 1/9 + A 1*B 2/9 + A 2*B 0/9 + A 2*B 1/9 - 2*A 2*B 2/9)) * h
  · linear_combination (-A 0*B 1/9 - A 0*B 2/9 - A 1*B 0/9 - A 2*B 0/9 - A 2*B 2*w^14/9 + A 2*B 2*w^13/9 - A 2*B 2*w^11/9 - A 2*B 2*w^8/9 + w^10*(-A 1*B 2/9 - A 2*B 1/9 + A 2*B 2/9) + w^9*(A 1*B 2/9 + A 2*B 1/9) + w^7*(-A 1*B 2/9 - A 2*B 1/9 + A 2*B 2/9) + w^6*(-A 0*B 2/9 - A 1*B 1/9 + A 1*B 2/9 - A 2*B 0/9 + A 2*B 1/9) + w^5*(A 0*B 2/9 + A 1*B 1/9 + A 2*B 0/9 - A 2*B 2/9) + w^4*(-A 1*B 2/9 - A 2*B 1/9 + A 2*B 2/9) + w^3*(-A 0*B 2/9 - A 1*B 1/9 + A 1*B 2/9 - A 2*B 0/9 + A 2*B 1/9) + w^2*(-A 0*B 1/9 - A 1*B 0/9 + A 1*B 1/9 - A 1*B 2/9 - A 2*B 1/9) + w*(A 0*B 1/9 + A 0*B 2/9 + A 1*B 0/9 + A 2*B 0/9)) * h
  · linear_combination (-A 0*B 1/9 - A 0*B 2/9 - A 1*B 0/9 - A 2*B 0/9 + w^6*(-A 0*B 2/9 - A 1*B 2/9 - A 2*B 0/9 - A 2*B 1/9) + w^5*(A 0*B 2/9 + A 1*B 2/9 + A 2*B 0/9 + A 2*B 1/9) + w^4*(-A 1*B 2/9 - A 2*B 1/9) + w^3*(-A 0*B 2/9 - A 2*B 0/9) + w^2*(-A 0*B 1/9 - A 1*B 0/9) + w*(A 0*B 1/9 + A 0*B 2/9 + A 1*B 0/9 + A 2*B 0/9)) * h

lemma key (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (x : ℂ) (k : ℕ) (hk : k < 3) :
    HasSum (fun n : ℕ => x ^ (3 * n + k) / ((3 * n + k).factorial : ℂ))
      (T ω k (fun j => Complex.exp (ω ^ j * x))) := by
  have h1 : ∀ j ∈ Finset.range 3, HasSum (fun n : ℕ => ω ^ (2 * j * k) * ((ω ^ j * x) ^ n / (n.factorial : ℂ)))
      (ω ^ (2 * j * k) * Complex.exp (ω ^ j * x)) := by
    intro j _
    apply HasSum.mul_left
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (ω ^ j * x)
  have h2 := (hasSum_sum h1).div_const 3
  have h3 : ∀ n : ℕ, (∑ j ∈ Finset.range 3, ω ^ (2 * j * k) * ((ω ^ j * x) ^ n / (n.factorial : ℂ))) / 3
      = if n % 3 = k then x ^ n / (n.factorial : ℂ) else 0 := by
    intro n
    have hs : ∑ j ∈ Finset.range 3, ω ^ (2 * j * k) * ((ω ^ j * x) ^ n / (n.factorial : ℂ))
        = (∑ j ∈ Finset.range 3, (ω ^ (n + 2 * k)) ^ j) * (x ^ n / (n.factorial : ℂ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [show (n + 2 * k) * j = 2 * j * k + j * n by ring, pow_add]; ring
    rw [hs]
    by_cases hn : n % 3 = k
    · have h1' : ω ^ (n + 2 * k) = 1 := hω.pow_eq_one_iff_dvd _ |>.mpr (by omega)
      simp [hn, h1']
    · have hne : ω ^ (n + 2 * k) ≠ 1 := by
        intro h; have := (hω.pow_eq_one_iff_dvd _).mp h; omega
      have h3' : (ω ^ (n + 2 * k)) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      have hz : ∑ j ∈ Finset.range 3, (ω ^ (n + 2 * k)) ^ j = 0 := by
        rw [geom_sum_eq hne, h3']; simp
      simp [hn, hz]
  simp only [h3] at h2
  have hg : Function.Injective (fun m : ℕ => 3 * m + k) := by
    intro a b hab; simp only at hab; omega
  have hf : ∀ n ∉ Set.range (fun m : ℕ => 3 * m + k),
      (fun n : ℕ => if n % 3 = k then x ^ n / (n.factorial : ℂ) else 0) n = 0 := by
    intro n hn
    have : n % 3 ≠ k := by
      intro h; apply hn; exact ⟨n / 3, by simp only; omega⟩
    simp [this]
  have := (hg.hasSum_iff hf).mpr h2
  show HasSum _ ((∑ j ∈ Finset.range 3, ω ^ (2 * j * k) * Complex.exp (ω ^ j * x)) / 3)
  convert this using 1
  funext m
  simp only [Function.comp]
  have : (3 * m + k) % 3 = k := by omega
  rw [if_pos this]

end OMA.P412168

theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y
  simp only
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hωdef
  have h : ω ^ 2 + ω + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have ht : ∀ z : ℂ, ∀ k < 3, (∑' n : ℕ, z ^ (3 * n + k) / ((3 * n + k).factorial : ℂ))
      = OMA.P412168.T ω k (fun j => Complex.exp (ω ^ j * z)) :=
    fun z k hk => (OMA.P412168.key ω hω z k hk).tsum_eq
  rw [ht x 0 (by norm_num), ht x 1 (by norm_num), ht x 2 (by norm_num),
    ht y 0 (by norm_num), ht y 1 (by norm_num), ht y 2 (by norm_num),
    ht (x + y) 0 (by norm_num), ht (x + y) 1 (by norm_num), ht (x + y) 2 (by norm_num)]
  have he : (fun j : ℕ => Complex.exp (ω ^ j * (x + y)))
      = fun j => Complex.exp (ω ^ j * x) * Complex.exp (ω ^ j * y) := by
    funext j; rw [mul_add, Complex.exp_add]
  rw [he]
  exact OMA.P412168.alg ω h _ _
