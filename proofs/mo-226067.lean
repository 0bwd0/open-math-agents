import OMAStatements.S_mo_226067
import Mathlib

namespace OMA.W285A

noncomputable def PS (χ : DirichletCharacter ℂ 4) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, χ (n : ZMod 4) / n

lemma chi_val (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (n : ℕ) :
    χ (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hn : ((n : ℕ) : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod n 4).symm
  rw [hn]
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at hlt ⊢
  interval_cases r
  · simp only [Nat.cast_zero]
    rw [MulChar.map_nonunit χ (by decide)]
    simp
  · simp
  · rw [MulChar.map_nonunit χ (by decide)]
    simp
  · have : ((3 : ℕ) : ZMod 4) = -1 := by decide
    rw [this, h]
    simp

lemma ps_eq (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (k : ℕ) :
    PS χ (2 * k) =
        ((∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1) : ℝ) : ℂ) ∧
      PS χ (2 * k + 1) = PS χ (2 * k) := by
  have hodd : ∀ k : ℕ, PS χ (2 * k + 1) =
      PS χ (2 * k) := by
    intro k
    unfold PS
    rw [Finset.sum_range_succ, chi_val χ h]
    have : (2 * k) % 4 ≠ 1 := by omega
    have h3 : (2 * k) % 4 ≠ 3 := by omega
    simp [this, h3]
  refine ⟨?_, hodd k⟩
  induction k with
  | zero => simp [PS]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e]
    unfold PS at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, chi_val χ h,
      chi_val χ h]
    have h1 : (2 * k) % 4 ≠ 1 := by omega
    have h3 : (2 * k) % 4 ≠ 3 := by omega
    simp only [h1, h3, if_false, zero_div, add_zero]
    push_cast
    congr 1
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : (2 * k + 1) % 4 = 1 := by omega
      simp only [this, if_true]
      rw [hj, ← two_mul, pow_mul]
      push_cast
      ring
    · have : (2 * k + 1) % 4 = 3 := by omega
      simp only [this, if_true, show (3 : ℕ) ≠ 1 by norm_num, if_false]
      rw [hj, pow_succ, pow_mul]
      push_cast
      ring

lemma ps_all (χ : DirichletCharacter ℂ 4) (h : χ (-1) = -1) (N : ℕ) :
    PS χ N =
        ((∑ i ∈ Finset.range (N / 2), (-1 : ℝ) ^ i / (2 * i + 1) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · rw [(ps_eq χ h k).1]
    congr 3
    omega
  · rw [(ps_eq χ h k).2, (ps_eq χ h k).1]
    congr 3
    omega

end OMA.W285A

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_226067.main := by
  intro χ h
  show Tendsto (OMA.W285A.PS χ) atTop _ ∧ ¬ Tendsto (OMA.W285A.PS χ) atTop _
  have hT : Tendsto (OMA.W285A.PS χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    have e : OMA.W285A.PS χ = (fun x : ℝ => (x : ℂ)) ∘
        (fun k => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)) ∘ (fun N : ℕ => N / 2) := by
      funext N
      exact OMA.W285A.ps_all χ h N
    rw [e]
    refine (Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_sum_pi_div_four.comp ?_)
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun a ha => by omega⟩
  refine ⟨hT, fun h2 => ?_⟩
  have heq := tendsto_nhds_unique hT h2
  have heq' : Real.pi / 4 = Real.pi / (2 * Real.sqrt 2) := by exact_mod_cast heq
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have : Real.pi / 4 < Real.pi / (2 * Real.sqrt 2) := by
    apply div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  linarith
