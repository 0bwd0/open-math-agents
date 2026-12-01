import OMAStatements.S_mo_201517
import Mathlib
open OMA.S_mo_201517
private theorem sizes (n : ℕ) : ∀ l ∈ comps n, List.sum l = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [comps]
    | succ n =>
      intro l hl
      rw [comps] at hl
      simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨k, _, s, hs, rfl⟩ := hl
      rw [List.sum_cons, ih _ (Nat.sub_lt_succ ..) _ hs]
      have := k.isLt
      omega
private theorem finSum {m : ℕ} (f : Fin m → ℂ) : ((List.finRange m).map f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih, Fin.sum_univ_succ]; rfl
private theorem expandS {K : Type} [Field K] (ψ : AddChar K ℂ) (x : Kˣ) (t : ℂ) (n : ℕ) : symT ψ t x n = ((comps n).map fun ks => weight t ks * ψ (phase x ks)).sum := by
  have sum_flatMap : ∀ {α : Type} (A : List α) (g : α → List ℂ),
      (A.flatMap g).sum = (A.map fun a => (g a).sum).sum := by
    intro α A g
    induction A with
    | nil => simp
    | cons a A ih => simp [ih, List.sum_append]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [symT, comps, weight, phase]
    | succ n =>
      rw [symT, comps, List.map_flatMap, sum_flatMap, finSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih _ (Nat.sub_lt_succ ..), ← mul_assoc, ← List.sum_map_mul_left]
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      have he : k.val + 1 + s.sum = n+1 := by rw [sizes _ _ hs]; have := k.isLt; omega
      simp [Function.comp_apply, weight, he, phase, ψ.map_add_eq_mul]
      ring
private theorem transform {K : Type} [Field K] [Fintype K] (ψ : AddChar K ℂ) (χ : MulChar K ℂ) (hc : χ ≠ 1) (y : K) : (∑ a : K, χ a * ψ (a*y)) = gaussSum χ ψ * χ⁻¹ y := by
  by_cases hy : y = 0
  · simp [hy, MulChar.sum_eq_zero_of_ne_one hc, MulChar.map_zero]
  · simpa [gaussSum, AddChar.mulShift_apply, mul_comm] using gaussSum_mulShift_eq χ ψ (Units.mk0 y hy)
theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ ψ _ χ hc x t n
  simp_rw [expandS]
  generalize comps n = L
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib] at *
    rw [ih]
    congr 1
    calc
      _ = weight t l * ∑ a : K, χ a * ψ (a * phase x l) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; simp [AddChar.mulShift_apply]; ring
      _ = _ := by rw [transform ψ χ hc]; ring
