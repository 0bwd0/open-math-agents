import OMAStatements.S_arxiv_2302_09354
import Mathlib

open OMA.S_arxiv_2302_09354

theorem a2302_qint_ne (i : ℕ) : qint (i + 1) ≠ 0 := by
  have h : qint (i + 1) = algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (∑ l ∈ Finset.range (i + 1), Polynomial.X ^ l) := by
    simp [qint, map_sum, map_pow, RatFunc.algebraMap_X]
  rw [h]
  intro h0
  have h1 := congrArg (Polynomial.eval 1)
    ((IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) (h0.trans (map_zero _).symm))
  simp [Polynomial.eval_finset_sum] at h1
  linarith

theorem a2302_qfact_ne (m : ℕ) : qfact m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => a2302_qint_ne i

theorem a2302_closed : ∀ (n : ℕ) (j : Fin n → ℕ),
    gaussProd n j = qfact (∑ i, j i) / ∏ i, qfact (j i) := by
  intro n
  induction n with
  | zero => intro j; simp [gaussProd, qfact]
  | succ n ih =>
    intro j
    have hJ : ∀ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.castSucc k), j i =
        ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j (Fin.castSucc i) := by
      intro k
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_le_castSucc_iff]
      rw [if_neg (by simp [Fin.le_def]), add_zero]
    have hL : ∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.last n), j i = ∑ i, j i := by
      simp [Fin.le_last]
    have hsum : ∑ i, j i = ∑ i : Fin n, j (Fin.castSucc i) + j (Fin.last n) :=
      Fin.sum_univ_castSucc _
    rw [gaussProd, Fin.prod_univ_castSucc]
    simp only [hJ, hL]
    have e : gaussProd n (fun i => j (Fin.castSucc i)) =
        ∏ k : Fin n, gauss (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j (Fin.castSucc i))
          (j (Fin.castSucc k)) := rfl
    rw [← e, ih, gauss, Fin.prod_univ_castSucc, hsum,
      show ∑ i : Fin n, j (Fin.castSucc i) + j (Fin.last n) - j (Fin.last n) =
        ∑ i : Fin n, j (Fin.castSucc i) by omega]
    have h1 := a2302_qfact_ne (∑ i : Fin n, j (Fin.castSucc i))
    have h2 := a2302_qfact_ne (j (Fin.last n))
    have h3 : ∏ i : Fin n, qfact (j (Fin.castSucc i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => a2302_qfact_ne _
    field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [a2302_closed, a2302_closed]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp ω (fun i => j i), Equiv.prod_comp ω (fun i => qfact (j i))]
