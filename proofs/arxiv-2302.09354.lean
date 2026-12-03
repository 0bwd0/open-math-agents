import OMAStatements.S_arxiv_2302_09354
import Mathlib

open OMA.S_arxiv_2302_09354

private lemma qint_succ_ne_zero (i : ℕ) : qint (i + 1) ≠ 0 := by
  let p : Polynomial ℚ := ∑ r ∈ Finset.range (i + 1), Polynomial.X ^ r
  have hp_eq : qint (i + 1) = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
    unfold qint
    simp only [p, map_sum, map_pow, RatFunc.algebraMap_X]
  rw [hp_eq]
  intro h0
  have hp0 : p = 0 := (RatFunc.algebraMap_injective ℚ) (by rwa [map_zero])
  have hc0 : p.coeff 0 = 0 := by rw [hp0, Polynomial.coeff_zero]
  have hc1 : p.coeff 0 = 1 := by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h
  linarith

private lemma qfact_ne_zero (m : ℕ) : qfact m ≠ 0 := by
  unfold qfact
  exact Finset.prod_ne_zero_iff.mpr fun i _ => qint_succ_ne_zero i

private lemma gaussProd_eq_div :
    ∀ (n : ℕ) (j : Fin n → ℕ),
      gaussProd n j = qfact (∑ i : Fin n, j i) / ∏ i : Fin n, qfact (j i) := by
  intro n
  induction n with
  | zero =>
    intro j
    simp [gaussProd, qfact]
  | succ n ih =>
    intro j
    unfold gaussProd
    rw [Fin.prod_univ_castSucc]
    have hprefix :
        ∏ k : Fin n, gauss (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ k.castSucc), j i)
            (j k.castSucc) =
          gaussProd n (fun k : Fin n => j k.castSucc) := by
      unfold gaussProd
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_bij (fun (i : Fin (n + 1)) hi =>
          ⟨i.1, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 k.2⟩)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg Fin.val h))
        (fun i hi => ⟨i.castSucc, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi, Fin.ext rfl⟩)
        (fun i hi => by
          congr 1)
    rw [hprefix, ih (fun k => j k.castSucc)]
    have hlast_filter : Finset.univ.filter (fun i : Fin (n + 1) => i ≤ Fin.last n) = Finset.univ := by
      ext i
      simp [Fin.le_last]
    rw [hlast_filter, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    unfold gauss
    have hsub : (∑ i : Fin n, j i.castSucc) + j (Fin.last n) - j (Fin.last n) =
        ∑ i : Fin n, j i.castSucc := Nat.add_sub_cancel _ _
    rw [hsub]
    have hne1 : qfact (∑ i : Fin n, j i.castSucc) ≠ 0 := qfact_ne_zero _
    have hne2 : ∏ i : Fin n, qfact (j i.castSucc) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => qfact_ne_zero _
    have hne3 : qfact (j (Fin.last n)) ≠ 0 := qfact_ne_zero _
    field_simp [hne1, hne2, hne3]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [gaussProd_eq_div, gaussProd_eq_div]
  have hsum : ∑ i : Fin n, (j ∘ ω) i = ∑ i : Fin n, j i :=
    Equiv.sum_comp ω j
  have hprod : ∏ i : Fin n, qfact ((j ∘ ω) i) = ∏ i : Fin n, qfact (j i) :=
    Equiv.prod_comp ω (fun i => qfact (j i))
  rw [hsum, hprod]
