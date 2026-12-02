import OMAStatements.S_mo_385349

open OMA.S_mo_385349
open scoped BigOperators

namespace QuotaAssignment

private theorem complete_partial {ι : Type*} [Fintype ι]
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (e : Subtype p ≃ Subtype q) (color : Subtype p → Bool) :
    ∃ m : Plan ι,
      (∀ i : Subtype p, m.1 i = (e i : ι) ∧ m.2 i = some (color i)) ∧
      (∀ i, ¬p i → m.2 i = none) := by
  have he : Fintype.card {i // p i} = Fintype.card {i // q i} := Fintype.card_congr e
  have hp := Fintype.card_congr (Equiv.sumCompl p)
  have hq := Fintype.card_congr (Equiv.sumCompl q)
  simp only [Fintype.card_sum] at hp hq
  have hrest : Fintype.card {i // ¬p i} = Fintype.card {i // ¬q i} := by
    rw [he] at hp
    exact Nat.add_left_cancel (hp.trans hq.symm)
  let rest := Fintype.equivOfCardEq hrest
  let σ := (Equiv.sumCompl p).symm.trans ((e.sumCongr rest).trans (Equiv.sumCompl q))
  let c (i : ι) := if h : p i then some (color ⟨i,h⟩) else none
  refine ⟨⟨σ,c⟩, ?_, ?_⟩
  · intro i
    exact ⟨by simp [σ], by simp [c, i.property]⟩
  · intro i hi
    simp [c, hi]

private theorem tag_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) (i j : ι) (c : Option Bool) :
    exponent w m (Sum.inl (i,j,c)) = if m.1 i = j ∧ m.2 i = c then 1 else 0 := by
  unfold exponent
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [edgeExp, Finsupp.single_apply, eq_comm]
  · intro t _ ht
    simp [edgeExp, Ne.symm ht]
  · simp

private theorem exponent_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → ℕ) : Function.Injective (exponent w) := by
  intro m n h
  have hc (i : ι) : n.1 i = m.1 i ∧ n.2 i = m.2 i := by
    have e := congrArg (fun v : Var ι →₀ ℕ => v (Sum.inl (i,m.1 i,m.2 i))) h
    rw [tag_coordinate, tag_coordinate, if_pos ⟨rfl,rfl⟩] at e
    by_contra hn
    rw [if_neg hn] at e
    omega
  exact Prod.ext (Equiv.ext fun i => (hc i).1.symm) (funext fun i => (hc i).2.symm)

private theorem count_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) (c : Bool) :
    exponent w m (Sum.inr (some c)) = count m c := by
  unfold exponent count
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases c <;> simp [edgeExp]

private theorem weight_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → ℕ) (m : Plan ι) :
    exponent w m (Sum.inr none) = weight w m := by
  unfold exponent weight
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [edgeExp]

private theorem product_monomial {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (d : ι → σ →₀ ℕ) (a : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (d i) (a i)) =
      MvPolynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      MvPolynomial.monomial_mul]

private theorem determinant_expansion {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ) :
    (taggedMatrix (R := R) allowed w).det =
      ∑ m : Plan ι, Equiv.Perm.sign m.1 •
        MvPolynomial.monomial (exponent w m)
          (∏ i, if allowed i (m.1 i) (m.2 i) then (1 : R) else 0) := by
  rw [Matrix.det_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [taggedMatrix, Fintype.prod_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (Equiv.Perm.sign σ • ·)
  exact product_monomial Finset.univ _ _

private theorem matching_coefficient {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (allowed : ι → ι → Option Bool → Bool) (w : ι → ι → Bool → ℕ)
    (m : Plan ι) (h : permitted allowed m) :
    MvPolynomial.coeff (exponent w m) (taggedMatrix (R := R) allowed w).det =
      ((Equiv.Perm.sign m.1 : ℤ) : R) := by
  classical
  rw [determinant_expansion]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · have hprod : (∏ i, if allowed i (m.1 i) (m.2 i) then (1 : R) else 0) = 1 := by
      exact Finset.prod_eq_one (fun i _ => if_pos (h i))
    simp [hprod, Units.smul_def, zsmul_eq_mul]
  · intro n _ hne
    have hmn : exponent w m ≠ exponent w n := fun he => hne ((exponent_injective w he).symm)
    have hnm : exponent w n ≠ exponent w m := Ne.symm hmn
    simp [hnm]
  · simp

private theorem support_characterization {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Nontrivial R] (allowed : ι → ι → Option Bool → Bool)
    (w : ι → ι → Bool → ℕ) (r b s : ℕ) :
    (∃ m : Plan ι, permitted allowed m ∧
      count m true = r ∧ count m false = b ∧ weight w m = s) ↔
    (∃ e ∈ (taggedMatrix (R := R) allowed w).det.support,
      e (Sum.inr (some true)) = r ∧ e (Sum.inr (some false)) = b ∧ e (Sum.inr none) = s) := by
  classical
  constructor
  · rintro ⟨m, hm, hr, hb, hs⟩
    refine ⟨exponent w m, ?_, ?_, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, matching_coefficient allowed w m hm]
      exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign m.1)).ne_zero
    · rwa [count_coordinate]
    · rwa [count_coordinate]
    · rwa [weight_coordinate]
  · rintro ⟨e, he, hr, hb, hs⟩
    rw [MvPolynomial.mem_support_iff, determinant_expansion] at he
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at he
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hmexp : exponent w m = e := by
      by_contra hn
      exact hm (by simp [hn])
    have hallowed : permitted allowed m := by
      intro i
      by_contra hbad
      have hprod : (∏ j, if allowed j (m.1 j) (m.2 j) then (1 : R) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hbad]
      exact hm (by simp [hmexp, hprod])
    refine ⟨m, hallowed, ?_, ?_, ?_⟩
    · rw [← count_coordinate w m true, hmexp, hr]
    · rw [← count_coordinate w m false, hmexp, hb]
    · rw [← weight_coordinate w m, hmexp, hs]

private theorem rounding {ι : Type*} [Fintype ι] (w : ι → ι → Bool → ℕ)
    (factor unit : ℕ) (hu : 0 < unit) (m n : Plan ι)
    (h : weight (fun i j c => factor * w i j c / unit) m ≤
      weight (fun i j c => factor * w i j c / unit) n) :
    factor * weight w m ≤ factor * weight w n + Fintype.card ι * (unit - 1) := by
  let rounded i j c := factor * w i j c / unit
  let remainder (p : Plan ι) (i : ι) := (factor * edgeWeight w i (p.1 i) (p.2 i)) % unit
  have split_weight (p : Plan ι) :
      factor * weight w p = unit * weight rounded p + ∑ i, remainder p i := by
    unfold weight
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hc : p.2 i with
    | none => simp [remainder, edgeWeight, hc]
    | some c =>
      simp only [remainder, edgeWeight, hc, Option.elim_some, rounded]
      exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _) |>.symm
  have hm : (∑ i, remainder m i) ≤ Fintype.card ι * (unit - 1) := by
    calc
      _ ≤ ∑ _ : ι, (unit - 1) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hu))
      _ = _ := by simp
  calc
    factor * weight w m = unit * weight rounded m + ∑ i, remainder m i := split_weight m
    _ ≤ unit * weight rounded n + Fintype.card ι * (unit - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) hm
    _ ≤ factor * weight w n + Fintype.card ι * (unit - 1) := by
      rw [split_weight n]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _

private def quotaPlan : Plan (Fin 2) := ⟨Equiv.refl _, fun i => some (decide (i = 0))⟩

private def gapFlow (i j : Fin 2) (c : Bool) : ℚ :=
  if gapWeight i j c = 1 then 1 / 2 else 0

private def allRed : Plan (Fin 2) := ⟨Equiv.refl _, fun _ => some true⟩
private def allBlue : Plan (Fin 2) := ⟨Equiv.swap 0 1, fun _ => some false⟩

private theorem gap :
    (∃ m : Plan (Fin 2), count m true = 1 ∧ count m false = 1 ∧ weight gapWeight m = 1) ∧
      (∀ m : Plan (Fin 2), count m true = 1 → count m false = 1 → weight gapWeight m = 1) ∧
      (∃ f, quotaRelaxation f ∧ relaxationValue f = 2) ∧
      (∀ f, quotaRelaxation f → relaxationValue f ≤ 2) ∧
      ∀ penalty : ℚ, ∃ m : Plan (Fin 2),
        (weight gapWeight m : ℚ) - penalty * ((count m true : ℚ) - 1) ≥ 2 := by
  refine ⟨⟨quotaPlan, by decide⟩, ?_, ⟨gapFlow, ?_⟩, ?_, ?_⟩
  · rintro ⟨σ,c⟩ hr hb
    have hs : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
    simp only [count, weight, Fin.sum_univ_two] at hr hb ⊢
    generalize c 0 = c₀ at hr hb ⊢
    generalize c 1 = c₁ at hr hb ⊢
    generalize σ 0 = j₀ at hs ⊢
    generalize σ 1 = j₁ at hs ⊢
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases j₀ <;> fin_cases j₁ <;>
      simp_all [uses, edgeWeight, gapWeight]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j c
      fin_cases i <;> fin_cases j <;> fin_cases c <;> norm_num [gapFlow, gapWeight]
    · intro i
      fin_cases i <;> norm_num [gapFlow, gapWeight, Fin.sum_univ_two, Fintype.sum_bool]
    · intro j
      fin_cases j <;> norm_num [gapFlow, gapWeight, Fin.sum_univ_two, Fintype.sum_bool]
    · intro c
      fin_cases c <;> norm_num [gapFlow, gapWeight, Fin.sum_univ_two]
    · norm_num [relaxationValue, gapFlow, gapWeight, Fin.sum_univ_two, Fintype.sum_bool]
  · intro f hf
    unfold relaxationValue
    calc
      _ ≤ ∑ i, ∑ j, ∑ c, f i j c := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro c _
        apply mul_le_of_le_one_right (hf.1 i j c)
        unfold gapWeight
        split <;> norm_num
      _ = 2 := by
        rw [Finset.sum_congr rfl (fun i _ => hf.2.1 i)]
        norm_num
  · intro p
    rcases le_total p 0 with hp | hp
    · refine ⟨allRed, ?_⟩
      rw [show weight gapWeight allRed = 2 by decide, show count allRed true = 2 by decide]
      norm_num
      linarith
    · refine ⟨allBlue, ?_⟩
      rw [show weight gapWeight allBlue = 2 by decide, show count allBlue true = 0 by decide]
      norm_num
      linarith

end QuotaAssignment

theorem OMA.solution : type_of% @OMA.S_mo_385349.main :=
  ⟨QuotaAssignment.complete_partial,
    fun allowed w => ⟨QuotaAssignment.matching_coefficient allowed w,
    QuotaAssignment.support_characterization allowed w⟩,
    QuotaAssignment.rounding, QuotaAssignment.gap⟩
