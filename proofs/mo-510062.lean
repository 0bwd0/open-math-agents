import OMAStatements.S_mo_510062
import Mathlib

open OMA.S_mo_510062

section Helpers

variable {K : Type*} [Field K]

private lemma valGroup_zero (v : AddValuation K (WithTop ℝ)) : (0 : ℝ) ∈ valGroup v :=
  ⟨1, by simp [v.map_one]⟩

private lemma valGroup_add (v : AddValuation K (WithTop ℝ)) {r r' : ℝ}
    (hr : r ∈ valGroup v) (hr' : r' ∈ valGroup v) : r + r' ∈ valGroup v := by
  obtain ⟨x, hx⟩ := hr
  obtain ⟨y, hy⟩ := hr'
  exact ⟨x * y, by rw [v.map_mul, hx, hy]; rfl⟩

private lemma valGroup_neg (v : AddValuation K (WithTop ℝ)) {r : ℝ}
    (hr : r ∈ valGroup v) : -r ∈ valGroup v := by
  obtain ⟨x, hx⟩ := hr
  refine ⟨x⁻¹, ?_⟩
  have h1 : v x + v x⁻¹ = 0 := by
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      simp [v.map_zero] at hx
    rw [← v.map_mul, mul_inv_cancel₀ hx0, v.map_one]
  rw [hx] at h1
  cases hxi : v x⁻¹ with
  | top =>
    rw [hxi] at h1
    simp at h1
  | coe y =>
    rw [hxi] at h1
    have hy : r + y = 0 := by exact_mod_cast h1
    have : y = -r := by linarith
    rw [this]

private lemma valGroup_sub (v : AddValuation K (WithTop ℝ)) {r r' : ℝ}
    (hr : r ∈ valGroup v) (hr' : r' ∈ valGroup v) : r - r' ∈ valGroup v := by
  rw [sub_eq_add_neg]
  exact valGroup_add v hr (valGroup_neg v hr')

private lemma valGroup_nsmul (v : AddValuation K (WithTop ℝ)) {r : ℝ}
    (hr : r ∈ valGroup v) (m : ℕ) : (m : ℝ) * r ∈ valGroup v := by
  induction m with
  | zero =>
    simpa using valGroup_zero v
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul]
    exact valGroup_add v ih hr

private lemma dotWeight_mem_valGroup {n : ℕ} (v : AddValuation K (WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v) (α : Fin n →₀ ℕ) :
    dotWeight w α ∈ valGroup v := by
  unfold dotWeight
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simpa using valGroup_zero v
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact valGroup_add v (valGroup_nsmul v (hw a) (α a)) ih

private lemma dotWeight_add {n : ℕ} (w : Fin n → ℝ) (α β : Fin n →₀ ℕ) :
    dotWeight w (α + β) = dotWeight w α + dotWeight w β := by
  unfold dotWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

private lemma dotWeight_zero {n : ℕ} (w : Fin n → ℝ) :
    dotWeight w 0 = 0 := by
  simp [dotWeight]

private lemma mem_valSubring_iff (v : AddValuation K (WithTop ℝ)) (x : K) :
    x ∈ v.toValuation.valuationSubring ↔ (0 : WithTop ℝ) ≤ v x := by
  rw [Valuation.mem_valuationSubring_iff]
  rfl

private lemma toResidue_eq_zero_iff_pos (v : AddValuation K (WithTop ℝ)) {x : K}
    (hx : (0 : WithTop ℝ) ≤ v x) :
    toResidue v x = 0 ↔ (0 : WithTop ℝ) < v x := by
  have hxmem : x ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v x).2 hx
  unfold toResidue
  rw [dif_pos hxmem, IsLocalRing.residue_eq_zero_iff]
  rw [← ValuationSubring.coe_mem_nonunits_iff]
  rw [ValuationSubring.mem_nonunits_iff]
  have heq : v.toValuation.valuationSubring.valuation x < 1 ↔ v.toValuation x < 1 := by
    have h := v.toValuation.isEquiv_valuation_valuationSubring
    simpa using (Valuation.isEquiv_iff_val_lt_one.mp h.symm)
  rw [heq]
  rfl

private lemma toResidue_ne_zero_of_val_zero (v : AddValuation K (WithTop ℝ)) {x : K}
    (hx : v x = 0) : toResidue v x ≠ 0 := by
  intro h
  rw [toResidue_eq_zero_iff_pos v (by rw [hx]), hx] at h
  exact lt_irrefl 0 h

private lemma toResidue_eq_zero_of_val_pos (v : AddValuation K (WithTop ℝ)) {x : K}
    (hx : (0 : WithTop ℝ) < v x) : toResidue v x = 0 :=
  (toResidue_eq_zero_iff_pos v (le_of_lt hx)).2 hx

private lemma toResidue_zero (v : AddValuation K (WithTop ℝ)) : toResidue v 0 = 0 :=
  toResidue_eq_zero_of_val_pos v (by rw [v.map_zero]; exact WithTop.coe_lt_top 0)

private lemma toResidue_one (v : AddValuation K (WithTop ℝ)) : toResidue v 1 = 1 := by
  have h1 : (1 : K) ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v 1).2 (by rw [v.map_one])
  unfold toResidue
  rw [dif_pos h1]
  exact map_one _

private lemma toResidue_add (v : AddValuation K (WithTop ℝ)) {x y : K}
    (hx : (0 : WithTop ℝ) ≤ v x) (hy : (0 : WithTop ℝ) ≤ v y) :
    toResidue v (x + y) = toResidue v x + toResidue v y := by
  have hx' : x ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v x).2 hx
  have hy' : y ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v y).2 hy
  have hxy' : x + y ∈ v.toValuation.valuationSubring :=
    v.toValuation.valuationSubring.add_mem x y hx' hy'
  unfold toResidue
  rw [dif_pos hxy', dif_pos hx', dif_pos hy', ← map_add]
  rfl

private lemma toResidue_mul (v : AddValuation K (WithTop ℝ)) {x y : K}
    (hx : (0 : WithTop ℝ) ≤ v x) (hy : (0 : WithTop ℝ) ≤ v y) :
    toResidue v (x * y) = toResidue v x * toResidue v y := by
  have hx' : x ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v x).2 hx
  have hy' : y ∈ v.toValuation.valuationSubring := (mem_valSubring_iff v y).2 hy
  have hxy' : x * y ∈ v.toValuation.valuationSubring :=
    v.toValuation.valuationSubring.mul_mem x y hx' hy'
  unfold toResidue
  rw [dif_pos hxy', dif_pos hx', dif_pos hy', ← map_mul]
  rfl

private lemma toResidue_sum {ι : Type*} (v : AddValuation K (WithTop ℝ))
    (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, (0 : WithTop ℝ) ≤ v (f i)) :
    toResidue v (∑ i ∈ t, f i) = ∑ i ∈ t, toResidue v (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [toResidue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : (0 : WithTop ℝ) ≤ v (f a) := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, (0 : WithTop ℝ) ≤ v (f i) := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : (0 : WithTop ℝ) ≤ v (∑ i ∈ s, f i) := by
      rw [← mem_valSubring_iff]
      exact v.toValuation.valuationSubring.toSubring.sum_mem fun i hi =>
        (mem_valSubring_iff v (f i)).2 (hs0 i hi)
    rw [toResidue_add v ha0 hsum0, ih hs0]

private lemma val_untopD_coe (v : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    (((v x).untopD 0 : ℝ) : WithTop ℝ) = v x := by
  have hne : v x ≠ ⊤ := by
    intro h
    exact hx ((AddValuation.top_iff v).1 h)
  cases hv : v x with
  | top => exact absurd hv hne
  | coe r => simp

private lemma val_untopD_mem_valGroup (v : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    (v x).untopD 0 ∈ valGroup v :=
  ⟨x, (val_untopD_coe v hx).symm⟩

private lemma gaussVal_le_term {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (F : MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ) :
    gaussVal v w F ≤ v (F.coeff α) + (dotWeight w α : WithTop ℝ) := by
  by_cases hα : α ∈ F.support
  · exact Finset.inf_le hα
  · have hc : F.coeff α = 0 := MvPolynomial.notMem_support_iff.1 hα
    rw [hc, v.map_zero, WithTop.top_add]
    exact le_top

private lemma gaussVal_zero {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ) :
    gaussVal v w 0 = ⊤ := by
  simp [gaussVal]

private lemma gaussVal_ne_top {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    gaussVal v w F ≠ ⊤ := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.2 hF
  obtain ⟨α, hα⟩ := hne
  have hc : F.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hα
  have hle : gaussVal v w F ≤ v (F.coeff α) + (dotWeight w α : WithTop ℝ) :=
    gaussVal_le_term v w F α
  intro htop
  rw [htop] at hle
  have h1 : v (F.coeff α) + (dotWeight w α : WithTop ℝ) = ⊤ := top_le_iff.1 hle
  rw [← val_untopD_coe v hc, ← WithTop.coe_add] at h1
  exact WithTop.coe_ne_top h1

private lemma exists_mem_support_gaussVal {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    ∃ α ∈ F.support, v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.2 hF
  obtain ⟨α, hα, heq⟩ := Finset.exists_mem_eq_inf F.support hne
    (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ))
  exact ⟨α, hα, heq.symm⟩

private lemma gaussVal_mem_valGroup {n : ℕ} (v : AddValuation K (WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    ∃ W : ℝ, W ∈ valGroup v ∧ gaussVal v w F = (W : WithTop ℝ) := by
  obtain ⟨α, hα, heq⟩ := exists_mem_support_gaussVal v w hF
  have hc : F.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hα
  refine ⟨(v (F.coeff α)).untopD 0 + dotWeight w α,
    valGroup_add v (val_untopD_mem_valGroup v hc) (dotWeight_mem_valGroup v hw α), ?_⟩
  rw [← heq, WithTop.coe_add, val_untopD_coe v hc]

private lemma gaussVal_add_ge {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (F G : MvPolynomial (Fin n) K) (W : WithTop ℝ)
    (hF : W ≤ gaussVal v w F) (hG : W ≤ gaussVal v w G) :
    W ≤ gaussVal v w (F + G) := by
  unfold gaussVal
  rw [Finset.le_inf_iff]
  intro α _
  rw [MvPolynomial.coeff_add]
  have h1 : W ≤ v (F.coeff α) + (dotWeight w α : WithTop ℝ) :=
    le_trans hF (gaussVal_le_term v w F α)
  have h2 : W ≤ v (G.coeff α) + (dotWeight w α : WithTop ℝ) :=
    le_trans hG (gaussVal_le_term v w G α)
  have hmin : min (v (F.coeff α)) (v (G.coeff α)) ≤ v (F.coeff α + G.coeff α) :=
    v.map_add (F.coeff α) (G.coeff α)
  calc
    W ≤ min (v (F.coeff α) + (dotWeight w α : WithTop ℝ))
          (v (G.coeff α) + (dotWeight w α : WithTop ℝ)) := le_min h1 h2
    _ = min (v (F.coeff α)) (v (G.coeff α)) + (dotWeight w α : WithTop ℝ) := by
        rcases le_total (v (F.coeff α)) (v (G.coeff α)) with h | h
        · rw [min_eq_left h, min_eq_left (add_le_add_left h _)]
        · rw [min_eq_right h, min_eq_right (add_le_add_left h _)]
    _ ≤ v (F.coeff α + G.coeff α) + (dotWeight w α : WithTop ℝ) := add_le_add_left hmin _

private lemma gaussVal_mul_ge {n : ℕ} (v : AddValuation K (WithTop ℝ)) (w : Fin n → ℝ)
    (F G : MvPolynomial (Fin n) K) (W₁ W₂ : ℝ)
    (hF : (W₁ : WithTop ℝ) ≤ gaussVal v w F) (hG : (W₂ : WithTop ℝ) ≤ gaussVal v w G) :
    ((W₁ + W₂ : ℝ) : WithTop ℝ) ≤ gaussVal v w (F * G) := by
  classical
  unfold gaussVal
  rw [Finset.le_inf_iff]
  intro γ _
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal γ,
      ((W₁ + W₂ : ℝ) : WithTop ℝ) ≤ v (F.coeff x.1 * G.coeff x.2) + (dotWeight w γ : WithTop ℝ) := by
    intro x hx
    have hsum : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [v.map_mul, ← hsum, dotWeight_add, WithTop.coe_add, WithTop.coe_add]
    have h1 := le_trans hF (gaussVal_le_term v w F x.1)
    have h2 := le_trans hG (gaussVal_le_term v w G x.2)
    calc
      (W₁ : WithTop ℝ) + (W₂ : WithTop ℝ)
          ≤ (v (F.coeff x.1) + (dotWeight w x.1 : WithTop ℝ)) +
            (v (G.coeff x.2) + (dotWeight w x.2 : WithTop ℝ)) := add_le_add h1 h2
      _ = v (F.coeff x.1) + v (G.coeff x.2) +
            ((dotWeight w x.1 : WithTop ℝ) + (dotWeight w x.2 : WithTop ℝ)) := by
            ac_rfl
  have hsum_ge : ∀ t : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)),
      (∀ x ∈ t, ((W₁ + W₂ : ℝ) : WithTop ℝ) ≤
        v (F.coeff x.1 * G.coeff x.2) + (dotWeight w γ : WithTop ℝ)) →
      ((W₁ + W₂ : ℝ) : WithTop ℝ) ≤
        v (∑ x ∈ t, F.coeff x.1 * G.coeff x.2) + (dotWeight w γ : WithTop ℝ) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp [v.map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := ht a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
      have hmin := v.map_add (F.coeff a.1 * G.coeff a.2) (∑ x ∈ s, F.coeff x.1 * G.coeff x.2)
      calc
        ((W₁ + W₂ : ℝ) : WithTop ℝ)
            ≤ min (v (F.coeff a.1 * G.coeff a.2) + (dotWeight w γ : WithTop ℝ))
                (v (∑ x ∈ s, F.coeff x.1 * G.coeff x.2) + (dotWeight w γ : WithTop ℝ)) := le_min h1 h2
        _ = min (v (F.coeff a.1 * G.coeff a.2)) (v (∑ x ∈ s, F.coeff x.1 * G.coeff x.2)) +
              (dotWeight w γ : WithTop ℝ) := by
            rcases le_total (v (F.coeff a.1 * G.coeff a.2))
              (v (∑ x ∈ s, F.coeff x.1 * G.coeff x.2)) with h | h
            · rw [min_eq_left h, min_eq_left (add_le_add_left h _)]
            · rw [min_eq_right h, min_eq_right (add_le_add_left h _)]
        _ ≤ v (F.coeff a.1 * G.coeff a.2 + ∑ x ∈ s, F.coeff x.1 * G.coeff x.2) +
              (dotWeight w γ : WithTop ℝ) := add_le_add_left hmin _
  exact hsum_ge (Finset.HasAntidiagonal.antidiagonal γ) hterm

private noncomputable def inAt {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K) (w : Fin n → ℝ)
    (W : ℝ) (F : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring) :=
  ∑ α ∈ F.support, MvPolynomial.monomial α (toResidue v (s (dotWeight w α - W) * F.coeff α))

private lemma coeff_inAt {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K) (w : Fin n → ℝ)
    (W : ℝ) (F : MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ) :
    (inAt v s w W F).coeff α = toResidue v (s (dotWeight w α - W) * F.coeff α) := by
  classical
  unfold inAt
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα]
    · intro h
      exact absurd hα h
  · have hc : F.coeff α = 0 := MvPolynomial.notMem_support_iff.1 hα
    rw [hc, mul_zero, toResidue_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβα : β ≠ α := fun h => hα (h ▸ hβ)
    simp [hβα]

private lemma val_s_mul_coeff_nonneg {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W : ℝ} (hW : W ∈ valGroup v)
    {F : MvPolynomial (Fin n) K} (hF : (W : WithTop ℝ) ≤ gaussVal v w F)
    (α : Fin n →₀ ℕ) :
    (0 : WithTop ℝ) ≤ v (s (dotWeight w α - W) * F.coeff α) := by
  have hr : dotWeight w α - W ∈ valGroup v :=
    valGroup_sub v (dotWeight_mem_valGroup v hw α) hW
  rw [v.map_mul, hs_val _ hr]
  have hle : (W : WithTop ℝ) ≤ v (F.coeff α) + (dotWeight w α : WithTop ℝ) :=
    le_trans hF (gaussVal_le_term v w F α)
  cases hvc : v (F.coeff α) with
  | top =>
    simp
  | coe c =>
    rw [hvc] at hle
    have hreal : W ≤ c + dotWeight w α := by exact_mod_cast hle
    have hreal' : (0 : ℝ) ≤ (dotWeight w α - W) + c := by linarith
    exact_mod_cast hreal'

private lemma val_s_mul_coeff_pos_of_lt {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W : ℝ} (hW : W ∈ valGroup v)
    (F : MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ)
    (hlt : (W : WithTop ℝ) < v (F.coeff α) + (dotWeight w α : WithTop ℝ)) :
    (0 : WithTop ℝ) < v (s (dotWeight w α - W) * F.coeff α) := by
  have hr : dotWeight w α - W ∈ valGroup v :=
    valGroup_sub v (dotWeight_mem_valGroup v hw α) hW
  rw [v.map_mul, hs_val _ hr]
  cases hvc : v (F.coeff α) with
  | top =>
    rw [WithTop.add_top]
    exact WithTop.coe_lt_top 0
  | coe c =>
    rw [hvc] at hlt
    have hreal : W < c + dotWeight w α := by exact_mod_cast hlt
    have hreal' : (0 : ℝ) < (dotWeight w α - W) + c := by linarith
    exact_mod_cast hreal'

private lemma inAt_eq_initialForm {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W : ℝ} (hW : W ∈ valGroup v)
    {F : MvPolynomial (Fin n) K} (hF : gaussVal v w F = (W : WithTop ℝ)) :
    inAt v s w W F = initialForm v s w F := by
  classical
  ext α
  rw [coeff_inAt]
  unfold initialForm
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ F.support ∧ v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F
  · have hmem : α ∈ F.support.filter (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F) :=
      Finset.mem_filter.2 hα
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte]
      have hc : F.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hα.1
      have heq : (((v (F.coeff α)).untopD 0 : ℝ) : WithTop ℝ) + (dotWeight w α : WithTop ℝ) =
          (W : WithTop ℝ) := by
        rw [val_untopD_coe v hc, hα.2, hF]
      have hreal : (v (F.coeff α)).untopD 0 + dotWeight w α = W := by exact_mod_cast heq
      have hsub : dotWeight w α - W = -(v (F.coeff α)).untopD 0 := by linarith
      rw [hsub]
    · intro β _ hβα
      simp [hβα]
    · intro h
      exact absurd hmem h
  · have hsum0 : ∑ β ∈ F.support.filter (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F),
        (if β = α then toResidue v (s (-(v (F.coeff β)).untopD 0) * F.coeff β) else 0) = 0 := by
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβα : β ≠ α := fun h => hα (h ▸ Finset.mem_filter.1 hβ)
      simp [hβα]
    rw [hsum0]
    by_cases hsupp : α ∈ F.support
    · have hne : v (F.coeff α) + (dotWeight w α : WithTop ℝ) ≠ gaussVal v w F :=
        fun heq => hα ⟨hsupp, heq⟩
      have hlt : (W : WithTop ℝ) < v (F.coeff α) + (dotWeight w α : WithTop ℝ) := by
        rw [← hF]
        exact lt_of_le_of_ne (gaussVal_le_term v w F α) hne.symm
      exact toResidue_eq_zero_of_val_pos v (val_s_mul_coeff_pos_of_lt v s hs_val hw hW F α hlt)
    · have hc : F.coeff α = 0 := MvPolynomial.notMem_support_iff.1 hsupp
      rw [hc, mul_zero, toResidue_zero]

private lemma inAt_eq_zero_of_lt {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W : ℝ} (hW : W ∈ valGroup v)
    {F : MvPolynomial (Fin n) K} (hlt : (W : WithTop ℝ) < gaussVal v w F) :
    inAt v s w W F = 0 := by
  ext α
  rw [coeff_inAt, MvPolynomial.coeff_zero]
  have hlt' : (W : WithTop ℝ) < v (F.coeff α) + (dotWeight w α : WithTop ℝ) :=
    lt_of_lt_of_le hlt (gaussVal_le_term v w F α)
  exact toResidue_eq_zero_of_val_pos v (val_s_mul_coeff_pos_of_lt v s hs_val hw hW F α hlt')

private lemma inAt_add {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W : ℝ} (hW : W ∈ valGroup v)
    {F G : MvPolynomial (Fin n) K}
    (hF : (W : WithTop ℝ) ≤ gaussVal v w F)
    (hG : (W : WithTop ℝ) ≤ gaussVal v w G) :
    inAt v s w W (F + G) = inAt v s w W F + inAt v s w W G := by
  ext α
  rw [MvPolynomial.coeff_add, coeff_inAt, coeff_inAt, coeff_inAt, MvPolynomial.coeff_add, mul_add]
  exact toResidue_add v
    (val_s_mul_coeff_nonneg v s hs_val hw hW hF α)
    (val_s_mul_coeff_nonneg v s hs_val hw hW hG α)

private lemma inAt_mul {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (hs_mul : ∀ r ∈ valGroup v, ∀ r' ∈ valGroup v, s (r + r') = s r * s r')
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {W₁ W₂ : ℝ} (hW₁ : W₁ ∈ valGroup v) (hW₂ : W₂ ∈ valGroup v)
    {F G : MvPolynomial (Fin n) K}
    (hF : (W₁ : WithTop ℝ) ≤ gaussVal v w F)
    (hG : (W₂ : WithTop ℝ) ≤ gaussVal v w G) :
    inAt v s w (W₁ + W₂) (F * G) = inAt v s w W₁ F * inAt v s w W₂ G := by
  classical
  ext γ
  rw [coeff_inAt, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Finset.mul_sum]
  have hrewrite :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ, s (dotWeight w γ - (W₁ + W₂)) * (F.coeff x.1 * G.coeff x.2) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal γ,
        (s (dotWeight w x.1 - W₁) * F.coeff x.1) * (s (dotWeight w x.2 - W₂) * G.coeff x.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hdot : dotWeight w γ - (W₁ + W₂) = (dotWeight w x.1 - W₁) + (dotWeight w x.2 - W₂) := by
      rw [← hsum, dotWeight_add]
      ring
    rw [hdot, hs_mul _ (valGroup_sub v (dotWeight_mem_valGroup v hw x.1) hW₁)
      _ (valGroup_sub v (dotWeight_mem_valGroup v hw x.2) hW₂)]
    ring
  rw [hrewrite]
  rw [toResidue_sum v]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_inAt, coeff_inAt]
    exact toResidue_mul v
      (val_s_mul_coeff_nonneg v s hs_val hw hW₁ hF x.1)
      (val_s_mul_coeff_nonneg v s hs_val hw hW₂ hG x.2)
  · intro x _
    rw [v.map_mul]
    exact add_nonneg
      (val_s_mul_coeff_nonneg v s hs_val hw hW₁ hF x.1)
      (val_s_mul_coeff_nonneg v s hs_val hw hW₂ hG x.2)

private lemma initialForm_zero {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K) (w : Fin n → ℝ) :
    initialForm v s w 0 = 0 := by
  simp [initialForm]

private lemma initialForm_ne_zero {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (w : Fin n → ℝ)
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    initialForm v s w F ≠ 0 := by
  classical
  obtain ⟨α, hα, heq⟩ := exists_mem_support_gaussVal v w hF
  intro h0
  have hcoeff : (initialForm v s w F).coeff α = 0 := by rw [h0, MvPolynomial.coeff_zero]
  unfold initialForm at hcoeff
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp_rw [MvPolynomial.coeff_monomial] at hcoeff
  have hmem : α ∈ F.support.filter (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ) = gaussVal v w F) :=
    Finset.mem_filter.2 ⟨hα, heq⟩
  rw [Finset.sum_eq_single α] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    have hc : F.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hα
    have hval : v (s (-(v (F.coeff α)).untopD 0) * F.coeff α) = 0 := by
      have hr : (((v (F.coeff α)).untopD 0 : ℝ) : WithTop ℝ) = v (F.coeff α) :=
        val_untopD_coe v hc
      rw [v.map_mul, hs_val _ (valGroup_neg v (val_untopD_mem_valGroup v hc))]
      nth_rw 2 [← hr]
      rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
    exact toResidue_ne_zero_of_val_zero v hval hcoeff
  · intro β _ hβα
    simp [hβα]
  · intro h
    exact absurd hmem h

private lemma initialForm_mul {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (hs_mul : ∀ r ∈ valGroup v, ∀ r' ∈ valGroup v, s (r + r') = s r * s r')
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    (F G : MvPolynomial (Fin n) K) :
    initialForm v s w (F * G) = initialForm v s w F * initialForm v s w G := by
  by_cases hF : F = 0
  · subst hF
    simp [initialForm_zero]
  by_cases hG : G = 0
  · subst hG
    simp [initialForm_zero]
  obtain ⟨W₁, hW₁, hVF⟩ := gaussVal_mem_valGroup v hw hF
  obtain ⟨W₂, hW₂, hVG⟩ := gaussVal_mem_valGroup v hw hG
  have hinF : inAt v s w W₁ F = initialForm v s w F :=
    inAt_eq_initialForm v s hs_val hw hW₁ hVF
  have hinG : inAt v s w W₂ G = initialForm v s w G :=
    inAt_eq_initialForm v s hs_val hw hW₂ hVG
  have hmul : inAt v s w (W₁ + W₂) (F * G) = initialForm v s w F * initialForm v s w G := by
    rw [← hinF, ← hinG]
    exact inAt_mul v s hs_val hs_mul hw hW₁ hW₂ (le_of_eq hVF.symm) (le_of_eq hVG.symm)
  have hne : inAt v s w (W₁ + W₂) (F * G) ≠ 0 := by
    rw [hmul]
    exact mul_ne_zero (initialForm_ne_zero v s hs_val w hF) (initialForm_ne_zero v s hs_val w hG)
  have hge : ((W₁ + W₂ : ℝ) : WithTop ℝ) ≤ gaussVal v w (F * G) :=
    gaussVal_mul_ge v w F G W₁ W₂ (le_of_eq hVF.symm) (le_of_eq hVG.symm)
  have heq : gaussVal v w (F * G) = ((W₁ + W₂ : ℝ) : WithTop ℝ) := by
    rcases eq_or_lt_of_le hge with h | hlt
    · exact h.symm
    · exfalso
      exact hne (inAt_eq_zero_of_lt v s hs_val hw (valGroup_add v hW₁ hW₂) hlt)
  rw [← hmul]
  exact (inAt_eq_initialForm v s hs_val hw (valGroup_add v hW₁ hW₂) heq).symm

private lemma initialForm_C_s {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_zero : s 0 = 1)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (hs_mul : ∀ r ∈ valGroup v, ∀ r' ∈ valGroup v, s (r + r') = s r * s r')
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v)
    {r : ℝ} (hr : r ∈ valGroup v) :
    initialForm v s w (MvPolynomial.C (s r)) = 1 := by
  have hsr_ne : s r ≠ 0 := by
    intro h0
    have := hs_val r hr
    rw [h0, v.map_zero] at this
    exact WithTop.top_ne_coe this
  have hsupp : (MvPolynomial.C (s r) : MvPolynomial (Fin n) K).support = {0} := by
    classical
    rw [MvPolynomial.support_C, if_neg hsr_ne]
  have hgauss : gaussVal v w (MvPolynomial.C (s r)) = (r : WithTop ℝ) := by
    unfold gaussVal
    rw [hsupp, Finset.inf_singleton, MvPolynomial.coeff_C, if_pos rfl, hs_val r hr, dotWeight_zero]
    simp
  rw [← inAt_eq_initialForm v s hs_val hw hr hgauss]
  ext α
  rw [coeff_inAt, MvPolynomial.coeff_C, MvPolynomial.coeff_one]
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte, dotWeight_zero, zero_sub]
    have hmul1 : s (-r) * s r = 1 := by
      rw [← hs_mul (-r) (valGroup_neg v hr) r hr, neg_add_cancel, hs_zero]
    rw [hmul1, toResidue_one]
  · simp [Ne.symm hα, toResidue_zero]

private lemma gaussVal_C_s_mul {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (w : Fin n → ℝ) {r : ℝ} (hr : r ∈ valGroup v)
    (G : MvPolynomial (Fin n) K) :
    gaussVal v w (MvPolynomial.C (s r) * G) = (r : WithTop ℝ) + gaussVal v w G := by
  have hsr_ne : s r ≠ 0 := by
    intro h0
    have := hs_val r hr
    rw [h0, v.map_zero] at this
    exact WithTop.top_ne_coe this
  by_cases hG : G = 0
  · subst hG
    simp [gaussVal_zero]
  have hsupp : (MvPolynomial.C (s r) * G).support = G.support := by
    ext α
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hsr_ne]
  unfold gaussVal
  rw [hsupp]
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  apply le_antisymm
  · obtain ⟨α, hα, heq⟩ := Finset.exists_mem_eq_inf G.support hne
      (fun α => v (G.coeff α) + (dotWeight w α : WithTop ℝ))
    rw [heq]
    calc
      G.support.inf (fun α => v ((MvPolynomial.C (s r) * G).coeff α) + (dotWeight w α : WithTop ℝ))
          ≤ v ((MvPolynomial.C (s r) * G).coeff α) + (dotWeight w α : WithTop ℝ) := Finset.inf_le hα
      _ = (r : WithTop ℝ) + (v (G.coeff α) + (dotWeight w α : WithTop ℝ)) := by
          rw [MvPolynomial.coeff_C_mul, v.map_mul, hs_val r hr, add_assoc]
  · rw [Finset.le_inf_iff]
    intro α hα
    rw [MvPolynomial.coeff_C_mul, v.map_mul, hs_val r hr, add_assoc]
    exact add_le_add_right (Finset.inf_le hα) (r : WithTop ℝ)

private lemma initialForm_surjective {n : ℕ}
    (v : AddValuation K (WithTop ℝ)) (s : ℝ → K)
    (hs_zero : s 0 = 1)
    (hs_val : ∀ r ∈ valGroup v, v (s r) = (r : WithTop ℝ))
    (hs_mul : ∀ r ∈ valGroup v, ∀ r' ∈ valGroup v, s (r + r') = s r * s r')
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ valGroup v) :
    Function.Surjective (initialForm v s w) := by
  classical
  intro f
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, initialForm_zero]⟩
  have hlift : ∀ α : Fin n →₀ ℕ, ∃ u : K,
      (0 : WithTop ℝ) ≤ v u ∧ toResidue v u = f.coeff α ∧ (f.coeff α ≠ 0 → v u = 0) := by
    intro α
    obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (R := v.toValuation.valuationSubring) (f.coeff α)
    have hv0 : (0 : WithTop ℝ) ≤ v (u : K) := (mem_valSubring_iff v u).1 u.2
    have hres : toResidue v (u : K) = f.coeff α := by
      unfold toResidue
      rw [dif_pos u.2, hu]
    refine ⟨u, hv0, hres, fun hne => ?_⟩
    rcases eq_or_lt_of_le hv0 with h | hlt
    · exact h.symm
    · exfalso
      exact hne (hres ▸ toResidue_eq_zero_of_val_pos v hlt)
  choose u hu_nonneg hu_res hu_zero using hlift
  let F : MvPolynomial (Fin n) K :=
    ∑ α ∈ f.support, MvPolynomial.monomial α (s (-dotWeight w α) * u α)
  have hF_coeff : ∀ α, F.coeff α = if α ∈ f.support then s (-dotWeight w α) * u α else 0 := by
    intro α
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ f.support
    · rw [if_pos hα, Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro h; exact absurd hα h
    · rw [if_neg hα]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβα : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hβα]
  have hF_supp : F.support = f.support := by
    ext α
    rw [MvPolynomial.mem_support_iff, hF_coeff]
    by_cases hα : α ∈ f.support
    · simp only [hα, ↓reduceIte, iff_true]
      have hne : f.coeff α ≠ 0 := MvPolynomial.mem_support_iff.1 hα
      have hv : v (s (-dotWeight w α) * u α) = ((-dotWeight w α : ℝ) : WithTop ℝ) := by
        rw [v.map_mul, hs_val _ (valGroup_neg v (dotWeight_mem_valGroup v hw α)), hu_zero α hne,
          add_zero]
      intro h0
      rw [h0, v.map_zero] at hv
      exact WithTop.top_ne_coe hv
    · simp [hα]
  have hgauss : gaussVal v w F = (0 : WithTop ℝ) := by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.2 hf
    unfold gaussVal
    rw [hF_supp]
    apply le_antisymm
    · obtain ⟨α, hα⟩ := hne
      calc
        f.support.inf (fun α => v (F.coeff α) + (dotWeight w α : WithTop ℝ))
            ≤ v (F.coeff α) + (dotWeight w α : WithTop ℝ) := Finset.inf_le hα
        _ = (0 : WithTop ℝ) := by
            rw [hF_coeff, if_pos hα, v.map_mul,
              hs_val _ (valGroup_neg v (dotWeight_mem_valGroup v hw α)),
              hu_zero α (MvPolynomial.mem_support_iff.1 hα), add_zero, ← WithTop.coe_add,
              neg_add_cancel, WithTop.coe_zero]
    · rw [Finset.le_inf_iff]
      intro α hα
      rw [hF_coeff, if_pos hα, v.map_mul,
        hs_val _ (valGroup_neg v (dotWeight_mem_valGroup v hw α)),
        hu_zero α (MvPolynomial.mem_support_iff.1 hα), add_zero, ← WithTop.coe_add,
        neg_add_cancel, WithTop.coe_zero]
  refine ⟨F, ?_⟩
  rw [← inAt_eq_initialForm v s hs_val hw (valGroup_zero v) hgauss]
  ext α
  rw [coeff_inAt, sub_zero, hF_coeff]
  by_cases hα : α ∈ f.support
  · rw [if_pos hα, ← mul_assoc,
      ← hs_mul _ (dotWeight_mem_valGroup v hw α) _ (valGroup_neg v (dotWeight_mem_valGroup v hw α)),
      add_neg_cancel, hs_zero, one_mul, hu_res α]
  · rw [if_neg hα, mul_zero, toResidue_zero, MvPolynomial.notMem_support_iff.1 hα]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ v s hs_zero hs_val hs_mul n w hw I
  let S : Set (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring)) :=
    initialForm v s w '' (I : Set (MvPolynomial (Fin n) K))
  have hzero : (0 : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring)) ∈ S :=
    ⟨0, I.zero_mem, initialForm_zero v s w⟩
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    rintro a ⟨F, hFI, rfl⟩ b ⟨G, hGI, rfl⟩
    by_cases hF : F = 0
    · subst hF
      simpa [initialForm_zero] using ⟨G, hGI, rfl⟩
    by_cases hG : G = 0
    · subst hG
      simpa [initialForm_zero] using ⟨F, hFI, rfl⟩
    obtain ⟨W₁, hW₁, hVF⟩ := gaussVal_mem_valGroup v hw hF
    obtain ⟨W₂, hW₂, hVG⟩ := gaussVal_mem_valGroup v hw hG
    let G' : MvPolynomial (Fin n) K := MvPolynomial.C (s (W₁ - W₂)) * G
    have hG'I : G' ∈ I := I.mul_mem_left (MvPolynomial.C (s (W₁ - W₂))) hGI
    have hWsub : W₁ - W₂ ∈ valGroup v := valGroup_sub v hW₁ hW₂
    have hVG' : gaussVal v w G' = (W₁ : WithTop ℝ) := by
      rw [gaussVal_C_s_mul v s hs_val w hWsub G, hVG, ← WithTop.coe_add]
      congr 1
      ring
    have hinG' : initialForm v s w G' = initialForm v s w G := by
      rw [initialForm_mul v s hs_val hs_mul hw, initialForm_C_s v s hs_zero hs_val hs_mul hw hWsub,
        one_mul]
    rw [← hinG']
    have hsum_eq : initialForm v s w F + initialForm v s w G' = inAt v s w W₁ (F + G') := by
      rw [inAt_add v s hs_val hw hW₁ (le_of_eq hVF.symm) (le_of_eq hVG'.symm),
        inAt_eq_initialForm v s hs_val hw hW₁ hVF,
        inAt_eq_initialForm v s hs_val hw hW₁ hVG']
    rw [hsum_eq]
    have hge : (W₁ : WithTop ℝ) ≤ gaussVal v w (F + G') :=
      gaussVal_add_ge v w F G' (W₁ : WithTop ℝ) (le_of_eq hVF.symm) (le_of_eq hVG'.symm)
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [inAt_eq_initialForm v s hs_val hw hW₁ heq.symm]
      exact ⟨F + G', I.add_mem hFI hG'I, rfl⟩
    · rw [inAt_eq_zero_of_lt v s hs_val hw hW₁ hlt]
      exact hzero
  have hsmul : ∀ (f : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring)),
      ∀ g ∈ S, f * g ∈ S := by
    rintro f g ⟨G, hGI, rfl⟩
    obtain ⟨F, rfl⟩ := initialForm_surjective v s hs_zero hs_val hs_mul hw f
    exact ⟨F * G, I.mul_mem_left F hGI, initialForm_mul v s hs_val hs_mul hw F G⟩
  let J : Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.toValuation.valuationSubring)) :=
    { carrier := S
      add_mem' := fun {a b} ha hb => hadd a ha b hb
      zero_mem' := hzero
      smul_mem' := fun f {g} hg => hsmul f g hg }
  have hspan : Ideal.span S = J := Ideal.span_eq J
  rw [hspan]
  rfl
