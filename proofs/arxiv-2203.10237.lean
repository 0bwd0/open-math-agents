import OMAStatements.S_arxiv_2203_10237
-- Credit: @Oceanswave

/-!
In the quotient of `MvPolynomial (ι × κ) R` by the Boolean and matching-conflict ideal,
the partial-bijection monomials of size at most `t` are linearly independent (via
evaluation on indicator vectors of matchings and strong induction on subset size) and
span the image of polynomials of total degree at most `t`.
-/

open MvPolynomial
open OMA.S_arxiv_2203_10237 (IsMatching matchingIdeal matchingMonomial)

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10237.main := by
  intro R ι κ _ _ _ _ t
  classical
  dsimp only
  let I := matchingIdeal R ι κ
  let v : {s : Finset (ι × κ) // IsMatching s ∧ s.card ≤ t} →
      MvPolynomial (ι × κ) R ⧸ I := fun s => matchingMonomial (R := R) s.val
  have hker : ∀ (M : Finset (ι × κ)), IsMatching M →
      ∀ p ∈ I, aeval (R := R) (fun e : ι × κ => if e ∈ M then (1 : R) else 0) p = 0 := by
    intro M hM p hp
    let φ : MvPolynomial (ι × κ) R →ₐ[R] R :=
      aeval (fun e : ι × κ => if e ∈ M then (1 : R) else 0)
    have hsub : I ≤ RingHom.ker φ.toRingHom := by
      unfold I matchingIdeal
      rw [Ideal.span_le]
      rintro q (⟨e, rfl⟩ | ⟨e, f, hne, hconf, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [φ, map_sub, map_pow]
        by_cases he : e ∈ M <;> simp [he]
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [φ, map_mul]
        by_cases he : e ∈ M
        · have hf : f ∉ M := fun hf => by
            have h := hM e he f hf hne
            rcases hconf with h1 | h2
            · exact h.1 h1
            · exact h.2 h2
          simp [he, hf]
        · simp [he]
    exact RingHom.mem_ker.mp (hsub hp)
  have heval : ∀ (M : Finset (ι × κ)) (hM : IsMatching M) (s : Finset (ι × κ)),
      Ideal.Quotient.liftₐ I
        (aeval (fun e : ι × κ => if e ∈ M then (1 : R) else 0)) (hker M hM)
        (matchingMonomial (R := R) s) = if s ⊆ M then (1 : R) else 0 := by
    intro M hM s
    change (aeval (fun e : ι × κ => if e ∈ M then (1 : R) else 0))
      (∏ e ∈ s, (X e : MvPolynomial (ι × κ) R)) = if s ⊆ M then (1 : R) else 0
    rw [map_prod]
    simp_rw [aeval_X]
    by_cases hsub : s ⊆ M
    · rw [if_pos hsub]
      exact Finset.prod_eq_one fun e he => if_pos (hsub he)
    · rw [if_neg hsub]
      have hex : ∃ e ∈ s, e ∉ M := by
        by_contra hall
        exact hsub fun e he => by
          by_contra heM
          exact hall ⟨e, he, heM⟩
      rcases hex with ⟨e, hes, heM⟩
      exact Finset.prod_eq_zero hes (if_neg heM)
  have hlin : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro S g hsum
    have hzero : ∀ n : ℕ, ∀ x ∈ S, x.val.card = n → g x = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro x hx hcard
        let evalX := Ideal.Quotient.liftₐ I
          (aeval (fun e : ι × κ => if e ∈ x.val then (1 : R) else 0)) (hker x.val x.2.1)
        have h0 : evalX (∑ y ∈ S, g y • v y) = 0 := by rw [hsum, map_zero]
        rw [map_sum, Finset.sum_eq_single_of_mem x hx] at h0
        · dsimp only [evalX, v] at h0
          rw [map_smul, smul_eq_mul, heval x.val x.2.1 x.val,
            if_pos Finset.Subset.rfl, mul_one] at h0
          exact h0
        · intro y hy hyx
          dsimp only [evalX, v]
          rw [map_smul, smul_eq_mul, heval x.val x.2.1 y.val]
          by_cases hsub : y.val ⊆ x.val
          · have hlt : y.val.card < n := by
              rw [← hcard]
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hyx (Subtype.ext heq)⟩)
            rw [ih y.val.card hlt y hy rfl, zero_mul]
          · rw [if_neg hsub, mul_zero]
    intro x hx
    exact hzero x.val.card x hx rfl
  have hpow : ∀ (e : ι × κ) (k : ℕ), 0 < k →
      Ideal.Quotient.mk I (X e ^ k : MvPolynomial (ι × κ) R) = Ideal.Quotient.mk I (X e) := by
    intro e k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => rw [pow_one]
      | succ m =>
        rw [pow_succ, map_mul, ih (Nat.succ_pos m), ← map_mul, ← sq]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Or.inl ⟨e, rfl⟩))
  refine ⟨hlin, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine ⟨∏ e ∈ s.val, X e, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    calc (∏ e ∈ s.val, (X e : MvPolynomial (ι × κ) R)).totalDegree
        ≤ ∑ e ∈ s.val, (X e : MvPolynomial (ι × κ) R).totalDegree :=
          totalDegree_finsetProd s.val _
      _ = ∑ _e ∈ s.val, 1 := Finset.sum_congr rfl fun e _ => totalDegree_X e
      _ = s.val.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ t := s.2.2
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
    change (Ideal.Quotient.mkₐ R I) p ∈ Submodule.span R (Set.range v)
    rw [as_sum p, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [monomial_eq, ← smul_eq_C_mul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    change Ideal.Quotient.mk I (∏ e ∈ d.support, (X e : MvPolynomial (ι × κ) R) ^ d e) ∈
      Submodule.span R (Set.range v)
    have heq : Ideal.Quotient.mk I (∏ e ∈ d.support, (X e : MvPolynomial (ι × κ) R) ^ d e) =
        matchingMonomial (R := R) d.support := by
      unfold matchingMonomial
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun e he =>
        hpow e (d e) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
    rw [heq]
    by_cases hm : IsMatching d.support
    · have hdeg : d.sum (fun _ k => k) ≤ t :=
        (Finset.le_sup (f := fun s : (ι × κ) →₀ ℕ => s.sum fun _ e => e) hd).trans hp
      have hcard : d.support.card ≤ t := by
        calc d.support.card = ∑ _e ∈ d.support, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ e ∈ d.support, d e :=
              Finset.sum_le_sum fun e he => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
          _ = d.sum (fun _ k => k) := rfl
          _ ≤ t := hdeg
      exact Submodule.subset_span ⟨⟨d.support, hm, hcard⟩, rfl⟩
    · have hpair : ∃ e ∈ d.support, ∃ f ∈ d.support, e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2) := by
        by_contra hall
        apply hm
        intro e he f hf hne
        constructor
        · intro h1; exact hall ⟨e, he, f, hf, hne, Or.inl h1⟩
        · intro h2; exact hall ⟨e, he, f, hf, hne, Or.inr h2⟩
      rcases hpair with ⟨e, he, f, hf, hne, hconf⟩
      have hmemI : (∏ g ∈ d.support, (X g : MvPolynomial (ι × κ) R)) ∈ I := by
        have hf' : f ∈ d.support.erase e := Finset.mem_erase.mpr ⟨hne.symm, hf⟩
        rw [← Finset.mul_prod_erase d.support _ he,
          ← Finset.mul_prod_erase (d.support.erase e) _ hf', ← mul_assoc]
        exact I.mul_mem_right _ (Ideal.subset_span (Or.inr ⟨e, f, hne, hconf, rfl⟩))
      have hzero : matchingMonomial (R := R) d.support = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmemI
      rw [hzero]
      exact Submodule.zero_mem _
