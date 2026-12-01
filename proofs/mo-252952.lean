import OMAStatements.S_mo_252952

open scoped BigOperators Classical
open OMA.S_mo_252952

private lemma labelings_pos (V : Type) (k : ℕ) : 0 < labelings V k := by
  unfold labelings
  split_ifs
  · exact Nat.factorial_pos k
  · exact zero_lt_one

private lemma isEmpty_sym2_of_isEmpty {V : Type} [IsEmpty V] : IsEmpty (Sym2 V) :=
  ⟨fun s => Sym2.ind (fun x _ => IsEmpty.false x) s⟩

private lemma card_coloring_eq (V : Type) (E : Finset (Sym2 V)) (k : ℕ) :
    Nat.card (Coloring E k) = factorizationCount E k * labelings V k := by
  by_cases hV : Nonempty V
  · have hlab : labelings V k = k.factorial := by simp [labelings, hV]
    obtain ⟨v⟩ := hV
    have hfree : ∀ (σ : Equiv.Perm (Fin k)) (c : Coloring E k), σ • c = c → σ = 1 := by
      intro σ c hσ
      apply Equiv.ext
      intro i
      have hcnt : incidentCount E (fun e => c.1 e = i) v = 2 := c.2 v i
      have hne : ∃ e : E, degreeContribution (v ∈ e.val ∧ c.1 e = i) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hzero : incidentCount E (fun e => c.1 e = i) v = 0 :=
          Finset.sum_eq_zero fun e _ => hnone e
        omega
      obtain ⟨e, he⟩ := hne
      have hmem : c.1 e = i := by
        unfold degreeContribution at he
        split_ifs at he with h
        · exact h.2
        · contradiction
      have hσe : (σ • c).1 e = c.1 e := congrFun (congrArg Subtype.val hσ) e
      change σ (c.1 e) = c.1 e at hσe
      rw [hmem] at hσe
      exact hσe
    let Q := MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k)
    let r := MulAction.orbitRel (Equiv.Perm (Fin k)) (Coloring E k)
    have hrel : ∀ c : Coloring E k, ∃ σ : Equiv.Perm (Fin k),
        σ • (@Quotient.out _ r (Quotient.mk r c)) = c := by
      intro c
      have hq : r (@Quotient.out _ r (Quotient.mk r c)) c :=
        Quotient.exact (Quotient.out_eq (Quotient.mk r c))
      obtain ⟨σ, hσ⟩ := hq
      exact ⟨σ⁻¹, by rw [← hσ, inv_smul_smul]⟩
    let eqv : Coloring E k ≃ Q × Equiv.Perm (Fin k) :=
      { toFun := fun c => (Quotient.mk r c, Classical.choose (hrel c))
        invFun := fun p => p.2 • @Quotient.out _ r p.1
        left_inv := fun c => Classical.choose_spec (hrel c)
        right_inv := fun ⟨q, σ⟩ => by
          have hq : Quotient.mk r (σ • @Quotient.out _ r q) = q := by
            trans Quotient.mk r (@Quotient.out _ r q)
            · exact Quotient.sound ⟨σ, rfl⟩
            · exact Quotient.out_eq q
          apply Prod.ext hq
          · let τ := Classical.choose (hrel (σ • @Quotient.out _ r q))
            have hq_out : @Quotient.out _ r (Quotient.mk r (σ • @Quotient.out _ r q)) =
                @Quotient.out _ r q := congrArg (@Quotient.out _ r) hq
            have h1 : τ • @Quotient.out _ r q = σ • @Quotient.out _ r q := by
              have h1' := Classical.choose_spec (hrel (σ • @Quotient.out _ r q))
              change τ • @Quotient.out _ r (Quotient.mk r (σ • @Quotient.out _ r q)) =
                σ • @Quotient.out _ r q at h1'
              rwa [hq_out] at h1'
            have h2 : (τ⁻¹ * σ) • @Quotient.out _ r q = @Quotient.out _ r q := by
              rw [mul_smul, ← h1, inv_smul_smul]
            exact inv_mul_eq_one.mp (hfree _ _ h2) }
    rw [hlab, factorizationCount, Nat.card_congr eqv, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  · rw [not_nonempty_iff] at hV
    have hsym : IsEmpty (Sym2 V) := isEmpty_sym2_of_isEmpty
    have hE : IsEmpty E := ⟨fun e => hsym.false e.1⟩
    have hsub : Subsingleton (Coloring E k) :=
      ⟨fun c₁ c₂ => Subtype.ext (funext fun e => hE.elim e)⟩
    have hne : Nonempty (Coloring E k) :=
      ⟨⟨fun e => hE.elim e, fun v => hV.elim v⟩⟩
    have hlab : labelings V k = 1 := by simp [labelings, not_nonempty_iff.mpr hV]
    rw [factorizationCount, hlab, mul_one]
    have hsubQ : Subsingleton (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k)) :=
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y =>
        congrArg (Quotient.mk _) (Subsingleton.elim x y)⟩
    have hneQ : Nonempty (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k)) :=
      ⟨Quotient.mk _ hne.some⟩
    rw [@Nat.card_unique _ hne hsub, @Nat.card_unique _ hneQ hsubQ]

private lemma regular_edgeFinset_of_regular {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hG : ∀ v, G.degree v = 2 * k) :
    Regular G.edgeFinset k := by
  intro v
  unfold incidentCount degreeContribution
  simp only [and_true]
  rw [Finset.sum_coe_sort (s := G.edgeFinset) (f := fun e => if v ∈ e then (1 : ℕ) else 0)]
  rw [Finset.sum_boole, Nat.cast_id]
  have hflt : G.edgeFinset.filter (fun e => v ∈ e) = G.incidenceFinset v := by
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, and_comm]
  rw [hflt, SimpleGraph.card_incidenceFinset_eq_degree, hG v]

private lemma prod_monomial_one {ι σ : Type} [Fintype ι] [DecidableEq σ] (f : ι → σ →₀ ℕ) :
    (∏ i : ι, (MvPolynomial.monomial (f i) (1 : ℕ))) =
      MvPolynomial.monomial (∑ i : ι, f i) (1 : ℕ) := by
  refine Finset.univ.induction_on ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]

private lemma prod_sum_const {ι κ R : Type} [Fintype ι] [Fintype κ] [CommSemiring R]
    (f : ι → κ → R) :
    (∏ i : ι, ∑ j : κ, f i j) = ∑ p : ι → κ, ∏ i : ι, f i (p i) :=
  Fintype.prod_sum f

private lemma coeff_prod_edgePolynomial {V : Type} [Fintype V] (E : Finset (Sym2 V)) (k r : ℕ) :
    MvPolynomial.coeff (quota (V := V) k r) (∏ e ∈ E, edgePolynomial k r e) =
      if Regular E k then Nat.card (Coloring E k) ^ r else 0 := by
  have hprod : (∏ e ∈ E, edgePolynomial k r e) =
      ∑ p : E → Fin r → Fin k, MvPolynomial.monomial (∑ e : E, edgeExponent k r e.1 (p e)) 1 := by
    rw [← Finset.prod_coe_sort E (edgePolynomial k r)]
    simp only [edgePolynomial]
    rw [prod_sum_const]
    simp_rw [prod_monomial_one]
    convert rfl
  rw [hprod, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole, Nat.cast_id]
  have hiff : ∀ p : E → Fin r → Fin k,
      (∑ e : E, edgeExponent k r e.1 (p e) = quota (V := V) k r) ↔
        (Regular E k ∧ ∀ a : Fin r, ∀ v b, incidentCount E (fun e => p e a = b) v = 2) := by
    intro p
    rw [DFunLike.ext_iff]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, edgeExponent, quota,
      Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro v
        exact h (v, .inl ())
      · intro a v b
        exact h (v, .inr (a, b))
    · rintro ⟨hreg, hcol⟩ ⟨v, i⟩
      rcases i with ⟨_⟩ | ⟨a, b⟩
      · exact hreg v
      · exact hcol a v b
  have hfilt : (Finset.univ.filter fun p : E → Fin r → Fin k =>
      ∑ e : E, edgeExponent k r e.1 (p e) = quota (V := V) k r).card =
      if Regular E k then Nat.card (Coloring E k) ^ r else 0 := by
    split_ifs with hreg
    · have hsub : (Finset.univ.filter fun p : E → Fin r → Fin k =>
          ∑ e : E, edgeExponent k r e.1 (p e) = quota (V := V) k r) =
          (Finset.univ.filter fun p : E → Fin r → Fin k =>
            ∀ a : Fin r, ∀ v b, incidentCount E (fun e => p e a = b) v = 2) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hiff p).trans ⟨fun h => h.2, fun h => ⟨hreg, h⟩⟩
      rw [hsub]
      let eqv : {p : E → Fin r → Fin k // ∀ a v b, incidentCount E (fun e => p e a = b) v = 2} ≃
          (Fin r → Coloring E k) :=
        { toFun := fun ⟨p, hp⟩ a => ⟨fun e => p e a, hp a⟩
          invFun := fun q => ⟨fun e a => (q a).1 e, fun a => (q a).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin,
        Nat.card_eq_fintype_card]
    · suffices hEmpty : (Finset.univ.filter fun p : E → Fin r → Fin k =>
          ∑ e : E, edgeExponent k r e.1 (p e) = quota (V := V) k r) = ∅ by
        rw [hEmpty, Finset.card_empty]
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hp
      exact hreg ((hiff p).mp hp).1
  exact hfilt

theorem OMA.solution : type_of% @OMA.S_mo_252952.main := by
  intro V _ k
  refine ⟨?_, ?_⟩
  · intro G hG
    have hreg := regular_edgeFinset_of_regular G k hG
    rw [coeff_prod_edgePolynomial G.edgeFinset k 1, if_pos hreg, pow_one,
      card_coloring_eq V G.edgeFinset k, Nat.mul_div_cancel _ (labelings_pos V k)]
  · intro r
    have hprod : (∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, (edgePolynomial k r e + 1)) =
        ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, ∏ e ∈ E, edgePolynomial k r e := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun E _ => ?_
      simp
    rw [hprod, MvPolynomial.coeff_sum]
    simp_rw [coeff_prod_edgePolynomial _ k r]
    rw [← Finset.sum_filter (f := fun E => Nat.card (Coloring E k) ^ r)]
    have hsum : (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset.filter (fun E => Regular E k),
          Nat.card (Coloring E k) ^ r) =
        (∑ E ∈ regularEdgeSets V k, factorizationCount E k ^ r) * labelings V k ^ r := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [card_coloring_eq V E k, mul_pow]
    rw [hsum, Nat.mul_div_cancel _ (pow_pos (labelings_pos V k) r)]
