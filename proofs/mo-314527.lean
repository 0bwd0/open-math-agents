import OMAStatements.S_mo_314527

open scoped BigOperators

namespace OMA.S_mo_314527_proof

private lemma card_pair_eq_choose_two (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {e : Sym2 α // ¬ e.IsDiag} = (Fintype.card α).choose 2 := by
  classical
  have hdiag : Fintype.card {e : Sym2 α // e.IsDiag} = Fintype.card α := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun e => e.1.out.1
        invFun := fun a => ⟨s(a, a), Sym2.mk_isDiag_iff.mpr rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro ⟨e, he⟩
      ext1
      rcases e with ⟨a, b⟩
      have hab : a = b := Sym2.mk_isDiag_iff.mp he
      subst hab
      have hout : s(s(a, a).out.1, s(a, a).out.2) = s(a, a) := Quot.out_eq s(a, a)
      have heq : s(a, a).out.1 = s(a, a).out.2 :=
        Sym2.mk_isDiag_iff.mp (Eq.mp (congrArg Sym2.IsDiag hout.symm) he)
      have h1 : s(s(a, a).out.1, s(a, a).out.1) = s(s(a, a).out.1, s(a, a).out.2) := by rw [← heq]
      exact h1.trans hout
    · intro a
      have hout : s(s(a, a).out.1, s(a, a).out.2) = s(a, a) := Quot.out_eq s(a, a)
      rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  rw [Fintype.card_subtype_compl, Sym2.card, hdiag]
  have hrec : (Fintype.card α + 1).choose 2 = (Fintype.card α).choose 2 + Fintype.card α := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (Fintype.card α) 1
  omega

private lemma perm_transitive_on_pair {n : ℕ} (p₁ p₂ : OMA.S_mo_314527.Pair n) :
    ∃ τ : Equiv.Perm (Fin n), OMA.S_mo_314527.relabelPair τ p₁ = p₂ := by
  rcases p₁ with ⟨e₁, he₁⟩
  rcases p₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have hne₁ : a₁ ≠ b₁ := fun h => he₁ (Sym2.mk_isDiag_iff.mpr h)
  have hne₂ : a₂ ≠ b₂ := fun h => he₂ (Sym2.mk_isDiag_iff.mpr h)
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a₁ a₂
  let b' : Fin n := τ₁ b₁
  have hb'_ne : b' ≠ a₂ := by
    intro h
    apply hne₁
    apply τ₁.injective
    calc τ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
      _ = b' := h.symm
      _ = τ₁ b₁ := rfl
  let τ : Equiv.Perm (Fin n) := Equiv.swap b' b₂ * τ₁
  refine ⟨τ, ?_⟩
  ext1
  have hτa : τ a₁ = a₂ := by
    change Equiv.swap b' b₂ (τ₁ a₁) = a₂
    have h1 : τ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hb'_ne.symm hne₂
  have hτb : τ b₁ = b₂ := by
    change Equiv.swap b' b₂ b' = b₂
    exact Equiv.swap_apply_left b' b₂
  simp [OMA.S_mo_314527.relabelPair, hτa, hτb]

private lemma relabelPair_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (p : OMA.S_mo_314527.Pair n) :
    OMA.S_mo_314527.relabelPair (σ * τ) p =
      OMA.S_mo_314527.relabelPair σ (OMA.S_mo_314527.relabelPair τ p) := by
  ext1
  rcases p with ⟨e, _⟩
  induction e using Sym2.ind with | _ a b =>
  simp [OMA.S_mo_314527.relabelPair, Equiv.Perm.mul_apply]

private lemma relabelPair_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (OMA.S_mo_314527.relabelPair σ) := by
  refine ⟨fun p₁ p₂ h => ?_, fun p => ?_⟩
  · have h1 := congrArg (OMA.S_mo_314527.relabelPair σ⁻¹) h
    rw [← relabelPair_mul, ← relabelPair_mul, inv_mul_cancel] at h1
    simpa [OMA.S_mo_314527.relabelPair, Sym2.map_id] using h1
  · refine ⟨OMA.S_mo_314527.relabelPair σ⁻¹ p, ?_⟩
    rw [← relabelPair_mul, mul_inv_cancel]
    ext1
    simp [OMA.S_mo_314527.relabelPair]

private lemma expectedRevenue_eq {n : ℕ} (hn : 2 ≤ n)
    (fixed relabeled : OMA.S_mo_314527.Pair n → ℝ) :
    OMA.S_mo_314527.expectedRevenue fixed relabeled =
      (∑ p : OMA.S_mo_314527.Pair n, fixed p) *
        (∑ q : OMA.S_mo_314527.Pair n, relabeled q) / (n.choose 2 : ℝ) := by
  have hcard_pair : Fintype.card (OMA.S_mo_314527.Pair n) = n.choose 2 := by
    simpa using card_pair_eq_choose_two (Fin n)
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hsum_const : ∀ p₀ p₁ : OMA.S_mo_314527.Pair n,
      (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p₀)) =
        (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p₁)) := by
    intro p₀ p₁
    obtain ⟨τ, hτ⟩ := perm_transitive_on_pair p₁ p₀
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change relabeled (OMA.S_mo_314527.relabelPair σ p₀) =
      relabeled (OMA.S_mo_314527.relabelPair (σ * τ) p₁)
    rw [relabelPair_mul, hτ]
  have h_all : ∀ p₀ : OMA.S_mo_314527.Pair n,
      (n.choose 2 : ℝ) * (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p₀)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ q : OMA.S_mo_314527.Pair n, relabeled q) := by
    intro p₀
    calc (n.choose 2 : ℝ) *
          (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p₀))
        = ∑ _p : OMA.S_mo_314527.Pair n,
            (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p₀)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_pair, nsmul_eq_mul]
      _ = ∑ p : OMA.S_mo_314527.Pair n,
            (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p)) := by
          refine Finset.sum_congr rfl fun p _ => hsum_const p₀ p
      _ = ∑ σ : Equiv.Perm (Fin n),
            (∑ p : OMA.S_mo_314527.Pair n, relabeled (OMA.S_mo_314527.relabelPair σ p)) :=
          Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin n), (∑ q : OMA.S_mo_314527.Pair n, relabeled q) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact Fintype.sum_bijective (OMA.S_mo_314527.relabelPair σ) (relabelPair_bijective σ)
            _ _ fun _ => rfl
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ q : OMA.S_mo_314527.Pair n, relabeled q) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_single : ∀ p : OMA.S_mo_314527.Pair n,
      (∑ σ : Equiv.Perm (Fin n), relabeled (OMA.S_mo_314527.relabelPair σ p)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (∑ q : OMA.S_mo_314527.Pair n, relabeled q) / (n.choose 2 : ℝ) := by
    intro p
    rw [eq_div_iff hchoose_pos.ne']
    linarith [h_all p]
  dsimp [OMA.S_mo_314527.expectedRevenue]
  rw [Finset.sum_comm]
  have h1 : (∑ p : OMA.S_mo_314527.Pair n, ∑ σ : Equiv.Perm (Fin n),
      fixed p * relabeled (OMA.S_mo_314527.relabelPair σ p)) =
      ∑ p : OMA.S_mo_314527.Pair n, fixed p *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (∑ q : OMA.S_mo_314527.Pair n, relabeled q) / (n.choose 2 : ℝ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, h_single p]
  rw [h1, ← Finset.sum_mul]
  field_simp [hperm_pos.ne', hchoose_pos.ne']

private lemma sum_edgeIndicator_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.edgeIndicator G p) = (G.edgeSet.ncard : ℝ) := by
  classical
  have h_ind : (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.edgeIndicator G p) =
      (Fintype.card {p : OMA.S_mo_314527.Pair n // p.val ∈ G.edgeSet} : ℝ) := by
    simp only [OMA.S_mo_314527.edgeIndicator, Finset.sum_boole, Fintype.card_subtype]
  rw [h_ind]
  congr 1
  have hcard : Fintype.card {p : OMA.S_mo_314527.Pair n // p.val ∈ G.edgeSet} =
      Fintype.card G.edgeSet := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun p => ⟨p.1.val, p.2⟩
        invFun := fun e => ⟨⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩, e.2⟩
        left_inv := fun p => by ext; rfl
        right_inv := fun e => by ext; rfl }
  rw [hcard, Set.ncard_eq_toFinset_card', Set.toFinset_card]

private lemma sum_monoIndicator_eq {n k : ℕ} (c : Fin n → Fin k) :
    (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p) =
      ∑ i : Fin k, ((Fintype.card {x : Fin n // c x = i}).choose 2 : ℝ) := by
  classical
  have h_pt : ∀ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p =
      ∑ i : Fin k, if ∀ x ∈ p.val, c x = i then (1 : ℝ) else 0 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    simp only [OMA.S_mo_314527.monoIndicator, Sym2.map_mk, Sym2.mk_isDiag_iff]
    by_cases hab : c a = c b
    · rw [if_pos hab, Finset.sum_eq_single (c a)]
      · rw [if_pos]
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> [rfl; exact hab.symm]
      · intro i _ hi
        rw [if_neg]
        intro hcol
        exact hi (hcol a (by simp)).symm
      · intro hmem; exact absurd (Finset.mem_univ (c a)) hmem
    · rw [if_neg hab]
      refine (Finset.sum_eq_zero fun i _ => if_neg ?_).symm
      intro hcol
      exact hab ((hcol a (by simp)).trans (hcol b (by simp)).symm)
  calc (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p)
      = ∑ p : OMA.S_mo_314527.Pair n, ∑ i : Fin k,
          if ∀ x ∈ p.val, c x = i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun p _ => h_pt p
    _ = ∑ i : Fin k, ∑ p : OMA.S_mo_314527.Pair n,
          if ∀ x ∈ p.val, c x = i then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, ((Fintype.card {x : Fin n // c x = i}).choose 2 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h_fib : (∑ p : OMA.S_mo_314527.Pair n,
            if ∀ x ∈ p.val, c x = i then (1 : ℝ) else 0) =
            (Fintype.card {p : OMA.S_mo_314527.Pair n // ∀ x ∈ p.val, c x = i} : ℝ) := by
          simp only [Finset.sum_boole, Fintype.card_subtype]
        rw [h_fib]
        have hcard : Fintype.card {p : OMA.S_mo_314527.Pair n // ∀ x ∈ p.val, c x = i} =
            Fintype.card {e : Sym2 {x : Fin n // c x = i} // ¬ e.IsDiag} := by
          refine Fintype.card_congr (α := {p : OMA.S_mo_314527.Pair n // ∀ x ∈ p.val, c x = i})
            (β := {e : Sym2 {x : Fin n // c x = i} // ¬ e.IsDiag}) ?_
          refine
            { toFun := fun ⟨⟨e, he⟩, hcol⟩ =>
                ⟨s(⟨e.out.1, hcol _ (by
                    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
                    exact Eq.mp (congrArg (e.out.1 ∈ ·) hout) (Sym2.mem_iff.mpr (Or.inl rfl)))⟩,
                  ⟨e.out.2, hcol _ (by
                    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
                    exact Eq.mp (congrArg (e.out.2 ∈ ·) hout) (Sym2.mem_iff.mpr (Or.inr rfl)))⟩), fun h => by
                  apply he
                  have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
                  rw [← hout, Sym2.mk_isDiag_iff]
                  exact congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)⟩
              invFun := fun ⟨e, he⟩ =>
                ⟨⟨e.map Subtype.val, fun h => by
                  apply he
                  rcases Quot.exists_rep e with ⟨⟨a, b⟩, hab⟩
                  subst hab
                  rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
                  exact Sym2.mk_isDiag_iff.mpr (Subtype.ext h)⟩, fun x hx => by
                  rcases Quot.exists_rep e with ⟨⟨a, b⟩, hab⟩
                  subst hab
                  dsimp only at hx
                  rw [Sym2.map_mk, Sym2.mem_iff] at hx
                  rcases hx with rfl | rfl <;> [exact a.2; exact b.2]⟩
              left_inv := fun ⟨⟨e, he⟩, hcol⟩ => by
                ext1; ext1
                simp only [Sym2.map_mk]
                exact Quot.out_eq e
              right_inv := fun ⟨e, he⟩ => by
                rcases Quot.exists_rep e with ⟨⟨a, b⟩, hab⟩
                subst hab
                ext1
                have hout : s(s(a.1, b.1).out.1, s(a.1, b.1).out.2) = s(a.1, b.1) := Quot.out_eq _
                rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩) }
        rw [hcard]
        exact_mod_cast card_pair_eq_choose_two {x : Fin n // c x = i}

private lemma color_fiber_card {n k : ℕ} (hk : 0 < k) (i : Fin k) :
    Fintype.card {x : Fin n // OMA.S_mo_314527.color hk x = i} =
      n / k + if i.val < n % k then 1 else 0 := by
  let m := n / k + if i.val < n % k then 1 else 0
  refine (Fintype.card_congr (α := {x : Fin n // OMA.S_mo_314527.color hk x = i}) (β := Fin m) ?_).trans
    (Fintype.card_fin m)
  refine
    { toFun := fun x => ⟨x.1.val / k, by
        have hlt : x.1.val < n := x.1.isLt
        have hmod : x.1.val % k = i.val := congrArg Fin.val x.2
        have hdiv : x.1.val = k * (x.1.val / k) + i.val := by
          rw [← hmod, Nat.div_add_mod]
        have hn : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
        dsimp [m]
        split_ifs with h
        · by_contra hge
          have hq : n / k + 1 ≤ x.1.val / k := Nat.le_of_not_lt hge
          have : k * (n / k + 1) ≤ k * (x.1.val / k) := Nat.mul_le_mul_left k hq
          have : n < k * (x.1.val / k) + i.val := by
            have := Nat.mod_lt n hk
            nlinarith
          omega
        · by_contra hge
          have hq : n / k ≤ x.1.val / k := Nat.le_of_not_lt hge
          have hle : n % k ≤ i.val := Nat.le_of_not_lt h
          have : k * (n / k) ≤ k * (x.1.val / k) := Nat.mul_le_mul_left k hq
          omega⟩
      invFun := fun q => ⟨⟨k * q.1 + i.val, by
        have hq : q.1 < m := q.isLt
        have hn : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
        dsimp [m] at hq
        split_ifs at hq with h
        · have : q.1 ≤ n / k := Nat.lt_succ_iff.mp hq
          have : k * q.1 ≤ k * (n / k) := Nat.mul_le_mul_left k this
          omega
        · have hle : q.1 + 1 ≤ n / k := hq
          have hmul : k * (q.1 + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k hle
          have hmul' : k * q.1 + k ≤ k * (n / k) := by simpa [mul_add, mul_one] using hmul
          have hi : i.val < k := i.isLt
          omega⟩, by
        ext
        change (k * q.1 + i.val) % k = i.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]⟩
      left_inv := fun ⟨⟨x, hx⟩, hcol⟩ => by
        ext
        have hmod : x % k = i.val := congrArg Fin.val hcol
        simpa [← hmod] using Nat.div_add_mod x k
      right_inv := fun ⟨q, hq⟩ => by
        ext
        change (k * q + i.val) / k = q
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero] }

private lemma sum_choose_two_min {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) :
    ∑ i : Fin k, (Fintype.card {x : Fin n // OMA.S_mo_314527.color hk x = i}).choose 2 ≤
      ∑ i : Fin k, (Fintype.card {x : Fin n // c x = i}).choose 2 := by
  let s : Fin k → ℕ := fun i => Fintype.card {x : Fin n // c x = i}
  let s₀ : Fin k → ℕ := fun i => Fintype.card {x : Fin n // OMA.S_mo_314527.color hk x = i}
  have hs_sum : ∑ i : Fin k, s i = n := by
    have h := Fintype.card_sigma (α := fun i : Fin k => {x : Fin n // c x = i})
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv c), Fintype.card_fin] at h
    exact h.symm
  have hs0_sum : ∑ i : Fin k, s₀ i = n := by
    have h := Fintype.card_sigma (α := fun i : Fin k => {x : Fin n // OMA.S_mo_314527.color hk x = i})
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (OMA.S_mo_314527.color hk)), Fintype.card_fin] at h
    exact h.symm
  let q : ℤ := (n / k : ℕ)
  have hint_le : ∀ a : ℤ, 2 * q * a - q * (q + 1) ≤ a * (a - 1) := by
    intro a
    have hnonneg : 0 ≤ (a - q) * (a - q - 1) := by
      rcases le_or_gt a q with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hint_eq : ∀ i : Fin k, ((s₀ i : ℤ)) * ((s₀ i : ℤ) - 1) = 2 * q * (s₀ i : ℤ) - q * (q + 1) := by
    intro i
    have hcard : s₀ i = n / k + if i.val < n % k then 1 else 0 := color_fiber_card hk i
    have h_or : (s₀ i : ℤ) = q ∨ (s₀ i : ℤ) = q + 1 := by
      rw [hcard]
      split_ifs <;> simp [q]
    rcases h_or with h | h <;> rw [h] <;> ring
  have h2_choose : ∀ m : ℕ, 2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      have hdiv : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(2 * r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have hnat : 2 * ((m + 1).choose 2) = (m + 1) * m := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' hdiv
      have hz : ((2 * ((m + 1).choose 2) : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) :=
        congrArg Nat.cast hnat
      push_cast at hz ⊢
      linarith
  have h_sum_le : ∑ i : Fin k, 2 * ((s₀ i).choose 2 : ℤ) ≤ ∑ i : Fin k, 2 * ((s i).choose 2 : ℤ) := by
    have hs0_z : (∑ i : Fin k, (s₀ i : ℤ)) = (n : ℤ) := by exact_mod_cast hs0_sum
    have hs_z : (∑ i : Fin k, (s i : ℤ)) = (n : ℤ) := by exact_mod_cast hs_sum
    calc ∑ i : Fin k, 2 * ((s₀ i).choose 2 : ℤ)
        = ∑ i : Fin k, ((s₀ i : ℤ) * ((s₀ i : ℤ) - 1)) := by
          refine Finset.sum_congr rfl fun i _ => h2_choose (s₀ i)
      _ = ∑ i : Fin k, (2 * q * (s₀ i : ℤ) - q * (q + 1)) := by
          refine Finset.sum_congr rfl fun i _ => hint_eq i
      _ = 2 * q * (∑ i : Fin k, (s₀ i : ℤ)) - ∑ _i : Fin k, q * (q + 1) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 2 * q * (∑ i : Fin k, (s i : ℤ)) - ∑ _i : Fin k, q * (q + 1) := by
          rw [hs0_z, hs_z]
      _ = ∑ i : Fin k, (2 * q * (s i : ℤ) - q * (q + 1)) := by
          rw [Finset.sum_sub_distrib]; congr 1; rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin k, ((s i : ℤ) * ((s i : ℤ) - 1)) := by
          refine Finset.sum_le_sum fun i _ => hint_le (s i : ℤ)
      _ = ∑ i : Fin k, 2 * ((s i).choose 2 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => (h2_choose (s i)).symm
  have h_z : (∑ i : Fin k, ((s₀ i).choose 2 : ℤ)) ≤ ∑ i : Fin k, ((s i).choose 2 : ℤ) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
    linarith
  exact_mod_cast h_z

end OMA.S_mo_314527_proof

open OMA.S_mo_314527_proof in
theorem OMA.solution : type_of% @OMA.S_mo_314527.main := by
  intro n k m hk hkn hnm
  have hn2 : 2 ≤ n := by omega
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn2
  have hcard_pair : (Fintype.card (OMA.S_mo_314527.Pair n) : ℝ) = (n.choose 2 : ℝ) := by
    have h1 : Fintype.card (OMA.S_mo_314527.Pair n) = n.choose 2 := by
      simpa using card_pair_eq_choose_two (Fin n)
    exact_mod_cast h1
  have h_rev_sum : ∀ c : Fin n → Fin k,
      (∑ q : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.edgeRevenue c q) =
        2 * (∑ q : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c q) -
          (n.choose 2 : ℝ) := by
    intro c
    simp only [OMA.S_mo_314527.edgeRevenue, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_pair]
  refine ⟨fun i => color_fiber_card hk i, ?_, ?_⟩
  · intro G hG
    rw [expectedRevenue_eq hn2, sum_edgeIndicator_eq, hG, h_rev_sum (OMA.S_mo_314527.color hk)]
    dsimp [OMA.S_mo_314527.gameValue]
    field_simp [hchoose_pos.ne']
  · intro G hG c
    rw [expectedRevenue_eq hn2, sum_edgeIndicator_eq, hG, h_rev_sum c]
    dsimp [OMA.S_mo_314527.gameValue]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h_mono : (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator (OMA.S_mo_314527.color hk) p) ≤
        ∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c p := by
      rw [sum_monoIndicator_eq, sum_monoIndicator_eq]
      exact_mod_cast sum_choose_two_min hk c
    have h_div : 2 * (∑ p : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator (OMA.S_mo_314527.color hk) p) /
          (n.choose 2 : ℝ) - 1 ≤
        (2 * (∑ q : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c q) - (n.choose 2 : ℝ)) /
          (n.choose 2 : ℝ) := by
      rw [sub_div, div_self hchoose_pos.ne']
      gcongr
    have h_eq : (2 * (∑ q : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c q) - (n.choose 2 : ℝ)) *
          (m : ℝ) / (n.choose 2 : ℝ) =
        (m : ℝ) * ((2 * (∑ q : OMA.S_mo_314527.Pair n, OMA.S_mo_314527.monoIndicator c q) - (n.choose 2 : ℝ)) /
          (n.choose 2 : ℝ)) := by
      ring
    rw [h_eq]
    exact mul_le_mul_of_nonneg_left h_div hm0
