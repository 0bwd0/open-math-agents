import OMAStatements.S_mo_87775
import Mathlib

private lemma exists_interval {n : ℕ} {f : ℕ → ℕ} {x : ℕ}
    (h0 : f 0 < x) (hn : x ≤ f n) :
    ∃ i : Fin n, f i.val < x ∧ x ≤ f (i.val + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : x ≤ f k
    · obtain ⟨i, hi1, hi2⟩ := ih h
      exact ⟨i.castSucc, hi1, hi2⟩
    · exact ⟨Fin.last k, by simp only [Fin.val_last]; omega, by simpa only [Fin.val_last] using hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  intro k V _ _ _ _ r n m hn hV hm_le hsum
  let c : Fin n → ℕ := fun i => r + 1 - m i
  have hc_sum : ∑ i : Fin n, c i = r := by
    have hadd : ∑ i : Fin n, c i + ∑ i : Fin n, m i = ∑ _i : Fin n, (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c]
      have := hm_le i
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    rw [hsum, Nat.mul_add_one] at hadd
    have hmul : (n - 1) * r + r = n * r := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    omega
  constructor
  · -- Existence for p = 1
    let b : Module.Basis (Fin (r + 1)) k V := Module.finBasisOfFinrankEq k V hV
    let start : ℕ → ℕ := fun t => ∑ j : Fin n, if j.val < t then c j else 0
    have hstart_zero : start 0 = 0 := by
      simp [start]
    have hstart_n : start n = r := by
      have : start n = ∑ j : Fin n, c j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.isLt]
      rw [this, hc_sum]
    have hstart_succ : ∀ i : Fin n, start (i.val + 1) = start i.val + c i := by
      intro i
      dsimp [start]
      have hsplit : ∀ j : Fin n,
          (if j.val < i.val + 1 then c j else 0) =
          (if j.val < i.val then c j else 0) + (if j = i then c j else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    have hstart_mono : Monotone start := by
      intro a d had
      dsimp [start]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    let E : Fin n → Finset (Fin (r + 1)) := fun i =>
      Finset.univ.filter (fun x : Fin (r + 1) => start i.val < x.val ∧ x.val ≤ start (i.val + 1))
    let T : Fin n → Finset (Fin (r + 1)) := fun i =>
      Finset.univ.filter (fun x : Fin (r + 1) => ¬ (start i.val < x.val ∧ x.val ≤ start (i.val + 1)))
    have hT_card : ∀ i : Fin n, (T i).card = m i := by
      intro i
      have hbound : start (i.val + 1) ≤ r := by
        rw [← hstart_n]
        exact hstart_mono (by omega)
      have hE_card : (E i).card = c i := by
        have hbij : (E i).card = (Finset.univ : Finset (Fin (c i))).card := by
          refine Finset.card_bij
            (fun x hx => ⟨x.val - (start i.val + 1), by
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have := hstart_succ i
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ heq => by
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
              have hval : x₁.val - (start i.val + 1) = x₂.val - (start i.val + 1) :=
                congrArg Fin.val heq
              exact Fin.ext (by omega))
            (fun t _ => by
              refine ⟨⟨start i.val + 1 + t.val, by have := hstart_succ i; omega⟩, ?_, ?_⟩
              · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
                have := hstart_succ i
                omega
              · ext; simp)
        simpa using hbij
      have htot : (E i).card + (T i).card = r + 1 := by
        have hdisj : Disjoint (E i) (T i) := by
          rw [Finset.disjoint_filter]
          intro x _ h1 h2
          exact h2 h1
        have hunion : E i ∪ T i = Finset.univ := by
          ext x
          simp only [E, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have := hm_le i
      dsimp [c] at hE_card
      omega
    let W : Fin n → Submodule k V := fun i =>
      Submodule.span k (Set.range (fun x : T i => b x.1))
    refine ⟨W, ?_, ?_⟩
    · intro i
      have hli : LinearIndependent k (fun x : T i => b x.1) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [finrank_span_eq_card hli, Fintype.card_coe, hT_card i]
    · have hle : (⨅ i, W i : Submodule k V) ≤ Submodule.span k {b 0} := by
        intro v hv
        rw [Submodule.mem_iInf] at hv
        have hzero : ∀ x : Fin (r + 1), x ≠ 0 → b.repr v x = 0 := by
          intro x hx
          have hx0 : start 0 < x.val := by
            rw [hstart_zero]
            exact Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
          have hxn : x.val ≤ start n := by
            rw [hstart_n]
            omega
          obtain ⟨i, hi1, hi2⟩ := exists_interval hx0 hxn
          have hvi : v ∈ W i := hv i
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hvi
          · rintro _ ⟨⟨y, hy⟩, rfl⟩
            rw [b.repr_self]
            have hxy : y ≠ x := by
              intro heq
              subst heq
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact hy ⟨hi1, hi2⟩
            exact Finsupp.single_eq_of_ne hxy.symm
          · simp
          · intro u w _ _ hu hw
            simp [hu, hw]
          · intro a u _ hu
            simp [hu]
        have hrepr : v = b.repr v 0 • b 0 := by
          conv_lhs => rw [← b.sum_repr v]
          rw [Finset.sum_eq_single 0]
          · intro x _ hx
            rw [hzero x hx, zero_smul]
          · intro h0
            exact absurd (Finset.mem_univ 0) h0
        rw [hrepr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hfin_le : Module.finrank k (⨅ i, W i : Submodule k V) ≤
          Module.finrank k (Submodule.span k ({b 0} : Set V)) :=
        Submodule.finrank_mono hle
      have hspan_le : Module.finrank k (Submodule.span k ({b 0} : Set V)) ≤ 1 := by
        have h := finrank_span_le_card (R := k) ({b 0} : Set V)
        simpa using h
      omega
  · -- Lower bound: any p in the set satisfies 1 ≤ p
    rintro p ⟨W, hW, hdim⟩
    let f : V →ₗ[k] (∀ i : Fin n, V ⧸ W i) := LinearMap.pi (fun i => (W i).mkQ)
    have hker : LinearMap.ker f = ⨅ i, W i := by
      simp [f, LinearMap.ker_pi, Submodule.ker_mkQ]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hker, hV] at hrn
    have hrange_le : Module.finrank k (LinearMap.range f) ≤
        Module.finrank k (∀ i : Fin n, V ⧸ W i) :=
      Submodule.finrank_le (LinearMap.range f)
    have hpi : Module.finrank k (∀ i : Fin n, V ⧸ W i) =
        ∑ i : Fin n, Module.finrank k (V ⧸ W i) :=
      Module.finrank_pi_fintype k
    have hquot : ∀ i : Fin n, Module.finrank k (V ⧸ W i) = c i := by
      intro i
      have hq := Submodule.finrank_quotient_add_finrank (W i)
      rw [hW i, hV] at hq
      dsimp [c]
      omega
    have hsum_quot : ∑ i : Fin n, Module.finrank k (V ⧸ W i) = r := by
      simp_rw [hquot]
      exact hc_sum
    omega
