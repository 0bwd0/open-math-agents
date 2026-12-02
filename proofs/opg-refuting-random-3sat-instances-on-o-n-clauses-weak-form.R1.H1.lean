import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1
-- Credit: @Oceanswave

/-!
# Impossibility of refuting random 3-SAT instances at clause density at most 7/8

Proves `opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R1.H1` by an exact
second-moment argument on Not-All-Equal (NAE) 3-SAT solutions:

1. For fixed `n ≥ 1` and `m = ⌊Δ * n⌋.toNat ≤ (7 / 8) * n`, let `Z(I)` count assignments
   `a : Fin n → Bool` such that every clause of `I` has both a satisfied and an unsatisfied
   literal. Every instance with `Z(I) > 0` is completely satisfiable (`numSat I a = m`), so
   a sound refuter must return `false` on it.
2. Each fixed assignment `a` is NAE on `6 * n ^ 3` of the `8 * n ^ 3` clauses, so
   `∑ I, Z I = 2 ^ n * (6 * n ^ 3) ^ m`.
3. Any two assignments agreeing on `r` variables are jointly NAE on
   `4 * n ^ 3 + 2 * r ^ 3 + 2 * (n - r) ^ 3 = (9 / 2) * n ^ 3 * (1 + (2r - n)^2 / (3 n^2))`
   clauses. Using `1 + x ≤ exp x` and the Hubbard–Stratonovich Gaussian integral identity
   together with `Real.cosh_le_exp_half_sq`, we obtain
   `∑ I, (Z I : ℝ) ^ 2 ≤ √(12 / 5) * (∑ I, (Z I : ℝ)) ^ 2 / Fintype.card Ω`.
4. By Cauchy–Schwarz (`Finset.sq_sum_le_card_mul_sum_sq`), strictly more than half of all
   instances satisfy `Z(I) > 0` since `√(12 / 5) < 2`, contradicting the assumption that a
   sound refuter outputs `true` on at least half of all instances.
-/

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
open scoped BigOperators

private abbrev IsNAEClause {n : ℕ} (a : Fin n → Bool) (c : Fin 3 → Fin n × Bool) : Prop :=
  (∃ k : Fin 3, a (c k).1 = (c k).2) ∧ (∃ k : Fin 3, a (c k).1 ≠ (c k).2)

private lemma card_clause_fun_eq {n : ℕ} (S : Finset (Fin n)) (g : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
      ∀ k : Fin 3, (c k).1 ∈ S ∧ (c k).2 = g (c k).1)).card = S.card ^ 3 := by
  classical
  let φ : (Fin 3 → ↥S) → (Fin 3 → Fin n × Bool) := fun v k => ((v k).1, g (v k).1)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ h
    funext k
    apply Subtype.ext
    exact congrArg Prod.fst (congrFun h k)
  have himg : Finset.univ.image φ =
      Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
        ∀ k : Fin 3, (c k).1 ∈ S ∧ (c k).2 = g (c k).1) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨v, rfl⟩ k
      exact ⟨(v k).2, rfl⟩
    · intro hc
      refine ⟨fun k => ⟨(c k).1, (hc k).1⟩, ?_⟩
      funext k
      exact Prod.ext rfl (hc k).2.symm
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin]

private lemma card_nae_clause_single {n : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAEClause a c)).card =
      6 * n ^ 3 := by
  classical
  let Ca := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAEClause a c)
  let Ta := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ (Finset.univ : Finset (Fin n)) ∧ (c k).2 = a (c k).1)
  let Fa := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ (Finset.univ : Finset (Fin n)) ∧ (c k).2 = !(a (c k).1))
  have hTa : Ta.card = n ^ 3 := by
    simpa [Ta] using card_clause_fun_eq (Finset.univ : Finset (Fin n)) a
  have hFa : Fa.card = n ^ 3 := by
    simpa [Fa] using card_clause_fun_eq (Finset.univ : Finset (Fin n)) (fun v => !(a v))
  have hTF : Disjoint Ta Fa := by
    rw [Finset.disjoint_left]
    intro c hcT hcF
    have h1 := ((Finset.mem_filter.mp hcT).2 0).2
    have h2 := ((Finset.mem_filter.mp hcF).2 0).2
    have h3 : a (c 0).1 = !(a (c 0).1) := h1.symm.trans h2
    cases h : a (c 0).1 <;> simp [h] at h3
  have hCTF : Disjoint Ca (Ta ∪ Fa) := by
    rw [Finset.disjoint_left]
    intro c hcC hcU
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := (Finset.mem_filter.mp hcC).2
    rcases Finset.mem_union.mp hcU with hcT | hcF
    · exact hk₂ ((Finset.mem_filter.mp hcT).2 k₂).2.symm
    · have h1 := ((Finset.mem_filter.mp hcF).2 k₁).2
      have h2 : a (c k₁).1 = !(a (c k₁).1) := hk₁.trans h1
      cases h : a (c k₁).1 <;> simp [h] at h2
  have huniv : Ca ∪ (Ta ∪ Fa) = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : ∃ k : Fin 3, a (c k).1 = (c k).2
    · by_cases h2 : ∃ k : Fin 3, a (c k).1 ≠ (c k).2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · refine Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩))
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        exact h2 ⟨k, fun heq => hne heq.symm⟩
    · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩))
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : a (c k).1 ≠ (c k).2 := fun heq => h1 ⟨k, heq⟩
      cases hck : (c k).2 <;> cases hak : a (c k).1 <;> simp_all
  have htot : (Finset.univ : Finset (Fin 3 → Fin n × Bool)).card = 8 * n ^ 3 := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hsum : Ca.card + (Ta.card + Fa.card) = 8 * n ^ 3 := by
    rw [← Finset.card_union_of_disjoint hTF, ← Finset.card_union_of_disjoint hCTF, huniv, htot]
  change Ca.card = 6 * n ^ 3
  omega

private lemma card_nae_clause_pair {n : ℕ} (a b : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
      IsNAEClause a c ∧ IsNAEClause b c)).card =
      4 * n ^ 3 + 2 * (Finset.univ.filter (fun v : Fin n => a v = b v)).card ^ 3 +
        2 * (n - (Finset.univ.filter (fun v : Fin n => a v = b v)).card) ^ 3 := by
  classical
  let EqAB := Finset.univ.filter (fun v : Fin n => a v = b v)
  let NeAB := Finset.univ.filter (fun v : Fin n => a v ≠ b v)
  have hEqNe_disj : Disjoint EqAB NeAB := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
  have hEqNe_union : EqAB ∪ NeAB = Finset.univ := by
    ext v
    simp only [EqAB, NeAB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_ne (a v) (b v)
  have hNe_card : NeAB.card = n - EqAB.card := by
    have hsum : EqAB.card + NeAB.card = n := by
      rw [← Finset.card_union_of_disjoint hEqNe_disj, hEqNe_union, Finset.card_univ, Fintype.card_fin]
    omega
  let mkBad (x : Fin n → Bool) : Finset (Fin 3 → Fin n × Bool) :=
    Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => ¬ IsNAEClause x c)
  have hbad_card : ∀ x : Fin n → Bool, (mkBad x).card = 2 * n ^ 3 := by
    intro x
    have hdisj : Disjoint (Finset.univ.filter (fun c => IsNAEClause x c)) (mkBad x) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Finset.univ.filter (fun c => IsNAEClause x c) ∪ mkBad x = Finset.univ := by
      ext c
      simp only [mkBad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (IsNAEClause x c)
    have htot : (Finset.univ : Finset (Fin 3 → Fin n × Bool)).card = 8 * n ^ 3 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_fin]
      ring
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, htot, card_nae_clause_single x] at hsum
    omega
  let TT := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ EqAB ∧ (c k).2 = a (c k).1)
  let FF := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ EqAB ∧ (c k).2 = !(a (c k).1))
  let TF := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ NeAB ∧ (c k).2 = a (c k).1)
  let FT := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    ∀ k : Fin 3, (c k).1 ∈ NeAB ∧ (c k).2 = !(a (c k).1))
  have hTT : TT.card = EqAB.card ^ 3 := card_clause_fun_eq EqAB a
  have hFF : FF.card = EqAB.card ^ 3 := card_clause_fun_eq EqAB (fun v => !(a v))
  have hTF : TF.card = NeAB.card ^ 3 := card_clause_fun_eq NeAB a
  have hFT : FT.card = NeAB.card ^ 3 := card_clause_fun_eq NeAB (fun v => !(a v))
  have h_not_nae : ∀ (x : Fin n → Bool) (c : Fin 3 → Fin n × Bool),
      ¬ IsNAEClause x c ↔
        (∀ k : Fin 3, (c k).2 = x (c k).1) ∨ (∀ k : Fin 3, (c k).2 = !(x (c k).1)) := by
    intro x c
    constructor
    · intro h
      by_cases h1 : ∃ k : Fin 3, x (c k).1 = (c k).2
      · left
        intro k
        by_contra hne
        exact h ⟨h1, ⟨k, fun heq => hne heq.symm⟩⟩
      · right
        intro k
        have hne : x (c k).1 ≠ (c k).2 := fun heq => h1 ⟨k, heq⟩
        cases hck : (c k).2 <;> cases hxk : x (c k).1 <;> simp_all
    · rintro (h | h) ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      · exact hk₂ (h k₂).symm
      · have h2 : x (c k₁).1 = !(x (c k₁).1) := hk₁.trans (h k₁)
        cases hxk : x (c k₁).1 <;> simp [hxk] at h2
  have hinter_eq : mkBad a ∩ mkBad b = (TT ∪ FF) ∪ (TF ∪ FT) := by
    ext c
    simp only [mkBad, TT, FF, TF, FT, EqAB, NeAB, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, h_not_nae]
    constructor
    · rintro ⟨ha | ha, hb | hb⟩
      · exact Or.inl (Or.inl fun k => ⟨(ha k).symm.trans (hb k), ha k⟩)
      · refine Or.inr (Or.inl fun k => ⟨?_, ha k⟩)
        intro heq
        have hak := ha k
        have hbk := hb k
        cases h1 : a (c k).1 <;> cases h2 : b (c k).1 <;> simp_all
      · refine Or.inr (Or.inr fun k => ⟨?_, ha k⟩)
        intro heq
        have hak := ha k
        have hbk := hb k
        cases h1 : a (c k).1 <;> cases h2 : b (c k).1 <;> simp_all
      · refine Or.inl (Or.inr fun k => ⟨?_, ha k⟩)
        have hak := ha k
        have hbk := hb k
        cases ha' : a (c k).1 <;> cases hb' : b (c k).1 <;> simp_all
    · rintro ((h | h) | (h | h))
      · exact ⟨Or.inl fun k => (h k).2, Or.inl fun k => (h k).2.trans (h k).1⟩
      · exact ⟨Or.inr fun k => (h k).2, Or.inr fun k => (h k).2.trans (congrArg Bool.not (h k).1)⟩
      · refine ⟨Or.inl fun k => (h k).2, Or.inr fun k => ?_⟩
        have hne := (h k).1
        rw [(h k).2]
        cases ha' : a (c k).1 <;> cases hb' : b (c k).1 <;> simp_all
      · refine ⟨Or.inr fun k => (h k).2, Or.inl fun k => ?_⟩
        have hne := (h k).1
        rw [(h k).2]
        cases ha' : a (c k).1 <;> cases hb' : b (c k).1 <;> simp_all
  have hd_TT_FF : Disjoint TT FF := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have h := ((Finset.mem_filter.mp h1).2 0).2.symm.trans ((Finset.mem_filter.mp h2).2 0).2
    cases hx : a (c 0).1 <;> simp [hx] at h
  have hd_TF_FT : Disjoint TF FT := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have h := ((Finset.mem_filter.mp h1).2 0).2.symm.trans ((Finset.mem_filter.mp h2).2 0).2
    cases hx : a (c 0).1 <;> simp [hx] at h
  have hd_Eq_Ne : Disjoint (TT ∪ FF) (TF ∪ FT) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    have hmemEq : (c 0).1 ∈ EqAB := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact ((Finset.mem_filter.mp h).2 0).1
    have hmemNe : (c 0).1 ∈ NeAB := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact ((Finset.mem_filter.mp h).2 0).1
    exact Finset.disjoint_left.mp hEqNe_disj hmemEq hmemNe
  have hinter_card : (mkBad a ∩ mkBad b).card = 2 * EqAB.card ^ 3 + 2 * NeAB.card ^ 3 := by
    rw [hinter_eq, Finset.card_union_of_disjoint hd_Eq_Ne, Finset.card_union_of_disjoint hd_TT_FF,
      Finset.card_union_of_disjoint hd_TF_FT, hTT, hFF, hTF, hFT]
    ring
  have hunion_bad : (mkBad a ∪ mkBad b).card + (mkBad a ∩ mkBad b).card = 4 * n ^ 3 := by
    rw [Finset.card_union_add_card_inter, hbad_card a, hbad_card b]
    ring
  let Good := Finset.univ.filter (fun c : Fin 3 → Fin n × Bool =>
    IsNAEClause a c ∧ IsNAEClause b c)
  have hGood_disj : Disjoint Good (mkBad a ∪ mkBad b) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h
    · exact (Finset.mem_filter.mp h).2 ha
    · exact (Finset.mem_filter.mp h).2 hb
  have hGood_union : Good ∪ (mkBad a ∪ mkBad b) = Finset.univ := by
    ext c
    simp only [Good, mkBad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have htot : (Finset.univ : Finset (Fin 3 → Fin n × Bool)).card = 8 * n ^ 3 := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hGood_sum : Good.card + (mkBad a ∪ mkBad b).card = 8 * n ^ 3 := by
    rw [← Finset.card_union_of_disjoint hGood_disj, hGood_union, htot]
  rw [hinter_card, hNe_card] at hunion_bad
  change Good.card = 4 * n ^ 3 + 2 * EqAB.card ^ 3 + 2 * (n - EqAB.card) ^ 3
  omega

private lemma card_pi_filter_all {m : ℕ} {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun I : Fin m → α => ∀ j : Fin m, P (I j))).card =
      (Finset.univ.filter P).card ^ m := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have e : {I : Fin m → α // ∀ j : Fin m, P (I j)} ≃ (Fin m → {c : α // P c}) :=
    Equiv.subtypePiEquivPi
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma gaussian_linear_integral {b : ℝ} (hb : 0 < b) (d : ℝ) :
    ∫ t : ℝ, Real.exp (-b * t ^ 2 + d * t) =
      Real.sqrt (Real.pi / b) * Real.exp (d ^ 2 / (4 * b)) := by
  have hsq : ∀ t : ℝ, Real.exp (-b * t ^ 2 + d * t) =
      Real.exp (d ^ 2 / (4 * b)) * Real.exp (-b * (t + -(d / (2 * b))) ^ 2) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [hb0]
    ring
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun x : ℝ => Real.exp (-b * x ^ 2)) (-(d / (2 * b))),
    integral_gaussian b, mul_comm]

private lemma integrable_gaussian_linear {b : ℝ} (hb : 0 < b) (d : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-b * t ^ 2 + d * t)) := by
  have hsq : (fun t : ℝ => Real.exp (-b * t ^ 2 + d * t)) =
      fun t : ℝ => Real.exp (d ^ 2 / (4 * b)) * Real.exp (-b * (t + -(d / (2 * b))) ^ 2) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    have hb0 : b ≠ 0 := hb.ne'
    field_simp [hb0]
    ring
  rw [hsq]
  exact ((integrable_exp_neg_mul_sq hb).comp_add_right (-(d / (2 * b)))).const_mul _

private lemma binom_exp_sq_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.range (n + 1),
      (n.choose r : ℝ) * Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ n * Real.sqrt (12 / 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let b : ℝ := 6 * (n : ℝ) / 7
  have hb : 0 < b := by positivity
  have h4b : (7 : ℝ) / (24 * (n : ℝ)) = 1 / (4 * b) := by
    dsimp only [b]
    field_simp [hn_pos.ne']
    ring
  have hcoef_pos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  have hsum_eq :
      Real.sqrt (Real.pi / b) *
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2) =
      ∫ t : ℝ, ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * Real.exp (-b * t ^ 2 + (2 * (r : ℝ) - (n : ℝ)) * t) := by
    rw [MeasureTheory.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MeasureTheory.integral_const_mul, gaussian_linear_integral hb (2 * (r : ℝ) - (n : ℝ)),
        h4b, one_div, div_eq_mul_inv]
      ring
    · intro r _
      exact (integrable_gaussian_linear hb (2 * (r : ℝ) - (n : ℝ))).const_mul _
  have hpt : ∀ t : ℝ,
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * Real.exp (-b * t ^ 2 + (2 * (r : ℝ) - (n : ℝ)) * t) ≤
      (2 : ℝ) ^ n * Real.exp (-(5 * (n : ℝ) / 14) * t ^ 2) := by
    intro t
    have hbinom :
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * Real.exp (-b * t ^ 2 + (2 * (r : ℝ) - (n : ℝ)) * t) =
        Real.exp (-b * t ^ 2) * (2 * Real.cosh t) ^ n := by
      have hterm : ∀ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * Real.exp (-b * t ^ 2 + (2 * (r : ℝ) - (n : ℝ)) * t) =
          Real.exp (-b * t ^ 2) *
            ((Real.exp t) ^ r * (Real.exp (-t)) ^ (n - r) * (n.choose r : ℝ)) := by
        intro r hr
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
        rw [← Real.exp_nat_mul t r, ← Real.exp_nat_mul (-t) (n - r), ← Real.exp_add,
          ← mul_assoc, ← Real.exp_add, mul_comm _ (n.choose r : ℝ)]
        congr 2
        rw [hsub]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow,
        show Real.exp t + Real.exp (-t) = 2 * Real.cosh t by rw [Real.cosh_eq]; ring]
    rw [hbinom]
    have hcosh : (2 * Real.cosh t) ^ n ≤ (2 * Real.exp (t ^ 2 / 2)) ^ n := by
      gcongr
      exact Real.cosh_le_exp_half_sq t
    calc Real.exp (-b * t ^ 2) * (2 * Real.cosh t) ^ n
        ≤ Real.exp (-b * t ^ 2) * (2 * Real.exp (t ^ 2 / 2)) ^ n := by
          exact mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
      _ = (2 : ℝ) ^ n * Real.exp (-(5 * (n : ℝ) / 14) * t ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          rw [show Real.exp (-b * t ^ 2) * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (t ^ 2 / 2))) =
              (2 : ℝ) ^ n * (Real.exp (-b * t ^ 2) * Real.exp ((n : ℝ) * (t ^ 2 / 2))) by ring,
            ← Real.exp_add]
          congr 2
          dsimp only [b]
          ring
  have h5n : 0 < 5 * (n : ℝ) / 14 := by positivity
  have hint_lhs : MeasureTheory.Integrable (fun t : ℝ =>
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * Real.exp (-b * t ^ 2 + (2 * (r : ℝ) - (n : ℝ)) * t)) :=
    MeasureTheory.integrable_finsetSum _ fun r _ =>
      (integrable_gaussian_linear hb (2 * (r : ℝ) - (n : ℝ))).const_mul _
  have hint_rhs : MeasureTheory.Integrable (fun t : ℝ =>
      (2 : ℝ) ^ n * Real.exp (-(5 * (n : ℝ) / 14) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq h5n).const_mul _
  have hint_le := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
  rw [← hsum_eq, MeasureTheory.integral_const_mul, integral_gaussian (5 * (n : ℝ) / 14)] at hint_le
  have hsqrt_eq : Real.sqrt (Real.pi / (5 * (n : ℝ) / 14)) =
      Real.sqrt (Real.pi / b) * Real.sqrt (12 / 5) := by
    rw [← Real.sqrt_mul (div_pos Real.pi_pos hb).le]
    congr 1
    dsimp only [b]
    field_simp [hn_pos.ne']
    ring
  rw [hsqrt_eq] at hint_le
  nlinarith

private lemma nae_second_moment_nat (n m : ℕ) :
    ∑ I : (Fin m → Fin 3 → Fin n × Bool),
      ((Finset.univ.filter (fun a : Fin n → Bool => ∀ j : Fin m, IsNAEClause a (I j))).card) ^ 2 =
      2 ^ n * ∑ r ∈ Finset.range (n + 1),
        n.choose r * (4 * n ^ 3 + 2 * r ^ 3 + 2 * (n - r) ^ 3) ^ m := by
  classical
  let Ω := Fin m → Fin 3 → Fin n × Bool
  let A := Fin n → Bool
  let Z : Ω → ℕ := fun I => (Finset.univ.filter (fun a : A => ∀ j : Fin m, IsNAEClause a (I j))).card
  have hsq_swap : ∑ I : Ω, (Z I) ^ 2 =
      ∑ a : A, ∑ b : A,
        (Finset.univ.filter (fun I : Ω =>
          ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j))).card := by
    calc ∑ I : Ω, (Z I) ^ 2
        = ∑ I : Ω, ∑ a : A, ∑ b : A,
            if (∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j)) then 1 else 0 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [sq]
          simp only [Z, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases ha : ∀ j : Fin m, IsNAEClause a (I j) <;>
            by_cases hb : ∀ j : Fin m, IsNAEClause b (I j)
          · have hab : ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j) :=
              fun j => ⟨ha j, hb j⟩
            rw [if_pos ha, if_pos hb, if_pos hab, mul_one]
          · have hnot : ¬ ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j) :=
              fun h => hb fun j => (h j).2
            rw [if_pos ha, if_neg hb, if_neg hnot, zero_mul]
          · have hnot : ¬ ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j) :=
              fun h => ha fun j => (h j).1
            rw [if_neg ha, if_pos hb, if_neg hnot, mul_zero]
          · have hnot : ¬ ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j) :=
              fun h => ha fun j => (h j).1
            rw [if_neg ha, if_neg hb, if_neg hnot, zero_mul]
      _ = ∑ a : A, ∑ I : Ω, ∑ b : A,
            if (∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j)) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ a : A, ∑ b : A, ∑ I : Ω,
            if (∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j)) then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : A, ∑ b : A,
            (Finset.univ.filter (fun I : Ω =>
              ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j))).card := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_filter]
  change ∑ I : Ω, (Z I) ^ 2 = _
  rw [hsq_swap]
  have hinner : ∀ a : A,
      ∑ b : A, (Finset.univ.filter (fun I : Ω =>
          ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j))).card =
        ∑ r ∈ Finset.range (n + 1),
          n.choose r * (4 * n ^ 3 + 2 * r ^ 3 + 2 * (n - r) ^ 3) ^ m := by
    intro a
    let e : A ≃ Finset (Fin n) :=
      { toFun := fun b => Finset.univ.filter (fun v : Fin n => a v = b v)
        invFun := fun S v => if v ∈ S then a v else !(a v)
        left_inv := fun b => by
          funext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : a v = b v
          · rw [if_pos h, h]
          · rw [if_neg h]
            cases ha' : a v <;> cases hb' : b v
            · exact (h (ha'.trans hb'.symm)).elim
            · rfl
            · rfl
            · exact (h (ha'.trans hb'.symm)).elim
        right_inv := fun S => by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ S
          · rw [if_pos hv]
            exact iff_of_true rfl hv
          · rw [if_neg hv]
            exact iff_of_false (by cases a v <;> decide) hv }
    have hre : ∑ b : A, (Finset.univ.filter (fun I : Ω =>
          ∀ j : Fin m, IsNAEClause a (I j) ∧ IsNAEClause b (I j))).card =
        ∑ S : Finset (Fin n), (4 * n ^ 3 + 2 * S.card ^ 3 + 2 * (n - S.card) ^ 3) ^ m := by
      refine Fintype.sum_equiv e _ _ fun b => ?_
      rw [card_pi_filter_all (fun c => IsNAEClause a c ∧ IsNAEClause b c),
        card_nae_clause_pair a b]
      rfl
    rw [hre]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
        (4 * n ^ 3 + 2 * S.card ^ 3 + 2 * (n - S.card) ^ 3) ^ m =
          (4 * n ^ 3 + 2 * r ^ 3 + 2 * (n - r) ^ 3) ^ m := by
      intro S hS
      rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) => S.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul]

theorem OMA.solution :
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H1 := by
  classical
  intro ε Δ hε _ hΔ hΔ_le
  rintro ⟨f, _, hsound, hprob⟩
  rw [Filter.eventually_atTop] at hprob
  obtain ⟨N, hN⟩ := hprob
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let m := ⌊Δ * (n : ℚ)⌋.toNat
  have hm_le_real : (m : ℝ) ≤ (7 / 8 : ℝ) * (n : ℝ) := by
    have hprod_nonneg : (0 : ℚ) ≤ Δ * (n : ℚ) := mul_nonneg hΔ.le (Nat.cast_nonneg n)
    have hfl_nonneg : (0 : ℤ) ≤ ⌊Δ * (n : ℚ)⌋ := Int.floor_nonneg.mpr hprod_nonneg
    have hm_int : (m : ℤ) = ⌊Δ * (n : ℚ)⌋ := Int.toNat_of_nonneg hfl_nonneg
    have hm_q : (m : ℚ) ≤ Δ * (n : ℚ) := by
      have h1 : ((m : ℤ) : ℚ) ≤ Δ * (n : ℚ) := by
        rw [hm_int]
        exact Int.floor_le (Δ * (n : ℚ))
      simpa using h1
    have h78_q : (m : ℚ) ≤ (7 / 8 : ℚ) * (n : ℚ) :=
      hm_q.trans (mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg n))
    have h78_r : ((m : ℚ) : ℝ) ≤ (((7 / 8 : ℚ) * (n : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr h78_q
    simpa using h78_r
  let Ω := Fin m → Fin 3 → Fin n × Bool
  let A := Fin n → Bool
  let Z : Ω → ℕ := fun I => (Finset.univ.filter (fun a : A => ∀ j : Fin m, IsNAEClause a (I j))).card
  let S_sat : Finset Ω := Finset.univ.filter (fun I : Ω => 0 < Z I)
  let S_typ : Finset Ω := Finset.univ.filter (fun I : Ω => f (encInst I) = true)
  have hdisj : Disjoint S_sat S_typ := by
    rw [Finset.disjoint_left]
    intro I hI1 hI2
    have hpos : 0 < Z I := (Finset.mem_filter.mp hI1).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hnae : ∀ j : Fin m, IsNAEClause a (I j) := (Finset.mem_filter.mp ha).2
    have hsat_all : numSat I a = m := by
      unfold numSat
      have heq : Finset.univ.filter (fun j : Fin m => ∃ k : Fin 3, a (I j k).1 = (I j k).2) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hnae j).1
      rw [heq, Finset.card_univ, Fintype.card_fin]
    have hge : (1 - ε) * (m : ℚ) ≤ (numSat I a : ℚ) := by
      rw [hsat_all]
      have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      nlinarith
    have hf : f (encInst I) = false := hsound n I ⟨a, hge⟩
    have ht : f (encInst I) = true := (Finset.mem_filter.mp hI2).2
    rw [hf] at ht
    exact Bool.false_ne_true ht
  have hsum1_nat : ∑ I : Ω, Z I = 2 ^ n * (6 * n ^ 3) ^ m := by
    calc ∑ I : Ω, Z I
        = ∑ I : Ω, ∑ a : A, if (∀ j : Fin m, IsNAEClause a (I j)) then 1 else 0 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          simp only [Z, Finset.card_filter]
      _ = ∑ a : A, ∑ I : Ω, if (∀ j : Fin m, IsNAEClause a (I j)) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ a : A, (Finset.univ.filter (fun I : Ω => ∀ j : Fin m, IsNAEClause a (I j))).card := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.card_filter]
      _ = ∑ a : A, (6 * n ^ 3) ^ m := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [card_pi_filter_all (fun c => IsNAEClause a c), card_nae_clause_single a]
      _ = 2 ^ n * (6 * n ^ 3) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, smul_eq_mul]
  have hsum2_nat : ∑ I : Ω, (Z I) ^ 2 =
      2 ^ n * ∑ r ∈ Finset.range (n + 1),
        n.choose r * (4 * n ^ 3 + 2 * r ^ 3 + 2 * (n - r) ^ 3) ^ m :=
    nae_second_moment_nat n m
  have hsum1_sat : ∑ I ∈ S_sat, (Z I : ℝ) = (2 : ℝ) ^ n * (6 * (n : ℝ) ^ 3) ^ m := by
    have hfilt : ∑ I ∈ S_sat, (Z I : ℝ) = ∑ I : Ω, (Z I : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hI => ?_
      have hz0 : Z I = 0 := by
        by_contra hne
        exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      simp [hz0]
    rw [hfilt]
    exact_mod_cast hsum1_nat
  have hsum2_sat : ∑ I ∈ S_sat, (Z I : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m * Real.sqrt (12 / 5) := by
    have hfilt : ∑ I ∈ S_sat, (Z I : ℝ) ^ 2 = ∑ I : Ω, (Z I : ℝ) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun I _ hI => ?_
      have hz0 : Z I = 0 := by
        by_contra hne
        exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      simp [hz0]
    rw [hfilt]
    have hcast : ∑ I : Ω, (Z I : ℝ) ^ 2 =
        (2 : ℝ) ^ n * ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) *
            (4 * (n : ℝ) ^ 3 + 2 * (r : ℝ) ^ 3 + 2 * ((n - r : ℕ) : ℝ) ^ 3) ^ m := by
      have h := congrArg ((↑) : ℕ → ℝ) hsum2_nat
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
    rw [hcast]
    have hterm_le : ∀ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) *
          (4 * (n : ℝ) ^ 3 + 2 * (r : ℝ) ^ 3 + 2 * ((n - r : ℕ) : ℝ) ^ 3) ^ m ≤
        ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m *
          ((n.choose r : ℝ) *
            Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2)) := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
      rw [hsub]
      have hfactor :
          4 * (n : ℝ) ^ 3 + 2 * (r : ℝ) ^ 3 + 2 * ((n : ℝ) - (r : ℝ)) ^ 3 =
          (9 / 2 : ℝ) * (n : ℝ) ^ 3 *
            ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2) + 1) := by
        field_simp [hn_pos.ne']
        ring
      rw [hfactor, mul_pow]
      have hexp1 : ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2) + 1) ^ m ≤
          Real.exp ((m : ℝ) * ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2))) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
      have hexp2 : Real.exp ((m : ℝ) * ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2))) ≤
          Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hstep : (m : ℝ) * ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2)) ≤
            ((7 / 8 : ℝ) * (n : ℝ)) * ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hm_le_real (by positivity)
        refine hstep.trans_eq ?_
        field_simp [hn_pos.ne']
        ring
      have hpow_nonneg : (0 : ℝ) ≤ ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m := by positivity
      have hch_nonneg : (0 : ℝ) ≤ (n.choose r : ℝ) := Nat.cast_nonneg _
      have hcomb := hexp1.trans hexp2
      calc (n.choose r : ℝ) * (((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m *
              ((2 * (r : ℝ) - (n : ℝ)) ^ 2 / (3 * (n : ℝ) ^ 2) + 1) ^ m)
          ≤ (n.choose r : ℝ) * (((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m *
              Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hpow_nonneg) hch_nonneg
        _ = ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m * ((n.choose r : ℝ) *
              Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2)) := by ring
    calc (2 : ℝ) ^ n * ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) *
              (4 * (n : ℝ) ^ 3 + 2 * (r : ℝ) ^ 3 + 2 * ((n - r : ℕ) : ℝ) ^ 3) ^ m
        ≤ (2 : ℝ) ^ n * ∑ r ∈ Finset.range (n + 1),
            ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m *
              ((n.choose r : ℝ) *
                Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (2 : ℝ) ^ n * (((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m *
            ∑ r ∈ Finset.range (n + 1),
              (n.choose r : ℝ) *
                Real.exp ((7 / (24 * (n : ℝ))) * (2 * (r : ℝ) - (n : ℝ)) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ n * (((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ n * Real.sqrt (12 / 5))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (binom_exp_sq_bound n hn1) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m * Real.sqrt (12 / 5) := by
          rw [two_mul, pow_add]
          ring
  have hcs : (∑ I ∈ S_sat, (Z I : ℝ)) ^ 2 ≤ (S_sat.card : ℝ) * ∑ I ∈ S_sat, (Z I : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard_omega : (Fintype.card Ω : ℝ) = (8 * (n : ℝ) ^ 3) ^ m := by
    have hnat : Fintype.card Ω = (8 * n ^ 3) ^ m := by
      dsimp only [Ω]
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    exact_mod_cast hnat
  have hpos_scale : (0 : ℝ) < (2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m := by
    positivity
  have hsq_lhs : (∑ I ∈ S_sat, (Z I : ℝ)) ^ 2 =
      (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) := by
    rw [hsum1_sat, hcard_omega]
    calc ((2 : ℝ) ^ n * (6 * (n : ℝ) ^ 3) ^ m) ^ 2
        = ((2 : ℝ) ^ n) ^ 2 * ((6 * (n : ℝ) ^ 3) ^ m) ^ 2 := mul_pow _ _ 2
      _ = (2 : ℝ) ^ (2 * n) * ((6 * (n : ℝ) ^ 3) ^ 2) ^ m := by
          rw [← pow_mul, mul_comm n 2]
          congr 1
          rw [← pow_mul, mul_comm m 2, pow_mul]
      _ = (2 : ℝ) ^ (2 * n) * ((8 * (n : ℝ) ^ 3) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3)) ^ m := by
          congr 2
          ring
      _ = (2 : ℝ) ^ (2 * n) * ((8 * (n : ℝ) ^ 3) ^ m * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) := by
          rw [mul_pow]
      _ = (8 * (n : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) := by
          ring
  have hbound : (Fintype.card Ω : ℝ) ≤ (S_sat.card : ℝ) * Real.sqrt (12 / 5) := by
    have h1 : (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) ≤
        ((S_sat.card : ℝ) * Real.sqrt (12 / 5)) *
          ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) := by
      calc (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m)
          = (∑ I ∈ S_sat, (Z I : ℝ)) ^ 2 := hsq_lhs.symm
        _ ≤ (S_sat.card : ℝ) * ∑ I ∈ S_sat, (Z I : ℝ) ^ 2 := hcs
        _ ≤ (S_sat.card : ℝ) *
              ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m * Real.sqrt (12 / 5)) :=
            mul_le_mul_of_nonneg_left hsum2_sat (Nat.cast_nonneg _)
        _ = ((S_sat.card : ℝ) * Real.sqrt (12 / 5)) *
              ((2 : ℝ) ^ (2 * n) * ((9 / 2 : ℝ) * (n : ℝ) ^ 3) ^ m) := by ring
    exact le_of_mul_le_mul_right h1 hpos_scale
  have hsqrt_lt : Real.sqrt (12 / 5 : ℝ) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have homega_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hcard_omega]
    positivity
  have hsat_pos : (0 : ℝ) < (S_sat.card : ℝ) := by
    by_contra hle
    have hz : (S_sat.card : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [hz, zero_mul] at hbound
    linarith
  have hsat_gt : (Fintype.card Ω : ℝ) < 2 * (S_sat.card : ℝ) := by
    have hlt := mul_lt_mul_of_pos_left hsqrt_lt hsat_pos
    linarith
  have htyp_ge : (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) ≤ (S_typ.card : ℝ) := by
    have hq_rat : (1 / 2 : ℚ) * (Fintype.card Ω : ℚ) ≤ (S_typ.card : ℚ) := hN n hnN
    have hq_r : (((1 / 2 : ℚ) * (Fintype.card Ω : ℚ) : ℚ) : ℝ) ≤ ((S_typ.card : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq_rat
    simpa using hq_r
  have hsum_le : (S_sat.card : ℝ) + (S_typ.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have hnat : S_sat.card + S_typ.card ≤ Fintype.card Ω := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  linarith
