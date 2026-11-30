import OMAStatements.S_mo_285327
import Mathlib

open OMA.S_mo_285327

open OMA.S_mo_285327

theorem OMA.p1a {V A T : Type*} [Fintype V] [AddCommGroup A] (ρ : RootActions V A T) (a : A) (k : ℤ) :
    distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a := by
  unfold distinctRootActions
  have h : Set.range (fun v => ρ v (k • a)) = (fun g => k • g) '' Set.range (fun v => ρ v a) := by
    rw [← Set.range_comp]
    ext x; simp [map_zsmul]
  rw [h]
  exact Nat.card_image_le (Set.finite_range _)

theorem OMA.p1b {V A T : Type*} [Fintype V] [AddCommGroup A] (ρ : RootActions V A T) (a b : A)
    (h : AddSubgroup.zmultiples a = AddSubgroup.zmultiples b) :
    distinctRootActions ρ a = distinctRootActions ρ b := by
  have ha : a ∈ AddSubgroup.zmultiples b := h ▸ AddSubgroup.mem_zmultiples a
  have hb : b ∈ AddSubgroup.zmultiples a := h ▸ AddSubgroup.mem_zmultiples b
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  apply le_antisymm (OMA.p1a ρ b k)
  conv_lhs => rw [← hj]
  exact OMA.p1a ρ _ j

theorem OMA.p1c {V A T : Type*} [AddCommGroup A] (ρ : RootActions V A T) (t₀ : T) (label : V → A ≃ T)
    (hl : ∀ v a, (Additive.toMul (ρ v a)) t₀ = label v a) (u v : V) (a : A) :
    (ρ u a = ρ v a ↔
          ∀ x : A, (label u).symm (label v (x + a)) = (label u).symm (label v x) + a) := by
  have key : ∀ w x, Additive.toMul (ρ w a) (label w x) = label w (x + a) := by
    intro w x
    rw [← hl w x, ← hl w (x + a), add_comm x a, map_add, toMul_add, Equiv.Perm.mul_apply]
  constructor
  · intro h x
    have := key v x
    rw [← h] at this
    have h2 := key u ((label u).symm (label v x))
    rw [Equiv.apply_symm_apply, this] at h2
    rw [h2, Equiv.symm_apply_apply]
  · intro h
    apply Additive.toMul.injective
    apply Equiv.ext
    intro t
    obtain ⟨x, rfl⟩ := (label v).surjective t
    rw [key v x]
    have h2 := key u ((label u).symm (label v x))
    rw [Equiv.apply_symm_apply] at h2
    rw [h2, ← h x, Equiv.apply_symm_apply]

theorem OMA.p1d {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A] (ρ : RootActions V A T) (r : Setoid V) :
    exactPatternCount ρ r = (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ) := by
  classical
  have := Fintype.ofFinite A
  unfold exactPatternCount
  simp only
  set cross := (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2) with hcross
  have hc : ∀ (P : A → Prop), (Nat.card {a : A // P a} : ℤ) = ∑ a : A, if P a then (1:ℤ) else 0 := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast; rfl
  have hc2 : ∀ J : Finset (V × V), (Nat.card (agreeingDivisors ρ r J) : ℤ) =
      ∑ a : A, if a ∈ agreeingDivisors ρ r J then (1:ℤ) else 0 := fun J => hc _
  simp_rw [hc2, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hsplit : ∀ J ∈ cross.powerset, ((-1:ℤ) ^ J.card * if a ∈ agreeingDivisors ρ r J then (1:ℤ) else 0)
      = (if (∀ u v, r.r u v → ρ u a = ρ v a) then (1:ℤ) else 0) *
        (if J ∈ (cross.filter (fun p => ρ p.1 a = ρ p.2 a)).powerset then (-1:ℤ) ^ J.card else 0) := by
    intro J hJ
    rw [Finset.mem_powerset] at hJ
    have : J ∈ (cross.filter (fun p => ρ p.1 a = ρ p.2 a)).powerset ↔ ∀ p ∈ J, ρ p.1 a = ρ p.2 a := by
      rw [Finset.mem_powerset]
      constructor
      · intro h p hp; exact (Finset.mem_filter.mp (h hp)).2
      · intro h p hp; exact Finset.mem_filter.mpr ⟨hJ hp, h p hp⟩
    by_cases h1 : ∀ u v, r.r u v → ρ u a = ρ v a
    · by_cases h2 : ∀ p ∈ J, ρ p.1 a = ρ p.2 a
      · rw [if_pos (show a ∈ agreeingDivisors ρ r J from ⟨h1, h2⟩), if_pos h1, if_pos (this.2 h2)]; ring
      · rw [if_neg (show a ∉ agreeingDivisors ρ r J from fun h => h2 h.2), if_pos h1,
          if_neg (fun h => h2 (this.1 h))]; ring
    · rw [if_neg (show a ∉ agreeingDivisors ρ r J from fun h => h1 h.1), if_neg h1]; ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, ← Finset.sum_filter]
  have hfp : (cross.powerset.filter fun J => J ∈ (cross.filter (fun p => ρ p.1 a = ρ p.2 a)).powerset)
      = (cross.filter (fun p => ρ p.1 a = ρ p.2 a)).powerset := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h.trans (Finset.filter_subset _ _), h⟩
  rw [hfp, Finset.sum_powerset_neg_one_pow_card]
  have hiff : ((∀ u v, r.r u v → ρ u a = ρ v a) ∧ cross.filter (fun p => ρ p.1 a = ρ p.2 a) = ∅) ↔
      ∀ u v, r.r u v ↔ ρ u a = ρ v a := by
    rw [Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨h1, h2⟩ u v
      refine ⟨h1 u v, fun h => ?_⟩
      by_contra hn
      exact h2 (show (u, v) ∈ cross from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩) h
    · intro h
      refine ⟨fun u v => (h u v).1, fun p hp => ?_⟩
      have := (Finset.mem_filter.mp hp).2
      exact fun he => this ((h p.1 p.2).2 he)
  by_cases hq : ∀ u v, r.r u v ↔ ρ u a = ρ v a
  · rw [if_pos hq]
    have hh := hiff.2 hq
    rw [if_pos hh.1, if_pos hh.2]; ring
  · rw [if_neg hq]
    by_cases h1 : ∀ u v, r.r u v → ρ u a = ρ v a
    · rw [if_pos h1, if_neg (fun h2 => hq (hiff.1 ⟨h1, h2⟩))]; ring
    · rw [if_neg h1]; ring

theorem OMA.range2 {α : Type*} [DecidableEq α] (f : Fin 2 → α) :
    Nat.card (Set.range f) = if f 0 = f 1 then 1 else 2 := by
  have hr : Set.range f = {f 0, f 1} := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [hr, Nat.card_coe_set_eq]
  split_ifs with h
  · rw [h]; simp
  · exact Set.ncard_pair h

theorem OMA.p2 (m : ℕ) (σ τ : Equiv.Perm (Fin m)) (hm : 0 < m) (hσ : orderOf σ = m) (hτ : orderOf τ = m) :
      ∃ d : ℕ, 0 < d ∧ d ∣ m ∧ ∀ k : ℤ,
        Nat.card (Set.range (edgeBundleAction σ τ k)) = if (d : ℤ) ∣ k then 1 else 2 := by
  let S : AddSubgroup ℤ :=
    { carrier := {k | σ ^ k = τ ^ (-k)}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [zpow_add, ha, hb, ← zpow_add, neg_add]
      zero_mem' := by simp
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        rw [zpow_neg, ha, ← zpow_neg] }
  have hmS : (m : ℤ) ∈ S := by
    show σ ^ (m : ℤ) = τ ^ (-(m : ℤ))
    have h1 := pow_orderOf_eq_one σ
    have h2 := pow_orderOf_eq_one τ
    rw [hσ] at h1
    rw [hτ] at h2
    rw [zpow_neg, zpow_natCast, zpow_natCast, h1, h2, inv_one]
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  have hmem : ∀ k : ℤ, σ ^ k = τ ^ (-k) ↔ ((g.natAbs : ℕ) : ℤ) ∣ k := by
    intro k
    rw [← Int.mem_zmultiples_iff, ← hg]; rfl
  have hdm : ((g.natAbs : ℕ) : ℤ) ∣ (m : ℤ) := (hmem m).1 hmS
  refine ⟨g.natAbs, ?_, Int.natCast_dvd_natCast.mp hdm, ?_⟩
  · rcases Nat.eq_zero_or_pos g.natAbs with h | h
    · rw [h] at hdm; simp at hdm; omega
    · exact h
  · intro k
    rw [OMA.range2]
    have e0 : edgeBundleAction σ τ k 0 = σ ^ k := by simp [edgeBundleAction]
    have e1 : edgeBundleAction σ τ k 1 = τ ^ (-k) := by simp [edgeBundleAction]
    rw [e0, e1]
    simp only [hmem k]

theorem OMA.p3 (m : ℕ) (σ : Equiv.Perm (Fin m)) (hm : 0 < m) (hσ : orderOf σ = m) (k : ℤ) :
      Nat.card (Set.range (edgeBundleAction σ σ k)) = if (m : ℤ) ∣ 2 * k then 1 else 2 := by
  rw [OMA.range2]
  have e0 : edgeBundleAction σ σ k 0 = σ ^ k := by simp [edgeBundleAction]
  have e1 : edgeBundleAction σ σ k 1 = σ ^ (-k) := by simp [edgeBundleAction]
  rw [e0, e1]
  have : σ ^ k = σ ^ (-k) ↔ (m : ℤ) ∣ 2 * k := by
    have ho := @orderOf_dvd_iff_zpow_eq_one _ _ σ (2 * k)
    rw [hσ] at ho
    rw [ho]
    constructor
    · intro h; rw [two_mul, zpow_add]; nth_rw 1 [h]; rw [← zpow_add, neg_add_cancel, zpow_zero]
    · intro h
      rw [two_mul, zpow_add] at h
      rw [zpow_neg, eq_inv_iff_mul_eq_one, h]
  simp only [this]

theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  refine ⟨fun ρ => ⟨fun a k => OMA.p1a ρ a k, fun a b h => OMA.p1b ρ a b h,
    fun t₀ label hl u v a => OMA.p1c ρ t₀ label hl u v a, fun r => OMA.p1d ρ r⟩,
    fun m σ τ hm hσ hτ => OMA.p2 m σ τ hm hσ hτ, fun m σ hm hσ k => OMA.p3 m σ hm hσ k⟩
