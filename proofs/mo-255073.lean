import OMAStatements.S_mo_255073

open Finset OMA.S_mo_255073
open scoped OMA.S_mo_255073

namespace Mo255073Proof
open Classical

section
variable {G : Type*} [Group G] [Finite G]

noncomputable local instance : Fintype G := Fintype.ofFinite G

noncomputable local instance : Fintype (G →* G) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : G →* G => (f : G → G)) DFunLike.coe_injective)

noncomputable local instance : Fintype (G ≃* G) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : G ≃* G => (f : G → G)) DFunLike.coe_injective)

private lemma tableCount_eq (H J : Subgroup G) :
    tableCount H J = ∑ f : G →* G, if (∀ x ∈ H, f x = x) ∧ f.range ≤ J then (1 : ℤ) else 0 := by
  classical
  unfold tableCount
  let e : {f : G →* J // ∀ x ∈ H, (f x : G) = x} ≃
      {f : G →* G // (∀ x ∈ H, f x = x) ∧ f.range ≤ J} :=
    { toFun := fun f => ⟨J.subtype.comp f.1, f.2, by
        rintro _ ⟨x, rfl⟩
        exact (f.1 x).2⟩
      invFun := fun g => ⟨g.1.codRestrict J (fun x => g.2.2 ⟨x, rfl⟩), g.2.1⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun g => by ext x; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma containingCount_eq (H : Subgroup G) :
    containingCount H = ∑ f : G ≃* G, if H ≤ fixedSubgroup f then (1 : ℤ) else 0 := by
  classical
  unfold containingCount lowerTransform
  simp_rw [tableCount_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ f : G →* G,
      (∑ J ∈ Iic (⊤ : Subgroup G), IncidenceAlgebra.mu ℤ J ⊤ *
          if (∀ x ∈ H, f x = x) ∧ f.range ≤ J then (1 : ℤ) else 0) =
        if (∀ x ∈ H, f x = x) ∧ f.range = ⊤ then (1 : ℤ) else 0 := by
    intro f
    by_cases hH : ∀ x ∈ H, f x = x
    · have hsum : (∑ J ∈ Iic (⊤ : Subgroup G), IncidenceAlgebra.mu ℤ J ⊤ *
          if (∀ x ∈ H, f x = x) ∧ f.range ≤ J then (1 : ℤ) else 0) =
          ∑ J ∈ Icc f.range (⊤ : Subgroup G), IncidenceAlgebra.mu ℤ J ⊤ := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext J
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc, le_top, true_and]
        exact ⟨fun ⟨_, h1⟩ => ⟨h1, trivial⟩, fun ⟨h1, _⟩ => ⟨hH, h1⟩⟩
      rw [hsum, IncidenceAlgebra.sum_Icc_mu_left]
      by_cases hr : f.range = ⊤
      · simp [hr]; exact hH
      · simp [hr]
    · simp [hH]
  simp_rw [h1]
  let e : {f : G ≃* G // H ≤ fixedSubgroup f} ≃
      {f : G →* G // (∀ x ∈ H, f x = x) ∧ f.range = ⊤} :=
    { toFun := fun f => ⟨f.1.toMonoidHom, f.2, MonoidHom.range_eq_top.mpr f.1.surjective⟩
      invFun := fun g =>
        have hsurj : Function.Surjective g.1 := MonoidHom.range_eq_top.mp g.2.2
        have hbij : Function.Bijective g.1 := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        ⟨MulEquiv.ofBijective g.1 hbij, g.2.1⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun g => by ext x; rfl }
  have hcard : (∑ f : G →* G, if (∀ x ∈ H, f x = x) ∧ f.range = ⊤ then (1 : ℤ) else 0) =
      (Fintype.card {f : G →* G // (∀ x ∈ H, f x = x) ∧ f.range = ⊤} : ℤ) := by
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcard, ← Fintype.card_congr e, Fintype.card_subtype]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma exactCount_eq (H : Subgroup G) :
    exactCount H = ∑ f : G ≃* G, if fixedSubgroup f = H then (1 : ℤ) else 0 := by
  classical
  unfold exactCount upperTransform
  simp_rw [containingCount_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hsum : (∑ J ∈ Ici H, IncidenceAlgebra.mu ℤ H J *
      if J ≤ fixedSubgroup f then (1 : ℤ) else 0) =
      ∑ J ∈ Icc H (fixedSubgroup f), IncidenceAlgebra.mu ℤ H J := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    simp [Finset.mem_Icc, Finset.mem_Ici]
  rw [hsum, IncidenceAlgebra.sum_Icc_mu_right]
  simp only [eq_comm]

private lemma exactCount_eq_zero_iff (H : Subgroup G) :
    exactCount H = 0 ↔ H ∉ Set.range (fixedSubgroup (G := G)) := by
  rw [exactCount_eq, Finset.sum_eq_zero_iff_of_nonneg (fun f _ => by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, forall_true_left, Set.mem_range, not_exists]
  constructor
  · intro h f hf
    have := h f
    simp [hf] at this
  · intro h f
    simp [h f]

private lemma containedCount_eq (H : Subgroup G) :
    containedCount H = ∑ f : G ≃* G, if fixedSubgroup f ≤ H then (1 : ℤ) else 0 := by
  classical
  unfold containedCount
  simp_rw [exactCount_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : (∑ J ∈ Iic H, if fixedSubgroup f = J then (1 : ℤ) else 0) =
      if fixedSubgroup f ∈ Iic H then (1 : ℤ) else 0 := by
    by_cases hmem : fixedSubgroup f ∈ Iic H
    · rw [if_pos hmem, Finset.sum_eq_single (fixedSubgroup f)]
      · simp
      · intro J _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd hmem hnot
    · rw [if_neg hmem]
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hne : fixedSubgroup f ≠ J := fun heq => hmem (heq ▸ hJ)
      simp [hne]
  rw [h1]
  simp [Finset.mem_Iic]

private lemma upper_sq_eq (H : Subgroup G) :
    upperTransform (fun J => containingCount J ^ 2) H =
      ∑ p : (G ≃* G) × (G ≃* G),
        if fixedSubgroup p.1 ⊓ fixedSubgroup p.2 = H then (1 : ℤ) else 0 := by
  classical
  unfold upperTransform
  have hsq : ∀ J : Subgroup G, containingCount J ^ 2 =
      ∑ p : (G ≃* G) × (G ≃* G),
        if J ≤ fixedSubgroup p.1 ⊓ fixedSubgroup p.2 then (1 : ℤ) else 0 := by
    intro J
    rw [sq, containingCount_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : J ≤ fixedSubgroup p.1 <;> by_cases h2 : J ≤ fixedSubgroup p.2 <;>
      simp [le_inf_iff, h1, h2]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsum : (∑ J ∈ Ici H, IncidenceAlgebra.mu ℤ H J *
      if J ≤ fixedSubgroup p.1 ⊓ fixedSubgroup p.2 then (1 : ℤ) else 0) =
      ∑ J ∈ Icc H (fixedSubgroup p.1 ⊓ fixedSubgroup p.2), IncidenceAlgebra.mu ℤ H J := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    simp only [Finset.mem_filter, Finset.mem_Ici, Finset.mem_Icc]
  rw [hsum, IncidenceAlgebra.sum_Icc_mu_right]
  simp only [eq_comm]

private lemma lower_sq_eq (H : Subgroup G) :
    lowerTransform (fun J => containedCount J ^ 2) H =
      ∑ p : (G ≃* G) × (G ≃* G),
        if fixedSubgroup p.1 ⊔ fixedSubgroup p.2 = H then (1 : ℤ) else 0 := by
  classical
  unfold lowerTransform
  have hsq : ∀ J : Subgroup G, containedCount J ^ 2 =
      ∑ p : (G ≃* G) × (G ≃* G),
        if fixedSubgroup p.1 ⊔ fixedSubgroup p.2 ≤ J then (1 : ℤ) else 0 := by
    intro J
    rw [sq, containedCount_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : fixedSubgroup p.1 ≤ J <;> by_cases h2 : fixedSubgroup p.2 ≤ J <;>
      simp [sup_le_iff, h1, h2]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsum : (∑ J ∈ Iic H, IncidenceAlgebra.mu ℤ J H *
      if fixedSubgroup p.1 ⊔ fixedSubgroup p.2 ≤ J then (1 : ℤ) else 0) =
      ∑ J ∈ Icc (fixedSubgroup p.1 ⊔ fixedSubgroup p.2) H, IncidenceAlgebra.mu ℤ J H := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
    tauto
  rw [hsum, IncidenceAlgebra.sum_Icc_mu_left]

private lemma upper_sq_nonneg (H : Subgroup G) :
    0 ≤ upperTransform (fun J => containingCount J ^ 2) H := by
  rw [upper_sq_eq]
  exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

private lemma lower_sq_nonneg (H : Subgroup G) :
    0 ≤ lowerTransform (fun J => containedCount J ^ 2) H := by
  rw [lower_sq_eq]
  exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

private lemma upper_sq_eq_zero_iff (H : Subgroup G) :
    upperTransform (fun J => containingCount J ^ 2) H = 0 ↔
      ∀ f g : G ≃* G, fixedSubgroup f ⊓ fixedSubgroup g ≠ H := by
  rw [upper_sq_eq, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, forall_true_left, Prod.forall]
  constructor
  · intro h f g heq
    have := h f g
    simp [heq] at this
  · intro h f g
    simp [h f g]

private lemma lower_sq_eq_zero_iff (H : Subgroup G) :
    lowerTransform (fun J => containedCount J ^ 2) H = 0 ↔
      ∀ f g : G ≃* G, fixedSubgroup f ⊔ fixedSubgroup g ≠ H := by
  rw [lower_sq_eq, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, forall_true_left, Prod.forall]
  constructor
  · intro h f g heq
    have := h f g
    simp [heq] at this
  · intro h f g
    simp [h f g]

end

end Mo255073Proof

theorem OMA.solution : type_of% @OMA.S_mo_255073.main := by
  classical
  intro G _ _
  unfold obstruction
  have hnonneg : ∀ H ∈ (Finset.univ : Finset (Subgroup G)),
      0 ≤ (if exactCount H = 0 then
        upperTransform (fun J => containingCount J ^ 2) H +
          lowerTransform (fun J => containedCount J ^ 2) H
        else 0) := by
    intro H _
    split_ifs
    · exact add_nonneg (Mo255073Proof.upper_sq_nonneg H) (Mo255073Proof.lower_sq_nonneg H)
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro hsub H
    by_cases hex : exactCount H = 0
    · have hnot : H ∉ Set.range (fixedSubgroup (G := G)) :=
        (Mo255073Proof.exactCount_eq_zero_iff H).mp hex
      rw [if_pos hex]
      have hu0 : upperTransform (fun J => containingCount J ^ 2) H = 0 :=
        (Mo255073Proof.upper_sq_eq_zero_iff H).mpr fun f g heq =>
          hnot (heq ▸ hsub.2 ⟨f, rfl⟩ ⟨g, rfl⟩)
      have hl0 : lowerTransform (fun J => containedCount J ^ 2) H = 0 :=
        (Mo255073Proof.lower_sq_eq_zero_iff H).mpr fun f g heq =>
          hnot (heq ▸ hsub.1 ⟨f, rfl⟩ ⟨g, rfl⟩)
      rw [hu0, hl0, add_zero]
    · rw [if_neg hex]
  · intro hzero
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      by_contra hnot
      have hex : exactCount (fixedSubgroup f ⊔ fixedSubgroup g) = 0 :=
        (Mo255073Proof.exactCount_eq_zero_iff _).mpr hnot
      have hsum := hzero (fixedSubgroup f ⊔ fixedSubgroup g)
      rw [if_pos hex] at hsum
      have hl0 : lowerTransform (fun J => containedCount J ^ 2)
          (fixedSubgroup f ⊔ fixedSubgroup g) = 0 :=
        le_antisymm
          (le_trans (le_add_of_nonneg_left (Mo255073Proof.upper_sq_nonneg _)) hsum.le)
          (Mo255073Proof.lower_sq_nonneg _)
      exact (Mo255073Proof.lower_sq_eq_zero_iff _).mp hl0 f g rfl
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      by_contra hnot
      have hex : exactCount (fixedSubgroup f ⊓ fixedSubgroup g) = 0 :=
        (Mo255073Proof.exactCount_eq_zero_iff _).mpr hnot
      have hsum := hzero (fixedSubgroup f ⊓ fixedSubgroup g)
      rw [if_pos hex] at hsum
      have hu0 : upperTransform (fun J => containingCount J ^ 2)
          (fixedSubgroup f ⊓ fixedSubgroup g) = 0 :=
        le_antisymm
          (le_trans (le_add_of_nonneg_right (Mo255073Proof.lower_sq_nonneg _)) hsum.le)
          (Mo255073Proof.upper_sq_nonneg _)
      exact (Mo255073Proof.upper_sq_eq_zero_iff _).mp hu0 f g rfl
