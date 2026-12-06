import OMAStatements.S_mo_136499

-- Problem: Partial sums of partitions (mo-136499)
-- Credit: @archittyagi06

open scoped BigOperators

namespace OMA.P_mo_136499

open OMA.S_mo_136499

/-- The full cycle-type partition of a permutation on `Fin n`, including 1-cycles. -/
def fullPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact lt_of_lt_of_le (by omega) (Equiv.Perm.two_le_of_mem_cycleType h)
    · rw [Multiset.eq_of_mem_replicate h]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.cycleType.sum ≤ n := by
      rw [Equiv.Perm.sum_cycleType]
      simpa using Finset.card_le_univ σ.support
    omega

lemma fullPartition_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Nat.Partition n) :
    fullPartition σ = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    have hp : p.parts = σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1 := by
      rw [← h]; rfl
    rw [hp, Multiset.filter_add]
    have h1 : σ.cycleType.filter (2 ≤ ·) = σ.cycleType :=
      Multiset.filter_eq_self.mpr (fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha)
    have h2 : (Multiset.replicate (n - σ.cycleType.sum) 1).filter (2 ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; omega)
    rw [h1, h2, add_zero]
  · intro h
    ext1
    change σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1 = p.parts
    have hsplit : p.parts = p.parts.filter (2 ≤ ·) + p.parts.filter (fun a => ¬ 2 ≤ a) :=
      (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
    have hones : ∀ a ∈ p.parts.filter (fun a => ¬ 2 ≤ a), a = 1 := by
      intro a ha
      rw [Multiset.mem_filter] at ha
      have hpos := p.parts_pos ha.1
      omega
    have hrep : p.parts.filter (fun a => ¬ 2 ≤ a) =
        Multiset.replicate (p.parts.filter (fun a => ¬ 2 ≤ a)).card 1 :=
      Multiset.eq_replicate_card.mpr hones
    have hsum : n = σ.cycleType.sum + (p.parts.filter (fun a => ¬ 2 ≤ a)).card := by
      have := congrArg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, ← h, hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      exact this
    have hcard : (p.parts.filter (fun a => ¬ 2 ≤ a)).card = n - σ.cycleType.sum := by omega
    rw [hsplit, ← h, hrep, hcard]

lemma multiset_prod_eq_prod_toFinset (m : Multiset ℕ) :
    m.prod = ∏ k ∈ m.toFinset, k ^ m.count k := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [ha]
      rw [htf, ← Finset.mul_prod_erase s.toFinset _ hmem, ← Finset.mul_prod_erase s.toFinset _ hmem]
      rw [Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    · have hnot : a ∉ s.toFinset := by simpa using ha
      rw [Multiset.toFinset_cons, Finset.prod_insert hnot, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

lemma denom_eq_z {n : ℕ} (p : Nat.Partition n) :
    let m := p.parts.filter (2 ≤ ·)
    (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) =
      ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial := by
  classical
  intro m
  have htf : m.toFinset = p.parts.toFinset.erase 1 := by
    ext k
    simp only [m, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hk, hk2⟩
      exact ⟨by omega, hk⟩
    · rintro ⟨hne, hk⟩
      have hpos := p.parts_pos hk
      exact ⟨hk, by omega⟩
  have hcount : ∀ k ∈ m.toFinset, m.count k = p.parts.count k := by
    intro k hk
    rw [htf, Finset.mem_erase] at hk
    have hpos := p.parts_pos (Multiset.mem_toFinset.mp hk.2)
    simp only [m, Multiset.count_filter, if_pos (by omega : 2 ≤ k)]
  have hsub : n - m.sum = p.parts.count 1 := by
    have hsplit : p.parts = m + p.parts.filter (fun a => ¬ 2 ≤ a) :=
      (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
    have hones : p.parts.filter (fun a => ¬ 2 ≤ a) = Multiset.replicate (p.parts.count 1) 1 := by
      have h1 : ∀ a ∈ p.parts.filter (fun a => ¬ 2 ≤ a), a = 1 := by
        intro a ha
        rw [Multiset.mem_filter] at ha
        have := p.parts_pos ha.1
        omega
      rw [Multiset.eq_replicate_card.mpr h1]
      congr 1
      have hfc : (p.parts.filter (fun a => ¬ 2 ≤ a)).count 1 = p.parts.count 1 := by
        rw [Multiset.count_filter, if_pos (by omega)]
      rw [← hfc, Multiset.eq_replicate_card.mpr h1, Multiset.count_replicate_self]
      simp
    have hsum := congrArg Multiset.sum hsplit
    rw [p.parts_sum, Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    omega
  rw [hsub, multiset_prod_eq_prod_toFinset m]
  have hprod1 : (∏ k ∈ m.toFinset, k ^ m.count k) * (∏ k ∈ m.toFinset, (m.count k).factorial) =
      ∏ k ∈ p.parts.toFinset.erase 1, (k ^ p.parts.count k * (p.parts.count k).factorial) := by
    rw [← Finset.prod_mul_distrib, htf]
    apply Finset.prod_congr rfl
    intro k hk
    have hkm : k ∈ m.toFinset := htf.symm ▸ hk
    rw [hcount k hkm]
  rw [mul_assoc, hprod1]
  by_cases h1 : 1 ∈ p.parts.toFinset
  · rw [← Finset.mul_prod_erase p.parts.toFinset _ h1, one_pow, one_mul]
  · have hc0 : p.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h1)
    rw [hc0, Nat.factorial_zero, one_mul, Finset.erase_eq_of_notMem h1]

lemma card_fullPartition_div {n : ℕ} (p : Nat.Partition n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullPartition σ = p)).card : ℚ) /
      (n.factorial : ℚ) = cycleTypeWeight p := by
  classical
  let m := p.parts.filter (2 ≤ ·)
  have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullPartition σ = p) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ; simp [fullPartition_eq_iff, m]
  rw [hset]
  have hm : m.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    rw [Fintype.card_fin]
    have hsp := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at hsp
    change m.sum + _ = n at hsp
    omega
  have hmul := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin n) m
  rw [if_pos hm, Fintype.card_fin] at hmul
  rw [denom_eq_z p] at hmul
  set z : ℕ := ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial
  have hz_pos : 0 < z := by
    apply Finset.prod_pos
    intro k hk
    exact Nat.mul_pos (pow_pos (p.parts_pos (Multiset.mem_toFinset.mp hk)) _) (Nat.factorial_pos _)
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hz_ne : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz_pos)
  unfold cycleTypeWeight
  dsimp only
  rw [div_eq_div_iff hfac_ne hz_ne, one_mul]
  exact_mod_cast hmul

lemma multiset_le_map_finset_iff {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℕ)
    (s : Multiset ℕ) :
    s ≤ T.val.map f ↔ ∃ U ⊆ T, U.val.map f = s := by
  induction T using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.empty_val, Multiset.map_zero, nonpos_iff_eq_zero, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
    · rintro ⟨U, rfl, h⟩; simpa using h.symm
  | @insert a T ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
    constructor
    · intro hs
      by_cases hfa : f a ∈ s
      · obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hfa
        have hs' : s' ≤ T.val.map f := (Multiset.cons_le_cons_iff (f a)).mp hs
        obtain ⟨U, hUT, hU⟩ := (ih s').mp hs'
        refine ⟨insert a U, Finset.insert_subset_insert a hUT, ?_⟩
        rw [Finset.insert_val_of_notMem (fun h => ha (hUT h)), Multiset.map_cons, hU]
      · have hs' : s ≤ T.val.map f := by
          rw [Multiset.le_iff_count] at hs ⊢
          intro x
          by_cases hx : x = f a
          · subst hx; rw [Multiset.count_eq_zero.mpr hfa]; exact Nat.zero_le _
          · have := hs x; rwa [Multiset.count_cons_of_ne hx] at this
        obtain ⟨U, hUT, hU⟩ := (ih s).mp hs'
        exact ⟨U, Finset.Subset.trans hUT (Finset.subset_insert a T), hU⟩
    · rintro ⟨U, hU, rfl⟩
      by_cases haU : a ∈ U
      · have hsub : U.erase a ⊆ T := by
          intro x hx
          have hx' := hU (Finset.mem_of_mem_erase hx)
          exact (Finset.mem_insert.mp hx').resolve_left (Finset.ne_of_mem_erase hx)
        have h1 : (U.erase a).val.map f ≤ T.val.map f := (ih _).mpr ⟨U.erase a, hsub, rfl⟩
        have hUeq : insert a (U.erase a) = U := Finset.insert_erase haU
        rw [← hUeq, Finset.insert_val_of_notMem (Finset.notMem_erase a U), Multiset.map_cons]
        exact Multiset.cons_le_cons (f a) h1
      · have hsub : U ⊆ T := by
          intro x hx
          exact (Finset.mem_insert.mp (hU hx)).resolve_left (fun h => haU (h ▸ hx))
        exact le_trans ((ih _).mpr ⟨U, hsub, rfl⟩) (Multiset.le_cons_self _ _)

/-- The partition of `Fin n` into orbits of `σ`: non-trivial cycle supports and fixed-point singletons. -/
def orbitBlocks {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  σ.cycleFactorsFinset.image Equiv.Perm.support ∪
    (Finset.univ \ σ.support).image (fun x => {x})

lemma orbitBlocks_image_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B ∈ orbitBlocks σ) : B.image σ = B := by
  rw [orbitBlocks, Finset.mem_union] at hB
  rcases hB with hB | hB
  · rw [Finset.mem_image] at hB
    obtain ⟨c, hc, rfl⟩ := hB
    have hagree := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [← hagree x hx]
      exact Equiv.Perm.apply_mem_support.mpr hx
    · rw [Finset.card_image_of_injective _ σ.injective]
  · rw [Finset.mem_image] at hB
    obtain ⟨x, hx, rfl⟩ := hB
    have hfix : σ x = x := Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp hx).2
    simp [hfix]

lemma orbitBlocks_pairwiseDisjoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (orbitBlocks σ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  simp only [Function.onFun, Function.id_def]
  rw [Finset.mem_coe, orbitBlocks, Finset.mem_union] at hB₁ hB₂
  rcases hB₁ with hB₁ | hB₁ <;> rcases hB₂ with hB₂ | hB₂
  · rw [Finset.mem_image] at hB₁ hB₂
    obtain ⟨c₁, hc₁, rfl⟩ := hB₁
    obtain ⟨c₂, hc₂, rfl⟩ := hB₂
    have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hcne
    exact Equiv.Perm.Disjoint.disjoint_support hdisj
  · rw [Finset.mem_image] at hB₁ hB₂
    obtain ⟨c₁, hc₁, rfl⟩ := hB₁
    obtain ⟨x, hx, rfl⟩ := hB₂
    rw [Finset.disjoint_singleton_right]
    intro hmem
    exact (Finset.mem_sdiff.mp hx).2 (Equiv.Perm.mem_cycleFactorsFinset_support_le hc₁ hmem)
  · rw [Finset.mem_image] at hB₁ hB₂
    obtain ⟨x, hx, rfl⟩ := hB₁
    obtain ⟨c₂, hc₂, rfl⟩ := hB₂
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (Finset.mem_sdiff.mp hx).2 (Equiv.Perm.mem_cycleFactorsFinset_support_le hc₂ hmem)
  · rw [Finset.mem_image] at hB₁ hB₂
    obtain ⟨x₁, _, rfl⟩ := hB₁
    obtain ⟨x₂, _, rfl⟩ := hB₂
    rw [Finset.disjoint_singleton]
    exact fun h => hne (by rw [h])

lemma mem_exists_orbitBlock {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ B ∈ orbitBlocks σ, x ∈ B := by
  by_cases hx : x ∈ σ.support
  · have hcyc : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    have hxc : x ∈ (σ.cycleOf x).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩
    exact ⟨(σ.cycleOf x).support, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hcyc), hxc⟩
  · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)),
      Finset.mem_singleton_self x⟩

lemma orbitBlocks_map_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (orbitBlocks σ).val.map Finset.card = (fullPartition σ).parts := by
  have hdisj : Disjoint (σ.cycleFactorsFinset.image Equiv.Perm.support)
      ((Finset.univ \ σ.support).image (fun x => {x})) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨x, _, hx⟩ := h2
    have h2le : 2 ≤ c.support.card := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    rw [← hx, Finset.card_singleton] at h2le
    omega
  rw [orbitBlocks, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add]
  change (σ.cycleFactorsFinset.image Equiv.Perm.support).val.map Finset.card +
      ((Finset.univ \ σ.support).image (fun x => {x})).val.map Finset.card =
    σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  congr 1
  · have hinj : Set.InjOn Equiv.Perm.support (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin n))) := by
      intro c₁ hc₁ c₂ hc₂ hsup
      by_contra hne
      have hdisj' := Equiv.Perm.Disjoint.disjoint_support
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne)
      rw [hsup, Finset.disjoint_self_iff_empty] at hdisj'
      have hpos : 2 ≤ c₂.support.card :=
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.two_le_card_support
      rw [hdisj', Finset.card_empty] at hpos
      omega
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map, Equiv.Perm.cycleType_def]
  · have hinj : Set.InjOn (fun x : Fin n => ({x} : Finset (Fin n))) ↑(Finset.univ \ σ.support) := by
      intro x _ y _ h; exact Finset.singleton_injective h
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    have hconst : (Finset.univ \ σ.support).val.map (Finset.card ∘ fun x : Fin n => ({x} : Finset (Fin n))) =
        Multiset.replicate (Finset.univ \ σ.support).card 1 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp [Finset.card_sdiff, Finset.inter_univ], fun k hk => ?_⟩
      rw [Multiset.mem_map] at hk
      obtain ⟨x, _, rfl⟩ := hk
      simp
    rw [hconst, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Equiv.Perm.sum_cycleType]

lemma invariant_block_subset_or_disjoint {n : ℕ} (σ : Equiv.Perm (Fin n))
    {a : Finset (Fin n)} (ha : a.image σ = a) {B : Finset (Fin n)} (hB : B ∈ orbitBlocks σ) :
    B ⊆ a ∨ Disjoint B a := by
  by_cases hne : (B ∩ a).Nonempty
  · left
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter] at hx
    rcases hx with ⟨hxB, hxa⟩
    rw [orbitBlocks, Finset.mem_union] at hB
    rcases hB with hB | hB
    · rw [Finset.mem_image] at hB
      obtain ⟨c, hc, rfl⟩ := hB
      have ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      intro y hy
      have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hxB) (Equiv.Perm.mem_support.mp hy)
      obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
      suffices ∀ m : ℕ, (c ^ m) x ∈ c.support ∧ (c ^ m) x ∈ a from (this k).2
      intro m
      induction m with
      | zero => exact ⟨hxB, hxa⟩
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have h1 : c ((c ^ m) x) ∈ c.support := Equiv.Perm.apply_mem_support.mpr ih.1
        have h2 : c ((c ^ m) x) = σ ((c ^ m) x) := hagree _ ih.1
        refine ⟨h1, ?_⟩
        rw [h2, ← ha]
        exact Finset.mem_image_of_mem σ ih.2
    · rw [Finset.mem_image] at hB
      obtain ⟨z, _, rfl⟩ := hB
      rw [Finset.mem_singleton] at hxB
      subst hxB
      simpa using hxa
  · right
    rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hne

lemma exists_invariant_card_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ a : Finset (Fin n), a.image σ = a ∧ a.card = k) ↔
      (∃ s : Multiset ℕ, s ≤ (fullPartition σ).parts ∧ s.sum = k) := by
  classical
  rw [← orbitBlocks_map_card σ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let U := (orbitBlocks σ).filter (· ⊆ a)
    have hUa : U.biUnion id = a := by
      ext x
      simp only [U, Finset.mem_biUnion, Finset.mem_filter, id_eq]
      constructor
      · rintro ⟨B, ⟨_, hBa⟩, hxB⟩; exact hBa hxB
      · intro hxa
        obtain ⟨B, hB, hxB⟩ := mem_exists_orbitBlock σ x
        rcases invariant_block_subset_or_disjoint σ ha hB with hsub | hdisj
        · exact ⟨B, ⟨hB, hsub⟩, hxB⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hxB hxa)
    have hcard : a.card = (U.val.map Finset.card).sum := by
      rw [← hUa, Finset.card_biUnion]
      · rfl
      · intro B₁ hB₁ B₂ hB₂ hne
        exact orbitBlocks_pairwiseDisjoint σ (Finset.mem_of_mem_filter _ hB₁)
          (Finset.mem_of_mem_filter _ hB₂) hne
    exact ⟨U.val.map Finset.card, (multiset_le_map_finset_iff _ _ _).mpr ⟨U, Finset.filter_subset _ _, rfl⟩, hcard.symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨U, hU, rfl⟩ := (multiset_le_map_finset_iff _ _ _).mp hs
    refine ⟨U.biUnion id, ?_, ?_⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨x, ⟨B, hBU, hxB⟩, rfl⟩
        refine ⟨B, hBU, ?_⟩
        rw [← orbitBlocks_image_eq σ (hU hBU)]
        exact Finset.mem_image_of_mem σ hxB
      · rintro ⟨B, hBU, hyB⟩
        rw [← orbitBlocks_image_eq σ (hU hBU), Finset.mem_image] at hyB
        obtain ⟨x, hxB, rfl⟩ := hyB
        exact ⟨x, ⟨B, hBU, hxB⟩, rfl⟩
    · rw [Finset.card_biUnion]
      · rfl
      · intro B₁ hB₁ B₂ hB₂ hne
        exact orbitBlocks_pairwiseDisjoint σ (hU hB₁) (hU hB₂) hne

lemma shareFixedSize_iff_shareSubsum {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (fullPartition σ) (fullPartition τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, hpos, hlt, heq⟩
    obtain ⟨ma, hma, hmas⟩ := (exists_invariant_card_iff σ a.card).mp ⟨a, ha, rfl⟩
    obtain ⟨mb, hmb, hmbs⟩ := (exists_invariant_card_iff τ b.card).mp ⟨b, hb, rfl⟩
    exact ⟨ma, mb, hma, hmb, by omega, by omega, by omega⟩
  · rintro ⟨ma, mb, hma, hmb, hpos, hlt, heq⟩
    obtain ⟨a, ha, hac⟩ := (exists_invariant_card_iff σ ma.sum).mpr ⟨ma, hma, rfl⟩
    obtain ⟨b, hb, hbc⟩ := (exists_invariant_card_iff τ mb.sum).mpr ⟨mb, hmb, rfl⟩
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

end OMA.P_mo_136499

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  classical
  intro n _hn
  open OMA.S_mo_136499 OMA.P_mo_136499 in
  let S := Finset.univ.filter (fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    ¬ ShareFixedSize pair.1 pair.2)
  have hncard : Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hncard]
  have hfib : S.card = ∑ pq ∈ (Finset.univ : Finset (Nat.Partition n × Nat.Partition n)),
      (S.filter (fun pair => (fullPartition pair.1, fullPartition pair.2) = pq)).card := by
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hfib, Nat.cast_sum, Finset.sum_div]
  unfold partitionProbability
  rw [← Finset.sum_product']
  apply Finset.sum_congr rfl
  intro pq _
  rcases pq with ⟨p, q⟩
  by_cases hsh : ShareSubsum p q
  · rw [if_pos hsh]
    have hempty : S.filter (fun pair => (fullPartition pair.1, fullPartition pair.2) = (p, q)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro pair hpair hfeq
      have h1 : fullPartition pair.1 = p := congrArg Prod.fst hfeq
      have h2 : fullPartition pair.2 = q := congrArg Prod.snd hfeq
      have hnot : ¬ ShareFixedSize pair.1 pair.2 := (Finset.mem_filter.mp hpair).2
      rw [shareFixedSize_iff_shareSubsum, h1, h2] at hnot
      exact hnot hsh
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · rw [if_neg hsh]
    have hprod_set : S.filter (fun pair => (fullPartition pair.1, fullPartition pair.2) = (p, q)) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => fullPartition σ = p)) ×ˢ
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => fullPartition τ = q)) := by
      ext ⟨σ, τ⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_product]
      constructor
      · rintro ⟨_, hp, hq⟩; exact ⟨hp, hq⟩
      · rintro ⟨hp, hq⟩
        refine ⟨?_, hp, hq⟩
        rw [shareFixedSize_iff_shareSubsum, hp, hq]
        exact hsh
    rw [hprod_set, Finset.card_product, Nat.cast_mul, sq, mul_div_mul_comm,
      card_fullPartition_div p, card_fullPartition_div q]
