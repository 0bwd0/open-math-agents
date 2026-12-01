import OMAStatements.S_mo_234993
import Mathlib

open OMA.S_mo_234993

private lemma reesCon_zero_iff {M : Type*} [CommMonoidWithZero M] {P : Set M}
    (hP : IsPrimeIdeal P) (x : M) :
    reesCon P hP x 0 ↔ x ∈ P := by
  change (x = 0 ∨ (x ∈ P ∧ (0 : M) ∈ P)) ↔ x ∈ P
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hP.1
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, hP.1⟩

private lemma grothendieck_of_eq_iff {S : Type*} [CommMonoid S] {x y : S} :
    Algebra.GrothendieckGroup.of x = Algebra.GrothendieckGroup.of y ↔
      ∃ t : S, t * x = t * y := by
  change Localization.monoidOf (⊤ : Submonoid S) x = Localization.monoidOf (⊤ : Submonoid S) y ↔ _
  rw [(Localization.monoidOf (⊤ : Submonoid S)).eq_iff_exists]
  exact ⟨fun ⟨⟨t, _⟩, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨⟨t, Submonoid.mem_top t⟩, ht⟩⟩

private lemma grothendieck_exists_of_mul_inv {S : Type*} [CommMonoid S]
    (g : Algebra.GrothendieckGroup S) :
    ∃ a b : S, g = Algebra.GrothendieckGroup.of a * (Algebra.GrothendieckGroup.of b)⁻¹ := by
  induction g using Localization.induction_on with
  | H y =>
    rcases y with ⟨a, ⟨b, hb⟩⟩
    refine ⟨a, b, ?_⟩
    change Localization.mk a ⟨b, hb⟩ =
      Localization.mk a 1 * (Localization.mk b 1)⁻¹
    rw [Algebra.GrothendieckGroup.inv_mk, Localization.mk_mul]
    simp

private def conOfSubgroup {M : Type*} [CommMonoidWithZero M] {P : Set M} (hP : IsPrimeIdeal P)
    (H : Subgroup (Algebra.GrothendieckGroup (complSubmonoid P hP))) : Con M where
  r x y := (x ∈ P ∧ y ∈ P) ∨
    ∃ (hx : x ∉ P) (hy : y ∉ P),
      Algebra.GrothendieckGroup.of (⟨x, hx⟩ : complSubmonoid P hP) *
        (Algebra.GrothendieckGroup.of (⟨y, hy⟩ : complSubmonoid P hP))⁻¹ ∈ H
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ P
      · exact Or.inl ⟨hx, hx⟩
      · exact Or.inr ⟨hx, hx, by simp⟩
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy, hxy⟩)
      · exact Or.inl ⟨hy, hx⟩
      · refine Or.inr ⟨hy, hx, ?_⟩
        simpa [mul_comm] using H.inv_mem hxy
    · rintro x y z (⟨hx, hy⟩ | ⟨hx, hy, hxy⟩) (⟨_, hz⟩ | ⟨hy', hz, hyz⟩)
      · exact Or.inl ⟨hx, hz⟩
      · exact (hy' hy).elim
      · exact (hy ‹y ∈ P›).elim
      · refine Or.inr ⟨hx, hz, ?_⟩
        have hmul := H.mul_mem hxy hyz
        simpa [mul_assoc, inv_mul_cancel_left] using hmul
  mul' := by
    rintro x₁ y₁ x₂ y₂ h₁ h₂
    rcases h₁ with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁, h₁⟩
    · exact Or.inl ⟨hP.2.2.1 _ hx₁ _, hP.2.2.1 _ hy₁ _⟩
    · rcases h₂ with ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂, h₂⟩
      · exact Or.inl ⟨by rw [mul_comm]; exact hP.2.2.1 _ hx₂ _,
          by rw [mul_comm]; exact hP.2.2.1 _ hy₂ _⟩
      · have hx : x₁ * x₂ ∉ P := fun h => (hP.2.2.2 _ _ h).elim hx₁ hx₂
        have hy : y₁ * y₂ ∉ P := fun h => (hP.2.2.2 _ _ h).elim hy₁ hy₂
        refine Or.inr ⟨hx, hy, ?_⟩
        have hmul := H.mul_mem h₁ h₂
        have h1 : (⟨x₁ * x₂, hx⟩ : complSubmonoid P hP) = ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩ := rfl
        have h2 : (⟨y₁ * y₂, hy⟩ : complSubmonoid P hP) = ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := rfl
        rw [h1, h2, map_mul, map_mul, mul_inv]
        simpa [mul_left_comm, mul_assoc, mul_comm] using hmul

private lemma conOfSubgroup_isPrimeCon {M : Type*} [CommMonoidWithZero M] {P : Set M}
    (hP : IsPrimeIdeal P) (H : Subgroup (Algebra.GrothendieckGroup (complSubmonoid P hP))) :
    IsPrimeCon (conOfSubgroup hP H) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, h1⟩ | ⟨h0, _, _⟩)
    · exact hP.2.1 h1
    · exact h0 hP.1
  · intro x y hxy
    have hxyP : x * y ∈ P := by
      rcases hxy with ⟨h, _⟩ | ⟨_, h0, _⟩
      · exact h
      · exact (h0 hP.1).elim
    rcases hP.2.2.2 x y hxyP with hx | hy
    · exact Or.inl (Or.inl ⟨hx, hP.1⟩)
    · exact Or.inr (Or.inl ⟨hy, hP.1⟩)
  · intro x y s hs hxs
    have hsP : s ∉ P := fun h => hs (Or.inl ⟨h, hP.1⟩)
    rcases hxs with ⟨hxsP, hysP⟩ | ⟨hxsP, hysP, hmem⟩
    · have hxP : x ∈ P := (hP.2.2.2 x s hxsP).resolve_right hsP
      have hyP : y ∈ P := (hP.2.2.2 y s hysP).resolve_right hsP
      exact Or.inl ⟨hxP, hyP⟩
    · have hxP : x ∉ P := fun hx => hxsP (hP.2.2.1 _ hx _)
      have hyP : y ∉ P := fun hy => hysP (hP.2.2.1 _ hy _)
      refine Or.inr ⟨hxP, hyP, ?_⟩
      have h1 : (⟨x * s, hxsP⟩ : complSubmonoid P hP) = ⟨x, hxP⟩ * ⟨s, hsP⟩ := rfl
      have h2 : (⟨y * s, hysP⟩ : complSubmonoid P hP) = ⟨y, hyP⟩ * ⟨s, hsP⟩ := rfl
      rw [h1, h2, map_mul, map_mul, mul_inv] at hmem
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmem

private lemma conOfSubgroup_zeroClass {M : Type*} [CommMonoidWithZero M] {P : Set M}
    (hP : IsPrimeIdeal P) (H : Subgroup (Algebra.GrothendieckGroup (complSubmonoid P hP))) :
    zeroClass (conOfSubgroup hP H) = P := by
  ext x
  constructor
  · rintro (⟨hx, _⟩ | ⟨_, h0, _⟩)
    · exact hx
    · exact (h0 hP.1).elim
  · intro hx
    exact Or.inl ⟨hx, hP.1⟩

private lemma primeCon_rel_of_grothendieck_eq {M : Type*} [CommMonoidWithZero M] {P : Set M}
    (hP : IsPrimeIdeal P) {c : Con M} (hc : IsPrimeCon c) (hzc : zeroClass c = P)
    {a b a' b' : complSubmonoid P hP}
    (heq : Algebra.GrothendieckGroup.of a * (Algebra.GrothendieckGroup.of b)⁻¹ =
      Algebra.GrothendieckGroup.of a' * (Algebra.GrothendieckGroup.of b')⁻¹)
    (hab : c a.1 b.1) : c a'.1 b'.1 := by
  have h1 : Algebra.GrothendieckGroup.of (a * b') = Algebra.GrothendieckGroup.of (a' * b) := by
    rw [map_mul, map_mul]
    calc Algebra.GrothendieckGroup.of a * Algebra.GrothendieckGroup.of b'
        = (Algebra.GrothendieckGroup.of a * (Algebra.GrothendieckGroup.of b)⁻¹) *
            (Algebra.GrothendieckGroup.of b * Algebra.GrothendieckGroup.of b') := by
          group
      _ = (Algebra.GrothendieckGroup.of a' * (Algebra.GrothendieckGroup.of b')⁻¹) *
            (Algebra.GrothendieckGroup.of b * Algebra.GrothendieckGroup.of b') := by
          rw [heq]
      _ = Algebra.GrothendieckGroup.of a' * Algebra.GrothendieckGroup.of b := by
          simp [mul_assoc, mul_left_comm, mul_comm]
  obtain ⟨t, ht⟩ := grothendieck_of_eq_iff.mp h1
  have htM : t.1 * (a.1 * b'.1) = t.1 * (a'.1 * b.1) := congrArg Subtype.val ht
  have hmul : c (a.1 * (b'.1 * t.1)) (b.1 * (b'.1 * t.1)) :=
    c.mul hab (c.refl (b'.1 * t.1))
  have hrew : a.1 * (b'.1 * t.1) = a'.1 * (b.1 * t.1) := by
    calc a.1 * (b'.1 * t.1) = t.1 * (a.1 * b'.1) := by ac_rfl
      _ = t.1 * (a'.1 * b.1) := htM
      _ = a'.1 * (b.1 * t.1) := by ac_rfl
  have hrew2 : b.1 * (b'.1 * t.1) = b'.1 * (b.1 * t.1) := by ac_rfl
  rw [hrew, hrew2] at hmul
  have hbt : ¬ c (b.1 * t.1) 0 := by
    intro h0
    have hmem : b.1 * t.1 ∈ P := hzc ▸ h0
    exact (hP.2.2.2 b.1 t.1 hmem).elim b.2 t.2
  exact hc.2.2 a'.1 b'.1 (b.1 * t.1) hbt hmul

private def subgroupOfCon {M : Type*} [CommMonoidWithZero M] {P : Set M} (hP : IsPrimeIdeal P)
    (c : {c : Con M // IsPrimeCon c ∧ zeroClass c = P}) :
    Subgroup (Algebra.GrothendieckGroup (complSubmonoid P hP)) where
  carrier := {g | ∃ a b : complSubmonoid P hP,
    g = Algebra.GrothendieckGroup.of a * (Algebra.GrothendieckGroup.of b)⁻¹ ∧ c.1 a.1 b.1}
  one_mem' := ⟨1, 1, by simp, c.1.refl 1⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl, h₁⟩ ⟨a₂, b₂, rfl, h₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, ?_, c.1.mul h₁ h₂⟩
    rw [map_mul, map_mul, mul_inv]
    ac_rfl
  inv_mem' := by
    rintro _ ⟨a, b, rfl, h⟩
    refine ⟨b, a, ?_, c.1.symm h⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: zeroClass of a prime congruence is a prime ideal
    intro M _ c hc
    refine ⟨c.refl 0, fun h1 => hc.1 (c.symm h1), ?_, hc.2.1⟩
    intro x hx y
    have h := c.mul hx (c.refl y)
    simpa [zeroClass, zero_mul] using h
  · -- Part 2: reesCon P is prime iff M \ P is cancellative
    intro M _ P hP
    constructor
    · intro hc x y s hx hy hs hxs
      have hs0 : ¬ reesCon P hP s 0 := by rwa [reesCon_zero_iff hP]
      have hxy := hc.2.2 x y s hs0 (Or.inl hxs)
      rcases hxy with h | ⟨hxP, _⟩
      · exact h
      · exact (hx hxP).elim
    · intro hcancel
      refine ⟨?_, ?_, ?_⟩
      · rintro (h01 | ⟨_, h1P⟩)
        · exact hP.2.1 (h01 ▸ hP.1)
        · exact hP.2.1 h1P
      · intro x y hxy
        rw [reesCon_zero_iff hP] at hxy ⊢
        rw [reesCon_zero_iff hP]
        exact hP.2.2.2 x y hxy
      · intro x y s hs hxs
        rw [reesCon_zero_iff hP] at hs
        by_cases hx : x ∈ P
        · by_cases hy : y ∈ P
          · exact Or.inr ⟨hx, hy⟩
          · exfalso
            have hxsP : x * s ∈ P := hP.2.2.1 _ hx _
            have hysP : y * s ∉ P := fun h => (hP.2.2.2 y s h).elim hy hs
            rcases hxs with heq | ⟨_, hys'⟩
            · exact hysP (heq ▸ hxsP)
            · exact hysP hys'
        · by_cases hy : y ∈ P
          · exfalso
            have hysP : y * s ∈ P := hP.2.2.1 _ hy _
            have hxsP : x * s ∉ P := fun h => (hP.2.2.2 x s h).elim hx hs
            rcases hxs with heq | ⟨hxs', _⟩
            · exact hxsP (heq.symm ▸ hysP)
            · exact hxsP hxs'
          · have hxsP : x * s ∉ P := fun h => (hP.2.2.2 x s h).elim hx hs
            rcases hxs with heq | ⟨hxs', _⟩
            · exact Or.inl (hcancel x y s hx hy hs heq)
            · exact (hxsP hxs').elim
  · -- Part 3: Concrete counterexample in ZMod 6
    let P : Set (ZMod 6) := {x | x = 0 ∨ x = 3}
    have hP : IsPrimeIdeal P := by
      refine ⟨Or.inl rfl, by decide, ?_, ?_⟩
      · have h : ∀ x : ZMod 6, (x = 0 ∨ x = 3) → ∀ y : ZMod 6, x * y = 0 ∨ x * y = 3 := by decide
        exact h
      · have h : ∀ x y : ZMod 6, (x * y = 0 ∨ x * y = 3) → (x = 0 ∨ x = 3) ∨ (y = 0 ∨ y = 3) := by
          decide
        exact h
    refine ⟨P, hP, ?_⟩
    intro hc
    have h2 : ¬ reesCon P hP (2 : ZMod 6) 0 := by
      rw [reesCon_zero_iff hP]
      show ¬ ((2 : ZMod 6) = 0 ∨ (2 : ZMod 6) = 3)
      decide
    have h14 : reesCon P hP ((1 : ZMod 6) * 2) ((4 : ZMod 6) * 2) :=
      Or.inl (by decide)
    have hres := hc.2.2 1 4 2 h2 h14
    rcases hres with heq | ⟨h1, _⟩
    · exact (by decide : (1 : ZMod 6) ≠ 4) heq
    · exact hP.2.1 h1
  · -- Part 4: Order isomorphism between prime congruences with zeroClass P and subgroups of GrothendieckGroup (M \ P)
    intro M _ P hP
    refine ⟨{
      toFun := subgroupOfCon hP
      invFun := fun H => ⟨conOfSubgroup hP H, conOfSubgroup_isPrimeCon hP H,
        conOfSubgroup_zeroClass hP H⟩
      left_inv := by
        rintro ⟨c, hc, hzc⟩
        apply Subtype.ext
        apply Con.ext
        intro x y
        change ((x ∈ P ∧ y ∈ P) ∨
          ∃ (hx : x ∉ P) (hy : y ∉ P),
            Algebra.GrothendieckGroup.of (⟨x, hx⟩ : complSubmonoid P hP) *
              (Algebra.GrothendieckGroup.of (⟨y, hy⟩ : complSubmonoid P hP))⁻¹ ∈
              subgroupOfCon hP ⟨c, hc, hzc⟩) ↔ c x y
        constructor
        · rintro (⟨hx, hy⟩ | ⟨hx, hy, ⟨a, b, heq, hab⟩⟩)
          · have hx0 : c x 0 := by rwa [← hzc] at hx
            have hy0 : c y 0 := by rwa [← hzc] at hy
            exact c.trans hx0 (c.symm hy0)
          · exact primeCon_rel_of_grothendieck_eq hP hc hzc heq.symm hab
        · intro hxy
          by_cases hx : x ∈ P
          · have hx0 : c x 0 := by rwa [← hzc] at hx
            have hy0 : c y 0 := c.trans (c.symm hxy) hx0
            have hy : y ∈ P := by rwa [← hzc]
            exact Or.inl ⟨hx, hy⟩
          · have hy : y ∉ P := by
              intro hy
              have hy0 : c y 0 := by rwa [← hzc] at hy
              have hx0 : c x 0 := c.trans hxy hy0
              exact hx (by rwa [← hzc])
            exact Or.inr ⟨hx, hy, ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, hxy⟩⟩
      right_inv := by
        intro H
        ext g
        constructor
        · rintro ⟨a, b, rfl, hab⟩
          rcases hab with ⟨ha, _⟩ | ⟨_, _, hmem⟩
          · exact (a.2 ha).elim
          · exact hmem
        · intro hg
          obtain ⟨a, b, rfl⟩ := grothendieck_exists_of_mul_inv g
          exact ⟨a, b, rfl, Or.inr ⟨a.2, b.2, hg⟩⟩
      map_rel_iff' := by
        rintro ⟨c₁, hc₁, hzc₁⟩ ⟨c₂, hc₂, hzc₂⟩
        constructor
        · intro hle
          change c₁ ≤ c₂
          rw [Con.le_def]
          intro x y hxy
          by_cases hx : x ∈ P
          · have hx0 : c₁ x 0 := by rwa [← hzc₁] at hx
            have hy0 : c₁ y 0 := c₁.trans (c₁.symm hxy) hx0
            have hy : y ∈ P := by rwa [← hzc₁]
            have hx2 : c₂ x 0 := by rwa [← hzc₂] at hx
            have hy2 : c₂ y 0 := by rwa [← hzc₂] at hy
            exact c₂.trans hx2 (c₂.symm hy2)
          · have hy : y ∉ P := by
              intro hy
              have hy0 : c₁ y 0 := by rwa [← hzc₁] at hy
              have hx0 : c₁ x 0 := c₁.trans hxy hy0
              exact hx (by rwa [← hzc₁])
            have hmem : Algebra.GrothendieckGroup.of (⟨x, hx⟩ : complSubmonoid P hP) *
                (Algebra.GrothendieckGroup.of (⟨y, hy⟩ : complSubmonoid P hP))⁻¹ ∈
                subgroupOfCon hP ⟨c₂, hc₂, hzc₂⟩ :=
              hle ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, hxy⟩
            rcases hmem with ⟨a, b, heq, hab⟩
            exact primeCon_rel_of_grothendieck_eq hP hc₂ hzc₂ heq.symm hab
        · intro hle g hg
          rcases hg with ⟨a, b, rfl, hab⟩
          exact ⟨a, b, rfl, Con.le_def.mp hle hab⟩
    }⟩
