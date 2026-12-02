import OMAStatements.S_mo_308706
import Mathlib

/-- Permutations of `Fin 4` preserving the partition of `Fin 4` given by `f`. -/
def OMA.X_mo_308706.stab (f : Fin 4 → ℕ) : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ i j : Fin 4, (f i = f j ↔ f (σ i) = f (σ j))}
  one_mem' := by intro i j; simp
  mul_mem' := by
    intro a b ha hb i j
    rw [hb i j, ha (b i) (b j)]
    rfl
  inv_mem' := by
    intro a ha i j
    have := ha (a⁻¹ i) (a⁻¹ j)
    have e : ∀ k, a (a⁻¹ k) = k := fun k => by simp
    rw [e, e] at this
    exact this.symm

theorem OMA.X_mo_308706.pgroup (f : Fin 4 → ℕ)
    (h4 : ∀ σ : Equiv.Perm (Fin 4), (∀ i j : Fin 4, (f i = f j ↔ f (σ i) = f (σ j))) → σ ^ 4 = 1) :
    IsPGroup 2 (OMA.X_mo_308706.stab f) := by
  intro σ
  refine ⟨2, ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_pow, Subgroup.coe_one]
  exact h4 σ.val σ.property

theorem OMA.X_mo_308706.nil_of_le (f : Fin 4 → ℕ)
    (h4 : ∀ σ : Equiv.Perm (Fin 4), (∀ i j : Fin 4, (f i = f j ↔ f (σ i) = f (σ j))) → σ ^ 4 = 1)
    (S : Subgroup (Equiv.Perm (Fin 4))) (hS : S ≤ OMA.X_mo_308706.stab f) : Group.IsNilpotent S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ((OMA.X_mo_308706.pgroup f h4).to_le hS).isNilpotent

open OMA.S_mo_308706 in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  set x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hx
  have hA : Group.IsNilpotent (Subgroup.closure ({x, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4)))) := by
    apply OMA.X_mo_308706.nil_of_le (fun i => i.val / 2)
    · set_option maxRecDepth 20000 in decide +kernel
    · rw [Subgroup.closure_le]
      intro σ hσ
      rcases hσ with rfl | rfl
      · show ∀ i j : Fin 4, _
        decide
      · show ∀ i j : Fin 4, _
        decide
  have hB : Group.IsNilpotent (Subgroup.closure ({x, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 4)))) := by
    apply OMA.X_mo_308706.nil_of_le (fun i => i.val % 2)
    · set_option maxRecDepth 20000 in decide +kernel
    · rw [Subgroup.closure_le]
      intro σ hσ
      rcases hσ with rfl | rfl
      · show ∀ i j : Fin 4, _
        decide
      · show ∀ i j : Fin 4, _
        decide
  have hC : ¬ Group.IsNilpotent
      (Subgroup.closure ({x, Equiv.swap 0 2 * Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4)))) := by
    intro hN
    set S := Subgroup.closure ({x, Equiv.swap 0 2 * Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4)))
    have hxS : x ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
    have hcS : Equiv.swap 0 2 * Equiv.swap 0 1 ∈ S :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    haveI : Nontrivial S := ⟨⟨⟨x, hxS⟩, 1, by
      intro h
      have := congrArg Subtype.val h
      simp only [Subgroup.coe_one] at this
      revert this
      rw [hx]
      decide⟩⟩
    have hz := Group.IsNilpotent.center_ne_bot (G := S)
    obtain ⟨⟨z, hzc⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hz
    have key : ∀ σ : Equiv.Perm (Fin 4), σ * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ →
        σ * (Equiv.swap 0 2 * Equiv.swap 0 1) = (Equiv.swap 0 2 * Equiv.swap 0 1) * σ → σ = 1 := by
      decide
    rw [Subgroup.mem_center_iff] at hzc
    have c1 := congrArg Subtype.val (hzc ⟨x, hxS⟩)
    have c2 := congrArg Subtype.val (hzc ⟨_, hcS⟩)
    simp only [Subgroup.coe_mul] at c1 c2
    have : z.val = 1 := key _ (by rw [← hx]; exact c1.symm) c2.symm
    apply hz1
    apply Subtype.ext
    apply Subtype.ext
    exact this
  rintro ⟨H, hH⟩
  have hmem : ∀ g, g ∈ H ↔ Group.IsNilpotent (Subgroup.closure ({x, g} : Set (Equiv.Perm (Fin 4)))) := by
    intro g
    rw [← SetLike.mem_coe, hH]
    rfl
  have h1 := (hmem _).2 hA
  have h2 := (hmem _).2 hB
  exact hC ((hmem _).1 (H.mul_mem h2 h1))
