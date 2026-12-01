import OMAStatements.S_mo_59807
import Mathlib

namespace OMA.P_mo_59807

private abbrev G (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

private def VSub (m : ℕ) : Submodule ℂ (Fin m → Fin m → ℂ) where
  carrier := { A | (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0) }
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB => by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Finset.sum_add_distrib, hA.1 i, hB.1 i]
    · simp [Finset.sum_add_distrib, hA.2 j, hB.2 j]
  smul_mem' := fun c {A} hA => by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [← Finset.mul_sum, hA.1 i]
    · simp [← Finset.mul_sum, hA.2 j]

private def E (m : ℕ) (a b c d : Fin m) : VSub m :=
  ⟨fun i j =>
      ((if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)) *
      ((if j = c then (1 : ℂ) else 0) - (if j = d then 1 else 0)), by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [← Finset.mul_sum, Finset.sum_sub_distrib]
    · simp [← Finset.sum_mul, Finset.sum_sub_distrib]⟩

private lemma E_apply (m : ℕ) (a b c d i j : Fin m) :
    (E m a b c d).1 i j =
      ((if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)) *
      ((if j = c then (1 : ℂ) else 0) - (if j = d then 1 else 0)) := rfl

private lemma E_ne_zero {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d) :
    E m a b c d ≠ 0 := by
  intro h
  have h1 : (E m a b c d).1 a c = 0 := by
    rw [h]
    rfl
  simp [E_apply, hab, hcd] at h1

private def actLin (m : ℕ) (g : G m) : VSub m →ₗ[ℂ] VSub m where
  toFun A := ⟨fun i j => A.1 (g.1⁻¹ i) (g.2⁻¹ j), by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa using (Equiv.sum_comp g.2⁻¹ (fun j => A.1 (g.1⁻¹ i) j)).trans (A.2.1 (g.1⁻¹ i))
    · simpa using (Equiv.sum_comp g.1⁻¹ (fun i => A.1 i (g.2⁻¹ j))).trans (A.2.2 (g.2⁻¹ j))⟩
  map_add' A B := by
    ext i j
    rfl
  map_smul' c A := by
    ext i j
    rfl

private def ρ (m : ℕ) : Representation ℂ (G m) (VSub m) where
  toFun := actLin m
  map_one' := by
    ext A i j
    rfl
  map_mul' g₁ g₂ := by
    ext A i j
    change A.1 ((g₁.1 * g₂.1)⁻¹ i) ((g₁.2 * g₂.2)⁻¹ j) =
      A.1 (g₂.1⁻¹ (g₁.1⁻¹ i)) (g₂.2⁻¹ (g₁.2⁻¹ j))
    simp [mul_inv_rev]

private lemma ρ_apply (m : ℕ) (g : G m) (A : VSub m) (i j : Fin m) :
    (ρ m g A).1 i j = A.1 (g.1⁻¹ i) (g.2⁻¹ j) := rfl

private lemma ρ_E (m : ℕ) (σ τ : Equiv.Perm (Fin m)) (a b c d : Fin m) :
    ρ m (σ, τ) (E m a b c d) = E m (σ a) (σ b) (τ c) (τ d) := by
  ext i j
  simp [ρ_apply, E_apply, Equiv.symm_apply_eq]

private lemma VSub_decomp (n : ℕ) (A : VSub (n + 1)) :
    A = ∑ i : Fin n, ∑ j : Fin n, A.1 i.succ j.succ • E (n + 1) i.succ 0 j.succ 0 := by
  let S : VSub (n + 1) :=
    ∑ i : Fin n, ∑ j : Fin n, A.1 i.succ j.succ • E (n + 1) i.succ 0 j.succ 0
  let D : VSub (n + 1) := A - S
  have hS : ∀ (p q : Fin n), S.1 p.succ q.succ = A.1 p.succ q.succ := by
    intro p q
    simp [S, E_apply, Fin.succ_ne_zero]
  have hD_ss : ∀ (p q : Fin n), D.1 p.succ q.succ = 0 := by
    intro p q
    change A.1 p.succ q.succ - S.1 p.succ q.succ = 0
    rw [hS p q, sub_self]
  have hD_s0 : ∀ (p : Fin n), D.1 p.succ 0 = 0 := by
    intro p
    have hsum := D.2.1 p.succ
    rw [Fin.sum_univ_succ] at hsum
    simp [hD_ss p] at hsum
    exact hsum
  have hD_0s : ∀ (q : Fin n), D.1 0 q.succ = 0 := by
    intro q
    have hsum := D.2.2 q.succ
    rw [Fin.sum_univ_succ] at hsum
    simp [hD_ss _ q] at hsum
    exact hsum
  have hD_00 : D.1 0 0 = 0 := by
    have hsum := D.2.1 0
    rw [Fin.sum_univ_succ] at hsum
    simp [hD_0s] at hsum
    exact hsum
  have hD : D = 0 := by
    ext i j
    refine Fin.cases ?_ (fun p => ?_) i
    · refine Fin.cases hD_00 (fun q => hD_0s q) j
    · refine Fin.cases (hD_s0 p) (fun q => hD_ss p q) j
  exact sub_eq_zero.mp hD

private def VSubEquiv (n : ℕ) : VSub (n + 1) ≃ₗ[ℂ] (Fin n → Fin n → ℂ) where
  toFun A i j := A.1 i.succ j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun B := ∑ i : Fin n, ∑ j : Fin n, B i j • E (n + 1) i.succ 0 j.succ 0
  left_inv := fun A => (VSub_decomp n A).symm
  right_inv B := by
    ext p q
    simp [E_apply, Fin.succ_ne_zero]

private lemma VSub_finrank (n : ℕ) : Module.finrank ℂ (VSub (n + 1)) = n * n := by
  rw [(VSubEquiv n).finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma exists_perm_pair {m : ℕ} {x y u v : Fin m} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin m), σ x = u ∧ σ y = v := by
  let σ₁ := Equiv.swap x u
  let σ₂ := Equiv.swap (σ₁ y) v
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · have h1 : σ₁ x = u := Equiv.swap_apply_left x u
    have h2 : u ≠ σ₁ y := by
      intro heq
      exact hxy (σ₁.injective (h1.trans heq))
    change σ₂ (σ₁ x) = u
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne h2 huv
  · change σ₂ (σ₁ y) = v
    exact Equiv.swap_apply_left (σ₁ y) v

private lemma exists_ne_of_sum_zero {m : ℕ} {f : Fin (m + 1) → ℂ} (hsum : ∑ i, f i = 0)
    {i₀ : Fin (m + 1)} (hi₀ : f i₀ ≠ 0) :
    ∃ i₁ : Fin (m + 1), f i₁ ≠ f i₀ := by
  by_contra hall
  push Not at hall
  have h1 : ∑ i : Fin (m + 1), f i = ((m + 1 : ℕ) : ℂ) * f i₀ := by
    simp [hall]
  rw [hsum] at h1
  have hcast : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact hi₀ ((mul_eq_zero.mp h1.symm).resolve_left hcast)

private lemma ρ_irreducible (n : ℕ) (hn : 1 ≤ n) :
    Representation.IsIrreducible (ρ (n + 1)) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e := (ρ (n + 1)).asModuleEquiv
  have hne : E (n + 1) ⟨1, by omega⟩ 0 ⟨1, by omega⟩ 0 ≠ 0 :=
    E_ne_zero (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have : Nontrivial (Submodule (MonoidAlgebra ℂ (G (n + 1))) (ρ (n + 1)).asModule) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have hmem : e.symm (E (n + 1) ⟨1, by omega⟩ 0 ⟨1, by omega⟩ 0) ∈
        (⊥ : Submodule (MonoidAlgebra ℂ (G (n + 1))) (ρ (n + 1)).asModule) := by
      rw [h]
      trivial
    rw [Submodule.mem_bot] at hmem
    exact hne (by simpa using congrArg e hmem)
  refine { eq_bot_or_eq_top := fun W => ?_ }
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hmem_act : ∀ (g : G (n + 1)) (v : VSub (n + 1)),
      e.symm v ∈ W → e.symm (ρ (n + 1) g v) ∈ W := by
    intro g v hv
    rw [Representation.asModuleEquiv_symm_map_rho]
    exact W.smul_mem (MonoidAlgebra.of ℂ (G (n + 1)) g) hv
  have hmem_smul : ∀ (c : ℂ) (v : VSub (n + 1)),
      e.symm v ∈ W → e.symm (c • v) ∈ W := by
    intro c v hv
    rw [Representation.asModuleEquiv_symm_map_smul]
    exact W.smul_mem (algebraMap ℂ (MonoidAlgebra ℂ (G (n + 1))) c) hv
  have hmem_sub : ∀ (v₁ v₂ : VSub (n + 1)),
      e.symm v₁ ∈ W → e.symm v₂ ∈ W → e.symm (v₁ - v₂) ∈ W := by
    intro v₁ v₂ h₁ h₂
    rw [map_sub]
    exact W.sub_mem h₁ h₂
  obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    exact h y hy
  let A : VSub (n + 1) := e x
  have hA_mem : e.symm A ∈ W := by simpa [A] using hxW
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hx0
    have := congrArg e.symm h0
    simpa [A] using this
  obtain ⟨i₀, j₀, hAij⟩ : ∃ i₀ j₀, A.1 i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hA_ne
    ext i j
    exact h i j
  obtain ⟨i₁, hi₁⟩ := exists_ne_of_sum_zero (A.2.2 j₀) hAij
  have hi₀₁ : i₀ ≠ i₁ := fun heq => hi₁ (by rw [heq])
  let B : VSub (n + 1) := A - ρ (n + 1) (Equiv.swap i₀ i₁, 1) A
  have hB_mem : e.symm B ∈ W := hmem_sub A _ hA_mem (hmem_act _ A hA_mem)
  have hB_i0 : ∀ j, B.1 i₀ j = A.1 i₀ j - A.1 i₁ j := by
    intro j
    simp [B, ρ_apply]
  have hB_i1 : ∀ j, B.1 i₁ j = -(B.1 i₀ j) := by
    intro j
    simp [B, ρ_apply]
  have hB_other : ∀ i j, i ≠ i₀ → i ≠ i₁ → B.1 i j = 0 := by
    intro i j hi0 hi1
    simp [B, ρ_apply, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have hBij : B.1 i₀ j₀ ≠ 0 := by
    rw [hB_i0 j₀]
    exact sub_ne_zero.mpr hi₁.symm
  obtain ⟨j₁, hj₁⟩ := exists_ne_of_sum_zero (B.2.1 i₀) hBij
  have hj₀₁ : j₀ ≠ j₁ := fun heq => hj₁ (by rw [heq])
  let C : VSub (n + 1) := B - ρ (n + 1) (1, Equiv.swap j₀ j₁) B
  have hC_mem : e.symm C ∈ W := hmem_sub B _ hB_mem (hmem_act _ B hB_mem)
  let α : ℂ := B.1 i₀ j₀ - B.1 i₀ j₁
  have hα : α ≠ 0 := sub_ne_zero.mpr hj₁.symm
  have hC_eq : C = α • E (n + 1) i₀ i₁ j₀ j₁ := by
    ext i j
    change B.1 i j - B.1 ((1 : Equiv.Perm (Fin (n + 1)))⁻¹ i) ((Equiv.swap j₀ j₁)⁻¹ j) =
      α * (((if i = i₀ then (1 : ℂ) else 0) - (if i = i₁ then 1 else 0)) *
        ((if j = j₀ then (1 : ℂ) else 0) - (if j = j₁ then 1 else 0)))
    by_cases hi0 : i = i₀
    · subst hi0
      by_cases hj0 : j = j₀
      · subst hj0
        simp [α, hi₀₁, hj₀₁]
      · by_cases hj1 : j = j₁
        · subst hj1
          simp [α, hi₀₁, hj₀₁.symm]
        · simp [α, hi₀₁, hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    · by_cases hi1 : i = i₁
      · subst hi1
        by_cases hj0 : j = j₀
        · subst hj0
          simp [α, hi₀₁.symm, hj₀₁, hB_i1]
          ring
        · by_cases hj1 : j = j₁
          · subst hj1
            simp [α, hi₀₁.symm, hj₀₁.symm, hB_i1]
            ring
          · simp [α, hi₀₁.symm, hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · simp [hi0, hi1, hB_other i _ hi0 hi1]
  have hE₀ : e.symm (E (n + 1) i₀ i₁ j₀ j₁) ∈ W := by
    have h1 := hmem_smul α⁻¹ C hC_mem
    rwa [hC_eq, smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
  have hE_all : ∀ (a b : Fin n), e.symm (E (n + 1) a.succ 0 b.succ 0) ∈ W := by
    intro a b
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_pair hi₀₁ (Fin.succ_ne_zero a)
    obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_pair hj₀₁ (Fin.succ_ne_zero b)
    have h1 := hmem_act (σ, τ) (E (n + 1) i₀ i₁ j₀ j₁) hE₀
    rwa [ρ_E, hσ0, hσ1, hτ0, hτ1] at h1
  rw [eq_top_iff]
  intro y _
  have hy : y = e.symm (e y) := (e.symm_apply_apply y).symm
  rw [hy, VSub_decomp n (e y), map_sum]
  refine Submodule.sum_mem W (fun i _ => ?_)
  rw [map_sum]
  refine Submodule.sum_mem W (fun j _ => ?_)
  exact hmem_smul _ _ (hE_all i j)

private lemma exists_rank_one_sum (n : ℕ) (hn : 1 ≤ n) :
    ∃ (g : Fin 4 → G (n + 1)) (c : Fin 4 → ℂ),
      Module.finrank ℂ (LinearMap.range (∑ k : Fin 4, c k • ρ (n + 1) (g k))) = 1 := by
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let s : Equiv.Perm (Fin (n + 1)) := Equiv.swap i0 i1
  let g : Fin 4 → G (n + 1) := ![(1, 1), (s, 1), (1, s), (s, s)]
  let c : Fin 4 → ℂ := ![1, -1, -1, 1]
  refine ⟨g, c, ?_⟩
  let T : VSub (n + 1) →ₗ[ℂ] VSub (n + 1) := ∑ k : Fin 4, c k • ρ (n + 1) (g k)
  let E0 : VSub (n + 1) := E (n + 1) i0 i1 i0 i1
  have hT_apply : ∀ A : VSub (n + 1),
      T A = (A.1 i0 i0 - A.1 i1 i0 - A.1 i0 i1 + A.1 i1 i1) • E0 := by
    intro A
    ext i j
    have hsum : (T A).1 i j =
        A.1 i j - A.1 (s⁻¹ i) j - A.1 i (s⁻¹ j) + A.1 (s⁻¹ i) (s⁻¹ j) := by
      simp [T, g, c, Fin.sum_univ_four, ρ_apply]
      ring
    rw [hsum]
    change _ = (A.1 i0 i0 - A.1 i1 i0 - A.1 i0 i1 + A.1 i1 i1) *
      (((if i = i0 then (1 : ℂ) else 0) - (if i = i1 then 1 else 0)) *
        ((if j = i0 then (1 : ℂ) else 0) - (if j = i1 then 1 else 0)))
    by_cases hi0 : i = i0
    · subst hi0
      by_cases hj0 : j = i0
      · subst hj0
        simp [s, h01]
      · by_cases hj1 : j = i1
        · subst hj1
          simp [s, h01, h01.symm]
          ring
        · simp [s, h01, hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    · by_cases hi1 : i = i1
      · subst hi1
        by_cases hj0 : j = i0
        · subst hj0
          simp [s, h01, h01.symm]
          ring
        · by_cases hj1 : j = i1
          · subst hj1
            simp [s, h01.symm]
            ring
          · simp [s, hi0, hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · simp [s, hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have hrange : LinearMap.range T = ℂ ∙ E0 := by
    apply le_antisymm
    · rintro _ ⟨A, rfl⟩
      rw [hT_apply A]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self E0)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(4 : ℂ)⁻¹ • E0, ?_⟩
      rw [map_smul, hT_apply E0]
      have hcoef : E0.1 i0 i0 - E0.1 i1 i0 - E0.1 i0 i1 + E0.1 i1 i1 = (4 : ℂ) := by
        simp [E0, E_apply, h01, h01.symm]
        norm_num
      rw [hcoef, smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul]
  rw [hrange]
  exact finrank_span_singleton (E_ne_zero h01 h01)

private lemma card_G (m : ℕ) : Fintype.card (G m) = m.factorial * m.factorial := by
  simp [G, Fintype.card_prod, Fintype.card_perm]

private lemma log_card_bound (k : ℕ) (hk : 2 ≤ k) :
    Real.log (Fintype.card (G (k * k + 1)) : ℝ) ≤ 8 * (k : ℝ) ^ 3 := by
  set m : ℕ := k * k + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hfact : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
  have hm_le : m ≤ (k + 1) ^ 2 := by
    dsimp [m]
    nlinarith
  have hpow : m ^ m ≤ ((k + 1) ^ 2) ^ m := Nat.pow_le_pow_left hm_le m
  have hcard : Fintype.card (G m) ≤ (k + 1) ^ (4 * m) := by
    rw [card_G]
    calc m.factorial * m.factorial
        ≤ m ^ m * m ^ m := Nat.mul_le_mul hfact hfact
      _ ≤ ((k + 1) ^ 2) ^ m * ((k + 1) ^ 2) ^ m := Nat.mul_le_mul hpow hpow
      _ = (k + 1) ^ (4 * m) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hcard_pos : (0 : ℝ) < (Fintype.card (G m) : ℝ) := by
    rw [card_G]
    positivity
  have hlog1 : Real.log (Fintype.card (G m) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) ^ (4 * m)) := by
    apply Real.log_le_log hcard_pos
    exact_mod_cast hcard
  have hlog2 : Real.log (((k + 1 : ℕ) : ℝ) ^ (4 * m)) = (4 * m : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hlog3 : Real.log ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    push_cast at hle ⊢
    linarith
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_real : (m : ℝ) = (k : ℝ) ^ 2 + 1 := by
    simp [m]
    ring
  have hm_le2 : (m : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    rw [hm_real]
    nlinarith
  have h4m_nonneg : (0 : ℝ) ≤ 4 * (m : ℝ) := by positivity
  calc Real.log (Fintype.card (G m) : ℝ)
      ≤ (4 * m : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by linarith
    _ ≤ (4 * m : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlog3 h4m_nonneg
    _ ≤ (4 * (2 * (k : ℝ) ^ 2)) * (k : ℝ) := by nlinarith
    _ = 8 * (k : ℝ) ^ 3 := by ring

end OMA.P_mo_59807

open OMA.P_mo_59807 in
theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro C
  let k : ℕ := max 2 (Nat.ceil (max C 0) * 8 + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkC : 8 * max C 0 < (k : ℝ) := by
    have h1 : Nat.ceil (max C 0) * 8 + 1 ≤ k := le_max_right _ _
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (max C 0) * 8 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  let n : ℕ := k * k
  have hn1 : 1 ≤ n := by
    have : 1 ≤ k := by omega
    exact Nat.mul_le_mul this this
  refine ⟨G (n + 1), inferInstance, inferInstance, VSub (n + 1), inferInstance,
    inferInstance, inferInstance, ρ (n + 1), ?_, ?_, ?_, ?_⟩
  · exact ρ_irreducible n hn1
  · rw [card_G]
    have h2 : 2 ≤ (n + 1).factorial := by
      have : 2 ≤ n + 1 := by omega
      exact le_trans this (Nat.self_le_factorial (n + 1))
    nlinarith
  · rw [VSub_finrank n]
    have hlog := log_card_bound k hk2
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card (G (k * k + 1)) : ℝ) := by
      apply Real.log_nonneg
      rw [card_G]
      have h1 : 1 ≤ (k * k + 1).factorial := Nat.factorial_pos _
      have h2 : 1 ≤ (k * k + 1).factorial * (k * k + 1).factorial := Nat.mul_le_mul h1 h1
      exact_mod_cast h2
    have hC_le : C * Real.log (Fintype.card (G (k * k + 1)) : ℝ) ≤
        max C 0 * (8 * (k : ℝ) ^ 3) := by
      calc C * Real.log (Fintype.card (G (k * k + 1)) : ℝ)
          ≤ max C 0 * Real.log (Fintype.card (G (k * k + 1)) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nonneg
        _ ≤ max C 0 * (8 * (k : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hlog (le_max_right C 0)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hdim : ((n * n : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) ^ 3 := by
      simp [n]
      ring
    rw [hdim]
    nlinarith [pow_pos hk_pos 3]
  · exact exists_rank_one_sum n hn1
